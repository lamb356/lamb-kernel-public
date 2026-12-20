/- One trusted-local-input Lean process per document and import environment.
   The daemon sends EOF before replacing this process. No import initializer
   is run against two versions of the same module within one worker. -/
module
import Lean.Elab.Frontend
import Lean.Elab.Deriving.FromToJson
import Lean.Data.Json

open Lean Elab

namespace LambDaemon

structure Request where
  file : String
  moduleName : Array String
  source : String
  olean : Option String
deriving FromJson

structure Document where
  header : HeaderSyntax
  init : Command.State
  previous? : Option IncrementalState

/-- A minimized command-line snapshot loses the syntax and parser state needed
    for reuse. Recovery from two different tokens can also produce the same
    syntax with different diagnostics. Keep the imported environment in both
    cases, but reparse all commands on the next edit. -/
partial def reusable (snap : Language.Lean.CommandParsedSnapshot) : Bool :=
  if snap.stx.isMissing || snap.diagnostics.msgLog.hasErrors then false
  else match snap.nextCmdSnap? with
    | none => true
    | some next => reusable next.get

/-- Measure actual reused elaboration tasks, excluding the terminal command.
    Task identity is telemetry only. Lean decides reuse and checks the edit. -/
partial def reused (old new : Language.Lean.CommandParsedSnapshot) (count := 0) : Nat :=
  match old.nextCmdSnap?, new.nextCmdSnap? with
  | some prev, some next =>
    if unsafe ptrEq old.elabSnap.resultSnap.task new.elabSnap.resultSnap.task then
      reused prev.get next.get (count + 1)
    else count
  | _, _ => count

def diagnostics (msgs : MessageLog) : IO (Array Json) := do
  let mut out := #[]
  for msg in msgs.toList do
    unless msg.isSilent do
      out := out.push <| Json.mkObj [
        ("file", toJson msg.fileName), ("line", toJson msg.pos.line),
        ("column", toJson msg.pos.column), ("end", toJson msg.endPos),
        ("severity", toJson msg.severity), ("message", toJson (← msg.data.toString))]
  return out

def check (req : Request) (old : Option Document) : IO (Json × Option Document) := do
  -- The command-line frontend handles this directive before parsing imports.
  let source := if let some tail := req.source.dropPrefix? "#lang" then
      let stop := tail.find '\n'
      if (tail.sliceTo stop).trimAscii == "lean4" then (tail.sliceFrom stop).copy else req.source
    else req.source
  let ctx := Parser.mkInputContext source req.file
  let (header, parser, msgs) ← Parser.parseHeader ctx
  if !msgs.hasErrors && old.any (!header.raw.eqWithInfo ·.header.raw) then
    return (Json.mkObj [("restart", toJson true)], none)
  let mut init? := old.map (·.init)
  let mut msgs := msgs
  let mut deps := #[]
  if !msgs.hasErrors && init?.isNone then
    let opts := Elab.async.set {} true
    let mainModule := req.moduleName.foldl Name.mkStr Name.anonymous
    -- Required by Lean's frontend for modules with 'initialize' declarations.
    unsafe Lean.enableInitializersExecution
    let (env, headerMsgs) ← processHeader header opts msgs ctx
      (leakEnv := true) (mainModule := mainModule)
    msgs := headerMsgs
    init? := some (Command.mkState env headerMsgs opts)
    deps := env.header.regions.map (·.filePath.toString)
  if msgs.hasErrors then
    return (Json.mkObj [
      ("accepted", toJson false), ("cacheable", toJson false),
      ("diagnostics", toJson (← diagnostics msgs)), ("commands", toJson 0),
      ("imports_reused", toJson false), ("reused_commands", toJson 0)], none)
  let some init := init? | throw <| IO.userError "missing import environment"
  let previous? := old.bind (·.previous?)
  let state ← IO.processCommandsIncrementally ctx parser init previous?
  let reusedCount := previous?.map (reused ·.initialSnap state.initialSnap) |>.getD 0
  let messages := init.messages ++ state.commandState.messages
  let accepted := !messages.hasErrors
  if accepted then
    if let some path := req.olean then
      writeModule state.commandState.env path (writeIR := false)
  let reply := Json.mkObj [
    ("accepted", toJson accepted), ("cacheable", toJson true),
    ("diagnostics", toJson (← diagnostics messages)), ("commands", toJson (state.commands.size - 1)),
    ("imports_reused", toJson old.isSome), ("reused_commands", toJson reusedCount),
    ("dependencies", toJson deps)]
  let previous? := if reusable state.initialSnap then some state else none
  return (reply, some { header, init, previous? })

def send (out : IO.FS.Stream) (reply : Json) : IO Unit := do
  out.putStrLn ("LAMB/1 " ++ reply.compress)
  out.flush

def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  send output <| Json.mkObj [
    ("lean_version", toJson Lean.versionString),
    ("worker_pid", toJson (toString (← IO.Process.getPID))),
    ("search_path", toJson ((← searchPathRef.get).map (·.toString)))]
  let mut doc := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    try
      let req ← IO.ofExcept <| Json.parse line >>= fromJson? (α := Request)
      let (_, (reply, next)) ← IO.FS.withIsolatedStreams (check req doc)
      send output reply
      doc := next
    catch e =>
      send output <| Json.mkObj [("error", toJson e.toString)]
      break

end LambDaemon

public def main : IO Unit := LambDaemon.run
