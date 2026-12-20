import LambKernel.Kernel.CheckDecl

/-!
Executable verified Lean 4 kernel checker (`lamb-kernel-lean-check`).
100% compiled from the verified `LambKernel.Kernel.checkLkirInArena` function
(ZERO FFI, ZERO Rust calls).
-/

open LambKernel.Arena
open LambKernel.Kernel

structure CliArgs where
  arenaWords : Nat := 4194304
  memoPow2 : UInt32 := 14
  batchFile : Option String := none
  inputFile : Option String := none

def parseCliArgs : List String -> CliArgs -> Except String CliArgs
  | [], acc => .ok acc
  | "--arena-words" :: nStr :: rest, acc =>
    match nStr.toNat? with
    | some n => parseCliArgs rest { acc with arenaWords := n }
    | none => .error ("invalid --arena-words: " ++ nStr)
  | "--memo-pow2" :: pStr :: rest, acc =>
    match pStr.toNat? with
    | some p => if p < UInt32.size then parseCliArgs rest { acc with memoPow2 := UInt32.ofNat p }
                else .error ("invalid --memo-pow2: " ++ pStr)
    | none => .error ("invalid --memo-pow2: " ++ pStr)
  | "--batch" :: bPath :: rest, acc =>
    parseCliArgs rest { acc with batchFile := some bPath }
  | "--format" :: _ :: rest, acc =>
    parseCliArgs rest acc
  | "--perf-out" :: _ :: rest, acc =>
    parseCliArgs rest acc
  | arg :: rest, acc =>
    if arg.startsWith "-" then parseCliArgs rest acc
    else parseCliArgs rest { acc with inputFile := some arg }

def errorKindToStr : ErrorKind -> String
  | .arenaOom => "arena_oom"
  | .malformedIr => "malformed_ir"
  | .invalidMemoPow2 => "invalid_memo_pow2"
  | .alreadyDeclared => "already_declared"
  | .unknownConstant => "unknown_constant"
  | .declTypeMismatch => "decl_type_mismatch"
  | .thmTypeIsNotProp => "thm_type_is_not_prop"
  | .appTypeMismatch => "app_type_mismatch"
  | .exprTypeMismatch => "expr_type_mismatch"
  | .letTypeMismatch => "let_type_mismatch"
  | .funExpected => "fun_expected"
  | .typeExpected => "type_expected"
  | .invalidProj => "invalid_proj"
  | .duplicateLevelParam => "duplicate_level_param"
  | .unknownLevelParam => "unknown_level_param"
  | .levelParamArity => "level_param_arity"
  | .invalidInduct => "invalid_induct"
  | .invalidQuot => "invalid_quot"
  | .unsafeInSafe => "unsafe_in_safe"
  | .partialInSafe => "partial_in_safe"
  | .whnfLimit => "whnf_limit"
  | .stackOverflow => "stack_overflow"
  | .other => "other"

def jsonEscape (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

def formatOutcomeJson (out : CheckOutcome) (pathOpt : Option String) : String :=
  let errJson := match out.errorKind with
    | none => "null"
    | some k => "\"" ++ errorKindToStr k ++ "\""
  let pathField := match pathOpt with
    | none => ""
    | some p => "\"path\":\"" ++ jsonEscape p ++ "\","
  "{" ++ pathField ++
  "\"accepted\":" ++ (if out.accepted then "true" else "false") ++ "," ++
  "\"decls_checked\":" ++ toString out.declsChecked ++ "," ++
  "\"error_kind\":" ++ errJson ++ "," ++
  "\"has_sorry_ax\":" ++ (if out.hasSorryAx then "true" else "false") ++ "," ++
  "\"used_axioms_count\":" ++ toString out.usedAxiomsCount ++ "," ++
  "\"tracked_axioms_count\":" ++ toString out.usedAxioms.length ++ "," ++
  "\"used_primitive_reduction\":" ++
    (if out.usedAxioms.contains LambKernel.Calculus.natPrimAxiomName then "true" else "false") ++ "}"

def exitCodeOfOutcome (out : CheckOutcome) : UInt32 :=
  if out.accepted then 0
  else match out.errorKind with
    | some .malformedIr | some .arenaOom | some .invalidMemoPow2 => 2
    | _ => 1

def checkSinglePath (arena : Array UInt32) (cfg : CheckConfig) (path : String)
    (includePath : Bool) : IO UInt32 := do
  let bytes <- IO.FS.readBinFile path
  let out := checkLkirInArena bytes arena cfg
  IO.println (formatOutcomeJson out (if includePath then some path else none))
  pure (exitCodeOfOutcome out)

def runBatch (arena : Array UInt32) (cfg : CheckConfig) (batchPath : String) : IO UInt32 := do
  let content <- IO.FS.readFile batchPath
  let lines := (content.splitOn "\n").map (fun s => s.trimAscii.toString)
    |>.filter (fun s => !s.isEmpty)
  for p in lines do
    let _ <- checkSinglePath arena cfg p true
  pure 0

def main (args : List String) : IO UInt32 := do
  match parseCliArgs args {} with
  | .error msg =>
    IO.eprintln ("lamb-kernel-lean-check: " ++ msg)
    pure 2
  | .ok cli =>
    let arena := Array.replicate cli.arenaWords 0
    let cfg : CheckConfig := { memoPow2 := cli.memoPow2 }
    match cli.batchFile, cli.inputFile with
    | some bp, _ => runBatch arena cfg bp
    | none, some ip => checkSinglePath arena cfg ip false
    | none, none =>
      IO.eprintln "usage: lamb-kernel-lean-check [--arena-words N] [--memo-pow2 P] [--batch <list>] <file.lkir>"
      pure 2
