import LambKernelV2

open LambKernelV2.Specs

namespace MainCLI

private def parseUInt32! (s : String) : UInt32 :=
  s.toNat!.toUInt32

private def parseUInt64! (s : String) : UInt64 :=
  s.toNat!.toUInt64

private def parseFin4 (s : String) : Fin 4 :=
  ⟨s.toNat! % 4, Nat.mod_lt _ (by decide)⟩

private def parseBool (s : String) : Bool :=
  s == "1" || s == "true"

private def parseNatList (s : String) : List Nat :=
  if s == "-" || s.isEmpty then []
  else (s.splitOn ",").map String.toNat!

private def fmtTerm (t : PackedTerm) (op : PackedTerm) : String :=
  s!"TERM {t.code} {t.ctx} {t.bits} {if t.dynamic then 1 else 0} {t.kind} {t.index} {if t.isOpen then 1 else 0} {if t.hasUlev then 1 else 0} {op.code} {op.ctx}"

private partial def parseLevel (toks : List String) : Option (Level × List String) :=
  match toks with
  | "Z" :: rest => some (.zero, rest)
  | "Sc" :: rest =>
    match parseLevel rest with
    | some (a, r) => some (.succ a, r)
    | none => none
  | "Mx" :: rest =>
    match parseLevel rest with
    | some (a, r1) =>
      match parseLevel r1 with
      | some (b, r2) => some (.max a b, r2)
      | none => none
    | none => none
  | "Im" :: rest =>
    match parseLevel rest with
    | some (a, r1) =>
      match parseLevel r1 with
      | some (b, r2) => some (.imax a b, r2)
      | none => none
    | none => none
  | "Pm" :: n :: rest => some (.param n.toNat!, rest)
  | _ => none

private partial def parseExpr (toks : List String) : Option (Expr × List String) :=
  match toks with
  | "V" :: i :: rest => some (.bvar i.toNat!, rest)
  | "S" :: rest =>
    match parseLevel rest with
    | some (l, r) => some (.sort l, r)
    | none => none
  | "C" :: id :: rest => some (.const id.toNat!, rest)
  | "N" :: n :: rest => some (.litNat n.toNat!, rest)
  | "A" :: rest =>
    match parseExpr rest with
    | some (f, r1) =>
      match parseExpr r1 with
      | some (a, r2) => some (.app f a, r2)
      | none => none
    | none => none
  | "L" :: rest =>
    match parseExpr rest with
    | some (t, r1) =>
      match parseExpr r1 with
      | some (b, r2) => some (.lam t b, r2)
      | none => none
    | none => none
  | "P" :: rest =>
    match parseExpr rest with
    | some (t, r1) =>
      match parseExpr r1 with
      | some (b, r2) => some (.pi t b, r2)
      | none => none
    | none => none
  | "E" :: rest =>
    match parseExpr rest with
    | some (t, r1) =>
      match parseExpr r1 with
      | some (v, r2) =>
        match parseExpr r2 with
        | some (b, r3) => some (.letE t v b, r3)
        | none => none
      | none => none
    | none => none
  | _ => none

private def mkEnv (pairs : List (Nat × Expr)) : Nat → Option EnvEntry :=
  fun id =>
    match pairs.find? (fun p => p.1 == id) with
    | some (_, ty) => some ⟨ty, false, false, false, false⟩
    | none => none

private def parseEnvEntries (n : Nat) (toks : List String) :
    Option (List (Nat × Expr) × List String) :=
  match n with
  | 0 => some ([], toks)
  | k + 1 =>
    match toks with
    | id :: rest =>
      match parseExpr rest with
      | some (ty, r1) =>
        match parseEnvEntries k r1 with
        | some (tail, r2) => some ((id.toNat!, ty) :: tail, r2)
        | none => none
      | none => none
    | [] => none

private def handleLine (uRef : IO.Ref (UInt64 × UnaryBucket))
    (eRef : IO.Ref (UInt64 × EqBucket)) (line : String) : IO String := do
  let parts := (line.trimAscii.toString.splitOn " ").filter (· != "")
  match parts with
  | [] => return ""
  | "#" :: _ => return ""
  | ["TERM_STATIC", k, idx, ctx, op, ul] =>
    let t := PackedTerm.mkStatic (parseUInt32! k).toUInt8 (parseUInt32! idx) (parseUInt32! ctx)
      (parseBool op) (parseBool ul)
    let opT := PackedTerm.operand (t.bits ||| ((0xABCD : UInt64) <<< 48))
    return fmtTerm t opT
  | ["TERM_VAL", k, idx, ctx] =>
    let t := PackedTerm.value (parseUInt32! k).toUInt8 (parseUInt32! idx) (parseUInt32! ctx)
    let opT := PackedTerm.operand (t.bits ||| ((0x5A3C : UInt64) <<< 48))
    return fmtTerm t opT
  | ["TERM_PI", k, idx, ctx] =>
    let t := (PackedTerm.mkStatic (parseUInt32! k).toUInt8 (parseUInt32! idx) (parseUInt32! ctx)
      true true).inferredPi
    let opT := PackedTerm.operand t.bits
    return fmtTerm t opT
  | ["TERM_NAT", v] =>
    let t := PackedTerm.nat (parseUInt32! v)
    return fmtTerm t (PackedTerm.operand t.bits)
  | ["TERM_SORT", l] =>
    let t := PackedTerm.sort (parseUInt32! l)
    return fmtTerm t (PackedTerm.operand t.bits)
  | ["TERM_CONST", s] =>
    let t := PackedTerm.constant (parseUInt32! s)
    return fmtTerm t (PackedTerm.operand t.bits)
  | ["U_RESET"] =>
    let (ep, b) ← uRef.get
    let (ep', b') := b.reset ep
    uRef.set (ep', b')
    return s!"U_STATE {ep'}"
  | ["U_SET_EPOCH", ep] =>
    let (_, b) ← uRef.get
    uRef.set (parseUInt64! ep, b)
    return s!"U_STATE {parseUInt64! ep}"
  | ["U_PUT", w, code, ctx, chk, rcode, rctx] =>
    let (ep, b) ← uRef.get
    let b' := b.putInfer ep (parseFin4 w) ⟨parseUInt32! code, parseUInt32! ctx⟩
      (parseBool chk) ⟨parseUInt32! rcode, parseUInt32! rctx⟩
    uRef.set (ep, b')
    return "U_OK"
  | ["U_GET", code, ctx, req] =>
    let (ep, b) ← uRef.get
    match b.getInfer ep ⟨parseUInt32! code, parseUInt32! ctx⟩ (parseBool req) with
    | some r => return s!"U_HIT {r.code} {r.ctx}"
    | none => return "U_MISS"
  | ["U_RETAIN", dropCode] =>
    let (ep, b) ← uRef.get
    let dc := parseUInt32! dropCode
    let b' := b.retain ep (fun t => t.code != dc)
    uRef.set (ep, b')
    return "U_OK"
  | ["E_RESET"] =>
    let (ep, b) ← eRef.get
    let (ep', b') := b.reset ep
    eRef.set (ep', b')
    return s!"E_STATE {ep'}"
  | ["E_SET_EPOCH", ep] =>
    let (_, b) ← eRef.get
    eRef.set (parseUInt64! ep, b)
    return s!"E_STATE {parseUInt64! ep}"
  | ["E_PUT", w, ac, ax, bc, bx, pr, vl] =>
    let (ep, b) ← eRef.get
    let b' := b.putMode ep (parseFin4 w) ⟨parseUInt32! ac, parseUInt32! ax⟩
      ⟨parseUInt32! bc, parseUInt32! bx⟩ (parseBool pr) (parseBool vl)
    eRef.set (ep, b')
    return "E_OK"
  | ["E_GET", ac, ax, bc, bx, pr] =>
    let (ep, b) ← eRef.get
    match b.getMode ep ⟨parseUInt32! ac, parseUInt32! ax⟩
        ⟨parseUInt32! bc, parseUInt32! bx⟩ (parseBool pr) with
    | some v => return s!"E_HIT {if v then 1 else 0}"
    | none => return "E_MISS"
  | ["E_RAW", ac, ax, bc, bx] =>
    let (ep, b) ← eRef.get
    let (ca, cb) := eqCanonPair ⟨parseUInt32! ac, parseUInt32! ax⟩
      ⟨parseUInt32! bc, parseUInt32! bx⟩
    match b.findPair (ca.bits ||| ep) cb.bits with
    | some i =>
      let e := b.getAt i
      return s!"E_SLOT {e.l} {e.r}"
    | none => return "E_MISS"
  | ["E_RETAIN", dropCode] =>
    let (ep, b) ← eRef.get
    let dc := parseUInt32! dropCode
    let b' := b.retain ep (fun t => t.code != dc)
    eRef.set (ep, b')
    return "E_OK"
  | ["DEDUP", hHi1, hLo1, name1, key1, dcert1, bu1, cmp1, subOk1, deps1, bc1, subs1,
              hHi2, hLo2, name2, key2, dcert2, bu2, cmp2, subOk2, deps2, bc2, lim2] =>
    let c1 : DedupEntry := {
      hashHi := parseUInt64! hHi1, hashLo := parseUInt64! hLo1, rowName := name1,
      canonCert := ⟨key1.toNat!, parseNatList dcert1, bu1.toNat!, parseBool cmp1, parseBool subOk1⟩,
      depsCanon := parseNatList deps1, builtinsCanon := parseNatList bc1,
      subsCost := subs1.toNat!, subLimit := lim2.toNat!
    }
    let c2 : DedupEntry := {
      hashHi := parseUInt64! hHi2, hashLo := parseUInt64! hLo2, rowName := name2,
      canonCert := ⟨key2.toNat!, parseNatList dcert2, bu2.toNat!, parseBool cmp2, parseBool subOk2⟩,
      depsCanon := parseNatList deps2, builtinsCanon := parseNatList bc2,
      subsCost := subs1.toNat!, subLimit := lim2.toNat!
    }
    let hHit := c1.hashHi == c2.hashHi && c1.hashLo == c2.hashLo
    let ok := dedupProbeGuard hHit c1 c2
    return s!"DEDUP {if ok then 1 else 0} {if hHit then 1 else 0}"
  | "CHECK_EXPR" :: nEnvStr :: rest =>
    match parseEnvEntries nEnvStr.toNat! rest with
    | none => return "CHECK_ERR parse_env"
    | some (pairs, r1) =>
      match parseExpr r1 with
      | none => return "CHECK_ERR parse_expr"
      | some (e, r2) =>
        match parseExpr r2 with
        | none => return "CHECK_ERR parse_ty"
        | some (ty, _) =>
          let env := mkEnv pairs
          let keyT := packExpr 1 0 e
          let st0 := PackedCacheState.init
          let (ok1, st1) := checkPackedExpr env st0 [] keyT e ty 2
          let (ok2, st2) := checkPackedExpr env st1 [] keyT e ty 2
          let hit := (st1.unary.getInfer st1.unaryEpoch keyT true).isSome
          let (eqOk, _) := defEqPackedStep st2 keyT keyT ⟨e, []⟩ ⟨e, []⟩ false
          return s!"CHECK {if ok1 then 1 else 0} {if ok2 then 1 else 0} {if hit then 1 else 0} {if eqOk then 1 else 0}"
  | ["CLOSURE_CHECK", mode] =>
    match mode with
    | "beta_block" =>
      let args : List Closure := [⟨.sort .zero, []⟩, ⟨.sort (.succ .zero), []⟩]
      let ctx := Closure.pushBlock [] args
      let ok := ctx == [.sort (.succ .zero), .sort .zero]
      return s!"CLOSURE {if ok then 1 else 0}"
    | "enter_closed" =>
      let c := Closure.enter (.sort .zero) [.const 1] ⟨.litNat 7, []⟩
      let ok := c.denote == .sort .zero
      return s!"CLOSURE {if ok then 1 else 0}"
    | "enter_open" =>
      let c := Closure.enter (.app (.bvar 0) (.bvar 1)) [.const 9] ⟨.litNat 3, []⟩
      let ok := c.denote == .app (.litNat 3) (.const 9)
      return s!"CLOSURE {if ok then 1 else 0}"
    | "eq_cache_sym" =>
      let st0 := PackedCacheState.init
      let ta := packExpr 5 1 (.bvar 0)
      let tb := packExpr 6 2 (.bvar 0)
      let (_, st1) := defEqPackedStep st0 ta tb ⟨.sort .zero, []⟩ ⟨.sort .zero, []⟩ false
      let hitRev := st1.eq.getMode st1.eqEpoch tb ta true
      let ok := hitRev == some true
      return s!"CLOSURE {if ok then 1 else 0}"
    | _ => return s!"ERR unknown_closure {mode}"
  | _ => return s!"ERR bad_cmd {line}"

end MainCLI

def main : IO Unit := do
  let stdin ← IO.getStdin
  let uRef ← IO.mkRef (unaryNext, UnaryBucket.empty)
  let eRef ← IO.mkRef (eqNext, EqBucket.empty)
  let mut done := false
  while !done do
    let line ← stdin.getLine
    if line.isEmpty then
      done := true
    else
      let out ← MainCLI.handleLine uRef eRef line
      if !out.isEmpty then
        IO.println out
