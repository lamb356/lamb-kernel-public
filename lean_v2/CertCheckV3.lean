import LambKernelV2.CertCIQ2

/-!
# Standalone `lamb_cert_check_v3` CLI (`CertCheckV3.lean`)

Thin fail-closed parser & CLI wrapper around verified `LambKernelV2.CertCIQ2`.
Modes:
- `--standard-ciq3` (default): accepts `PURE_CIC_VERIFIED`, `CIC_IND_QUOT_VERIFIED`,
  or `CIC_IND_QUOT_LIT_VERIFIED`; rejects ANY `n_prim > 0`, `ST PR`/`EQ PR`/`D PR`,
  `sorryAx`, `unsafe`, or `partial`/`_unsafe_rec`.
- `--standard-ciq`: preserves `v7` semantics (rejects `n_lit > 0`, `n_mn_ind > 0`,
  `EX N`, `EX X`, `n_prim > 0`).
- `--standard-only`: pure CIC only.
- `--allow-prim`: verifies pure + CIQ + lit + MI declarations strictly and reports
  `scope=OUTSIDE_VERIFIED_SOUNDNESS` when any primitive item (or `sorryAx`/`_unsafe_rec`)
  is present.
-/

open LambKernelV2.Cert LambKernelV2.CertCIQ LambKernelV2.CertCIQ2

private def isHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def isHexStr (s : String) : Bool := s.all isHexChar

private def parseNat (s : String) : Except String Nat :=
  if s.isEmpty || !s.all (fun c => '0' ≤ c && c ≤ '9') then throw s!"bad nat: {s}"
  else match s.toNat? with | some n => pure n | none => throw s!"bad nat: {s}"

private def parseLt (s : String) (bound : Nat) (tag : String) : Except String Nat := do
  let n ← parseNat s
  if n < bound then pure n else throw s!"{tag} index {n} >= {bound}"

private def takeN (xs : List String) (k : Nat) (bound : Nat) (tag : String) :
    Except String (List Nat × List String) :=
  match k with
  | 0 => pure ([], xs)
  | m + 1 => match xs with
    | [] => throw s!"missing {tag} index"
    | s :: rest => do
      let v ← parseLt s bound tag
      let (vs, tl) ← takeN rest m bound tag
      pure (v :: vs, tl)

private def parseCtors3 (h : CertHeader3) :
    Nat → List String → Except String (List CtorDeclRec × List String)
  | 0, xs => pure ([], xs)
  | k + 1, cnm :: cty :: ctys :: nf :: rest => do
    let cr : CtorDeclRec := ⟨← parseLt cnm h.nNames "NM", ← parseLt cty h.nExprs "EX",
      ← parseLt ctys h.nSteps "ST", ← parseNat nf⟩
    let (crs, tl) ← parseCtors3 h k rest
    pure (cr :: crs, tl)
  | _, _ => throw "malformed ctor record"

private def parseMiTypes (h : CertHeader3) :
    Nat → List String → Except String (List MutIndMemberRec × List String)
  | 0, xs => pure ([], xs)
  | k + 1, indNm :: ty :: tyS :: ni :: ncStr :: rest => do
    let (ctors, r1) ← parseCtors3 h (← parseNat ncStr) rest
    match r1 with
    | recNm :: recTy :: elcStr :: elnStr :: r2 =>
      let elc ← parseNat elcStr
      let eln ← if elc == 1 then parseLt elnStr h.nNames "NM"
        else if elc == 0 then
          if elnStr == "0" then pure 0 else throw s!"bad elim_lv_nm for 0: {elnStr}"
        else throw s!"bad elim_lv_count: {elc}"
      let mr : MutIndMemberRec :=
        ⟨← parseLt indNm h.nNames "NM", ← parseLt ty h.nExprs "EX",
          ← parseLt tyS h.nSteps "ST", ← parseNat ni, ctors,
          ← parseLt recNm h.nNames "NM", ← parseLt recTy h.nExprs "EX", elc, eln⟩
      let (mrs, tl) ← parseMiTypes h k r2
      pure (mr :: mrs, tl)
    | _ => throw "malformed D MI member tail"
  | _, _ => throw "malformed D MI member record"

private def parseMiAux (h : CertHeader3) :
    Nat → List String → Except String (List AuxIndSpec × List String)
  | 0, xs => pure ([], xs)
  | k + 1, auxNm :: np :: ni :: nc :: rest => do
    let ncN ← parseNat nc
    let (cnms, r1) ← takeN rest ncN h.nNames "NM"
    let spec : AuxIndSpec := ⟨← parseLt auxNm h.nNames "NM", ← parseNat np, ← parseNat ni, ncN, cnms⟩
    let (specs, tl) ← parseMiAux h k r1
    pure (spec :: specs, tl)
  | _, _ => throw "malformed D MI aux record"

private def parseHeader (line : String) : Except String CertHeader3 :=
  match line.splitOn " " with
  | ["LAMBCERT3", sha, cmp, nn, nl, ne, nd, ns, nq, np, nc, nlit, nmi] => do
    if sha != "none" && !(sha.length == 64 && isHexStr sha) then throw s!"bad sha: {sha}"
    let compat ← if cmp == "v1" then pure false else if cmp == "lean4" then pure true
      else throw s!"bad compat: {cmp}"
    pure ⟨sha, compat, ← parseNat nn, ← parseNat nl, ← parseNat ne,
      ← parseNat nd, ← parseNat ns, ← parseNat nq, ← parseNat np, ← parseNat nc,
      ← parseNat nlit, ← parseNat nmi⟩
  | _ => throw "bad LAMBCERT3 header"

private def bytesToUtf8String (bs : List Nat) : Option String :=
  match decodeUtf8Bytes bs with
  | some cps =>
    let chars := cps.map fun cp =>
      if h : cp.isValidChar then Char.ofNatAux cp h else '\x00'
    some (String.ofList chars)
  | none => none

private def updateHints (h : NameHints) (idx : Nat) (path : List String) : NameHints :=
  let h := if path.any (· == "_unsafe_rec") then { h with unsafeRecNms := idx :: h.unsafeRecNms } else h
  match path with
  | ["Nat"] => { h with natNm := some idx }
  | ["Nat", "pred"] => { h with natPredNm := some idx }
  | ["Nat", "brecOn"] => { h with natBrecOnNm := some idx }
  | ["Nat", "add"] => { h with natAddNm := some idx }
  | ["Nat", "sub"] => { h with natSubNm := some idx }
  | ["Nat", "mul"] => { h with natMulNm := some idx }
  | ["Nat", "div"] => { h with natDivNm := some idx }
  | ["Nat", "mod"] => { h with natModNm := some idx }
  | ["Nat", "pow"] => { h with natPowNm := some idx }
  | ["Nat", "beq"] => { h with natBeqNm := some idx }
  | ["Nat", "ble"] => { h with natBleNm := some idx }
  | ["Nat", "add", "_f"] => { h with natAddFNm := some idx }
  | ["Nat", "sub", "_f"] => { h with natSubFNm := some idx }
  | ["Nat", "mul", "_f"] => { h with natMulFNm := some idx }
  | ["Nat", "pow", "_f"] => { h with natPowFNm := some idx }
  | ["Nat", "beq", "_f"] => { h with natBeqFNm := some idx }
  | ["Nat", "ble", "_f"] => { h with natBleFNm := some idx }
  | ["Nat", "div", "go"] => { h with natDivGoNm := some idx }
  | ["Nat", "modCore"] => { h with natModCoreNm := some idx }
  | ["Nat", "decLt"] => { h with natDecLtNm := some idx }
  | ["Nat", "decLe"] => { h with natDecLeNm := some idx }
  | ["Bool"] => { h with boolNm := some idx }
  | ["List"] => { h with listNm := some idx }
  | ["Char"] => { h with charNm := some idx }
  | ["Char", "ofNat"] => { h with charOfNatNm := some idx }
  | ["String"] => { h with strNm := some idx }
  | ["String", "ofList"] => { h with strOfListNm := some idx }
  | ["OfNat", "ofNat"] => { h with ofNatNm := some idx }
  | ["instOfNatNat"] => { h with instOfNatNatNm := some idx }
  | ["dite"] => { h with diteNm := some idx }
  | ["ite"] => { h with iteNm := some idx }
  | ["LT", "lt"] => { h with ltLtNm := some idx }
  | ["LE", "le"] => { h with leLeNm := some idx }
  | ["instLTNat"] => { h with instLTNatNm := some idx }
  | ["instLENat"] => { h with instLENatNm := some idx }
  | ["sorryAx"] => { h with sorryAxNm := some idx }
  | _ => h

private structure ParseState where
  cert : Cert3
  nmPaths : Array (List String)

private def parseRecSuffix (seg : String) : Option Nat :=
  match seg.toList with
  | 'r' :: 'e' :: 'c' :: '_' :: ds =>
    let rest := String.ofList ds
    if !ds.isEmpty && ds.all (fun c => '0' ≤ c && c ≤ '9') then
      match rest.toNat? with
      | some k => if k ≥ 1 && toString k == rest then some k else none
      | none => none
    else none
  | _ => none

private def parseNm (h : CertHeader3) (ps : ParseState) (toks : List String) : Except String ParseState := do
  let c := ps.cert
  if c.nmCount ≥ h.nNames then throw "NM overflow"
  let idx := c.nmCount
  match toks with
  | ["NM", "A"] =>
    pure ⟨{ c with nmCount := idx + 1 }, ps.nmPaths.push []⟩
  | ["NM", "S", p, hex] => do
    let pi ← parseLt p idx "NM"
    if !isHexStr hex || hex.length % 2 != 0 then throw "bad hex_utf8"
    let seg ← match (hexCharsToBytes hex.toList).bind bytesToUtf8String with
      | some s => pure s
      | none => throw "invalid UTF-8 in NM S"
    let path := ps.nmPaths[pi]! ++ [seg]
    let h1 := updateHints c.hints idx path
    let h2 := match parseRecSuffix seg with
      | some k => { h1 with auxRecMap := (pi, k, idx) :: h1.auxRecMap }
      | none => h1
    pure ⟨{ c with nmCount := idx + 1, hints := h2 }, ps.nmPaths.push path⟩
  | ["NM", "N", p, n] => do
    let pi ← parseLt p idx "NM"
    let kv ← parseNat n
    let path := ps.nmPaths[pi]! ++ [toString kv]
    pure ⟨{ c with nmCount := idx + 1, hints := updateHints c.hints idx path }, ps.nmPaths.push path⟩
  | _ => throw "bad NM record"

private def parseLv (c : Cert3) (toks : List String) : Except String Cert3 := do
  let l ← match toks with
    | ["LV", "Z"] => pure CLevel.zero
    | ["LV", "S", a] => pure (.succ (c.lv[← parseLt a c.lv.size "LV"]!))
    | ["LV", "M", a, b] =>
      pure (.max (c.lv[← parseLt a c.lv.size "LV"]!) (c.lv[← parseLt b c.lv.size "LV"]!))
    | ["LV", "I", a, b] =>
      pure (.imax (c.lv[← parseLt a c.lv.size "LV"]!) (c.lv[← parseLt b c.lv.size "LV"]!))
    | ["LV", "P", n] => pure (.param (← parseLt n c.nmCount "NM"))
    | _ => throw "bad LV record"
  pure { c with lv := c.lv.push l }

private def parseEx (h : CertHeader3) (c : Cert3) (toks : List String) : Except String Cert3 := do
  let (e, isProj, isLit) ← match toks with
    | ["EX", "B", i] => pure (CExpr.bvar (← parseNat i), false, false)
    | ["EX", "T", l] => pure (.sort (c.lv[← parseLt l c.lv.size "LV"]!), false, false)
    | "EX" :: "C" :: nm :: k :: rest => do
      let ni ← parseLt nm c.nmCount "NM"; let kn ← parseNat k
      let (lis, tl) ← takeN rest kn c.lv.size "LV"
      if !tl.isEmpty then throw "trailing EX C tokens"
      pure (.const ni (lis.map fun i => c.lv[i]!), false, false)
    | ["EX", "A", f, a] =>
      pure (.app (c.ex[← parseLt f c.ex.size "EX"]!) (c.ex[← parseLt a c.ex.size "EX"]!), false, false)
    | ["EX", "L", t, b] =>
      pure (.lam (c.ex[← parseLt t c.ex.size "EX"]!) (c.ex[← parseLt b c.ex.size "EX"]!), false, false)
    | ["EX", "F", t, b] =>
      pure (.pi (c.ex[← parseLt t c.ex.size "EX"]!) (c.ex[← parseLt b c.ex.size "EX"]!), false, false)
    | ["EX", "E", t, v, b] =>
      pure (.letE (c.ex[← parseLt t c.ex.size "EX"]!) (c.ex[← parseLt v c.ex.size "EX"]!)
        (c.ex[← parseLt b c.ex.size "EX"]!), false, false)
    | ["EX", "J", ind, fld, s] =>
      pure (.proj (← parseLt ind h.nNames "NM") (← parseNat fld)
        (c.ex[← parseLt s c.ex.size "EX"]!), true, false)
    | ["EX", "N", n] => pure (.litNat (← parseNat n), false, true)
    | ["EX", "X", hex] =>
      if !isHexStr hex || hex.length % 2 != 0 then throw "bad EX X hex"
      else match decodeUtf8Hex hex with
        | some _ => pure (.litStr hex, false, true)
        | none => throw "invalid UTF-8/scalar in EX X"
    | _ => throw "bad EX record"
  pure { c with
    ex := c.ex.push e,
    hasProjExpr := c.hasProjExpr || isProj,
    hasLitExpr := c.hasLitExpr || isLit }

private def parseSt (h : CertHeader3) (c : Cert3) (toks : List String) : Except String Cert3 := do
  let r ← match toks with
    | ["ST", "BV", i, t] => pure (StepRec3.bv (← parseNat i) (← parseLt t h.nExprs "EX"))
    | ["ST", "SO", l] => pure (.so (← parseLt l h.nLevels "LV"))
    | "ST" :: "CN" :: nm :: k :: rest => do
      let ni ← parseLt nm h.nNames "NM"; let kn ← parseNat k
      let (lis, tl) ← takeN rest kn h.nLevels "LV"
      if !tl.isEmpty then throw "trailing ST CN tokens"
      pure (.cn ni lis)
    | ["ST", "AP", fs, as, ae] =>
      pure (.ap (← parseLt fs c.steps.size "ST") (← parseLt as c.steps.size "ST")
        (← parseLt ae h.nEqs "EQ"))
    | ["ST", "LM", de, ds, bs] =>
      pure (.lm (← parseLt de h.nExprs "EX") (← parseLt ds c.steps.size "ST")
        (← parseLt bs c.steps.size "ST"))
    | ["ST", "PI", de, ds, cs] =>
      pure (.pi (← parseLt de h.nExprs "EX") (← parseLt ds c.steps.size "ST")
        (← parseLt cs c.steps.size "ST"))
    | ["ST", "LT", te, ve, ts, vs, vq, bs] =>
      pure (.lt (← parseLt te h.nExprs "EX") (← parseLt ve h.nExprs "EX")
        (← parseLt ts c.steps.size "ST") (← parseLt vs c.steps.size "ST")
        (← parseLt vq h.nEqs "EQ") (← parseLt bs c.steps.size "ST"))
    | ["ST", "CV", is, eq] =>
      pure (.cv (← parseLt is c.steps.size "ST") (← parseLt eq h.nEqs "EQ"))
    | ["ST", "PJ", ind, fld, ss, ste, fss] =>
      pure (.pj (← parseLt ind h.nNames "NM") (← parseNat fld)
        (← parseLt ss c.steps.size "ST") (← parseLt ste h.nEqs "EQ")
        (← parseLt fss h.nSteps "ST"))
    | ["ST", "LN", ex, natNm] =>
      pure (.ln (← parseLt ex h.nExprs "EX") (← parseLt natNm h.nNames "NM"))
    | ["ST", "LS", ex, strNm] =>
      pure (.ls (← parseLt ex h.nExprs "EX") (← parseLt strNm h.nNames "NM"))
    | ["ST", "PR", kind, e, ty] =>
      if kind.isEmpty then throw "empty ST PR kind"
      else pure (.pr 0 (← parseLt e h.nExprs "EX") (← parseLt ty h.nExprs "EX"))
    | _ => throw "bad ST record"
  pure { c with steps := c.steps.push r }

private def parseEq (h : CertHeader3) (c : Cert3) (toks : List String) : Except String Cert3 := do
  let r ← match toks with
    | ["EQ", "RF", e] => pure (EqRec3.rf (← parseLt e h.nExprs "EX"))
    | ["EQ", "SY", q] => pure (.sy (← parseLt q c.eqs.size "EQ"))
    | ["EQ", "TR", q1, q2] =>
      pure (.tr (← parseLt q1 c.eqs.size "EQ") (← parseLt q2 c.eqs.size "EQ"))
    | ["EQ", "SL", l1, l2] =>
      pure (.sl (← parseLt l1 h.nLevels "LV") (← parseLt l2 h.nLevels "LV"))
    | "EQ" :: "CL" :: nm :: k :: rest => do
      let ni ← parseLt nm h.nNames "NM"; let kn ← parseNat k
      let (l1, r1) ← takeN rest kn h.nLevels "LV"
      let (l2, tl) ← takeN r1 kn h.nLevels "LV"
      if !tl.isEmpty then throw "trailing EQ CL tokens"
      pure (.cl ni l1 l2)
    | ["EQ", "BT", d, b, a] =>
      pure (.bt (← parseLt d h.nExprs "EX") (← parseLt b h.nExprs "EX") (← parseLt a h.nExprs "EX"))
    | ["EQ", "ZT", t, v, b] =>
      pure (.zt (← parseLt t h.nExprs "EX") (← parseLt v h.nExprs "EX") (← parseLt b h.nExprs "EX"))
    | ["EQ", "DL", i] => pure (.dl (← parseNat i))
    | "EQ" :: "DC" :: nm :: k :: rest => do
      let ni ← parseLt nm h.nNames "NM"; let kn ← parseNat k
      let (ls, tl) ← takeN rest kn h.nLevels "LV"
      if !tl.isEmpty then throw "trailing EQ DC tokens"
      pure (.dc ni ls)
    | ["EQ", "EL", fn, d, q] =>
      pure (.el (← parseLt fn h.nExprs "EX") (← parseLt d h.nExprs "EX")
        (← parseLt q c.eqs.size "EQ"))
    | ["EQ", "ER", d, b, fn, q] =>
      pure (.er (← parseLt d h.nExprs "EX") (← parseLt b h.nExprs "EX")
        (← parseLt fn h.nExprs "EX") (← parseLt q c.eqs.size "EQ"))
    | ["EQ", "CA", fe, ae] =>
      pure (.ca (← parseLt fe c.eqs.size "EQ") (← parseLt ae c.eqs.size "EQ"))
    | ["EQ", "CLM", de, be] =>
      pure (.clm (← parseLt de c.eqs.size "EQ") (← parseLt be c.eqs.size "EQ"))
    | ["EQ", "CPI", de, ce] =>
      pure (.cpi (← parseLt de c.eqs.size "EQ") (← parseLt ce c.eqs.size "EQ"))
    | ["EQ", "CLT", te, ve, be] =>
      pure (.clt (← parseLt te c.eqs.size "EQ") (← parseLt ve c.eqs.size "EQ")
        (← parseLt be c.eqs.size "EQ"))
    | ["EQ", "PF", d1, d2, teq, s0] =>
      pure (.pf (← parseLt d1 h.nSteps "ST") (← parseLt d2 h.nSteps "ST")
        (← parseLt teq c.eqs.size "EQ") (← parseLt s0 h.nSteps "ST"))
    | "EQ" :: "IO" :: recNm :: lsk :: rest => do
      let rn ← parseLt recNm h.nNames "NM"
      let (ls, r1) ← takeN rest (← parseNat lsk) h.nLevels "LV"
      match r1 with
      | argsk :: r2 =>
        let (args, tl) ← takeN r2 (← parseNat argsk) h.nExprs "EX"
        if !tl.isEmpty then throw "trailing EQ IO tokens"
        pure (.io rn ls args)
      | [] => throw "missing EQ IO args_k"
    | ["EQ", "QR", liftNm, lu, lv, a, r, b, f, hh, av] =>
      pure (.qr (← parseLt liftNm h.nNames "NM") (← parseLt lu h.nLevels "LV")
        (← parseLt lv h.nLevels "LV") (← parseLt a h.nExprs "EX") (← parseLt r h.nExprs "EX")
        (← parseLt b h.nExprs "EX") (← parseLt f h.nExprs "EX") (← parseLt hh h.nExprs "EX")
        (← parseLt av h.nExprs "EX"))
    | "EQ" :: "PRJ" :: indNm :: fld :: ctorNm :: lsk :: rest => do
      let inN ← parseLt indNm h.nNames "NM"
      let fN ← parseNat fld
      let cn ← parseLt ctorNm h.nNames "NM"
      let (ls, r1) ← takeN rest (← parseNat lsk) h.nLevels "LV"
      match r1 with
      | argsk :: r2 =>
        let (args, tl) ← takeN r2 (← parseNat argsk) h.nExprs "EX"
        if !tl.isEmpty then throw "trailing EQ PRJ tokens"
        pure (.prj inN fN cn ls args)
      | [] => throw "missing EQ PRJ args_k"
    | ["EQ", "CPJ", indNm, fld, seq] =>
      pure (.cpj (← parseLt indNm h.nNames "NM") (← parseNat fld)
        (← parseLt seq c.eqs.size "EQ"))
    | ["EQ", "LN", ex] =>
      pure (.ln (← parseLt ex h.nExprs "EX"))
    | ["EQ", "LO", opS, opNm, aEx, bEx, resEx] => do
      let op ← match natOpFromStr opS with
        | some o => pure o
        | none => throw s!"bad EQ LO op: {opS}"
      pure (.lo op (← parseLt opNm h.nNames "NM") (← parseLt aEx h.nExprs "EX")
        (← parseLt bEx h.nExprs "EX") (← parseLt resEx h.nExprs "EX"))
    | ["EQ", "LS", ex, ofListNm] =>
      pure (.ls (← parseLt ex h.nExprs "EX") (← parseLt ofListNm h.nNames "NM"))
    | ["EQ", "PR", kind, l, r] =>
      if kind.isEmpty then throw "empty EQ PR kind"
      else pure (.pr 0 (← parseLt l h.nExprs "EX") (← parseLt r h.nExprs "EX"))
    | _ => throw "bad EQ record"
  pure { c with eqs := c.eqs.push r }

private def parseDecl (h : CertHeader3) (c : Cert3) (toks : List String) : Except String Cert3 := do
  let r ← match toks with
    | "D" :: "AX" :: nm :: ty :: tys :: k :: rest => do
      let (lps, tl) ← takeN rest (← parseNat k) h.nNames "NM"
      if !tl.isEmpty then throw "trailing D AX tokens"
      pure (DeclRec3.ax (← parseLt nm h.nNames "NM") (← parseLt ty h.nExprs "EX")
        (← parseLt tys h.nSteps "ST") lps)
    | "D" :: "DF" :: nm :: ty :: val :: tys :: vals :: veq :: sf :: k :: rest => do
      let safe ← if sf == "1" then pure true else if sf == "0" then pure false
        else throw s!"bad safe flag: {sf}"
      let (lps, tl) ← takeN rest (← parseNat k) h.nNames "NM"
      if !tl.isEmpty then throw "trailing D DF tokens"
      pure (.df (← parseLt nm h.nNames "NM") (← parseLt ty h.nExprs "EX")
        (← parseLt val h.nExprs "EX") (← parseLt tys h.nSteps "ST")
        (← parseLt vals h.nSteps "ST") (← parseLt veq h.nEqs "EQ") safe lps)
    | "D" :: "TH" :: nm :: ty :: val :: tys :: vals :: veq :: k :: rest => do
      let (lps, tl) ← takeN rest (← parseNat k) h.nNames "NM"
      if !tl.isEmpty then throw "trailing D TH tokens"
      pure (.th (← parseLt nm h.nNames "NM") (← parseLt ty h.nExprs "EX")
        (← parseLt val h.nExprs "EX") (← parseLt tys h.nSteps "ST")
        (← parseLt vals h.nSteps "ST") (← parseLt veq h.nEqs "EQ") lps)
    | "D" :: "OP" :: nm :: ty :: val :: tys :: vals :: veq :: k :: rest => do
      let (lps, tl) ← takeN rest (← parseNat k) h.nNames "NM"
      if !tl.isEmpty then throw "trailing D OP tokens"
      pure (.op (← parseLt nm h.nNames "NM") (← parseLt ty h.nExprs "EX")
        (← parseLt val h.nExprs "EX") (← parseLt tys h.nSteps "ST")
        (← parseLt vals h.nSteps "ST") (← parseLt veq h.nEqs "EQ") lps)
    | "D" :: "IN" :: indNm :: ty :: tyS :: np :: ni :: unS :: klp :: rest => do
      let isUnsafe ← if unS == "1" then pure true else if unS == "0" then pure false
        else throw s!"bad is_unsafe flag: {unS}"
      let (lps, r1) ← takeN rest (← parseNat klp) h.nNames "NM"
      match r1 with
      | ncStr :: r2 =>
        let (ctors, r3) ← parseCtors3 h (← parseNat ncStr) r2
        match r3 with
        | [recNm, recTy, elcStr, elnStr] =>
          let elc ← parseNat elcStr
          let eln ← if elc == 1 then parseLt elnStr h.nNames "NM"
            else if elc == 0 then
              if elnStr == "0" then pure 0 else throw s!"bad elim_lv_nm for 0: {elnStr}"
            else throw s!"bad elim_lv_count: {elc}"
          pure (.ind (← parseLt indNm h.nNames "NM") (← parseLt ty h.nExprs "EX")
            (← parseLt tyS h.nSteps "ST") (← parseNat np) (← parseNat ni) isUnsafe
            lps ctors (← parseLt recNm h.nNames "NM") (← parseLt recTy h.nExprs "EX") elc eln)
        | _ => throw "bad D IN tail"
      | [] => throw "missing D IN n_ctors"
    | ["D", "QT", qn, mn, ln, inN, eqn] =>
      pure (.qt (← parseLt qn h.nNames "NM") (← parseLt mn h.nNames "NM")
        (← parseLt ln h.nNames "NM") (← parseLt inN h.nNames "NM")
        (← parseLt eqn h.nNames "NM"))
    | "D" :: "MI" :: npS :: unS :: klpS :: rest => do
      let isUnsafe ← if unS == "1" then pure true else if unS == "0" then pure false
        else throw s!"bad D MI is_unsafe flag: {unS}"
      let (lps, r1) ← takeN rest (← parseNat klpS) h.nNames "NM"
      match r1 with
      | ntS :: r2 =>
        let nt ← parseNat ntS
        let (members, r3) ← parseMiTypes h nt r2
        match r3 with
        | naS :: r4 =>
          let (auxs, tl) ← parseMiAux h (← parseNat naS) r4
          if !tl.isEmpty then throw "trailing D MI tokens"
          pure (.mi (← parseNat npS) isUnsafe lps members auxs)
        | [] => throw "missing D MI n_aux"
      | [] => throw "missing D MI n_types"
    | "D" :: "PR" :: kind :: nm :: ty :: k :: rest => do
      if kind.isEmpty then throw "empty D PR kind"
      let (lps, tl) ← takeN rest (← parseNat k) h.nNames "NM"
      if !tl.isEmpty then throw "trailing D PR tokens"
      pure (.pr 0 (← parseLt nm h.nNames "NM") (← parseLt ty h.nExprs "EX") lps)
    | _ => throw "bad D record"
  pure { c with decls := c.decls.push r }

private def parseCertText (text : String) : Except String Cert3 := do
  let raw := text.splitOn "\n"
  let lines := match raw.reverse with | "" :: rs => rs.reverse | _ => raw
  if lines.length < 2 then throw "certificate too short"
  if lines.any (fun l => l.isEmpty || l.contains '\r' || l.contains '\t') then
    throw "empty/CR/tab line rejected"
  let hdr ← parseHeader lines.head!
  let tail := lines.tail!
  let endLine := tail.getLast!
  let body := tail.dropLast
  let endN ← match endLine.splitOn " " with
    | ["END", n] => parseNat n
    | _ => throw "missing or malformed END line"
  if endN != lines.length then throw s!"END mismatch: {endN} != {lines.length}"
  let initCert : Cert3 := ⟨hdr, 0, {}, #[], #[], false, false, #[], #[], #[], endN, lines.length⟩
  let initState : ParseState := ⟨initCert, #[]⟩
  let fin ← body.foldlM (fun ps line =>
    let toks := line.splitOn " "
    match toks with
    | "NM" :: _ => parseNm hdr ps toks
    | "LV" :: _ => do pure { ps with cert := ← parseLv ps.cert toks }
    | "EX" :: _ => do pure { ps with cert := ← parseEx hdr ps.cert toks }
    | "ST" :: _ => do pure { ps with cert := ← parseSt hdr ps.cert toks }
    | "EQ" :: _ => do pure { ps with cert := ← parseEq hdr ps.cert toks }
    | "D" :: _ => do pure { ps with cert := ← parseDecl hdr ps.cert toks }
    | _ => throw s!"unknown record: {line}") initState
  pure fin.cert

private def parseArgs : List String → Except String (CIQ3Mode × String)
  | [path] => pure (.standardCiq3, path)
  | ["--standard-ciq3", path] => pure (.standardCiq3, path)
  | [path, "--standard-ciq3"] => pure (.standardCiq3, path)
  | ["--standard-ciq", path] => pure (.standardCiq, path)
  | [path, "--standard-ciq"] => pure (.standardCiq, path)
  | ["--standard-only", path] => pure (.standardOnly, path)
  | [path, "--standard-only"] => pure (.standardOnly, path)
  | ["--allow-prim", path] => pure (.allowPrim, path)
  | [path, "--allow-prim"] => pure (.allowPrim, path)
  | _ => throw "usage: lamb_cert_check_v3 [--standard-ciq3|--standard-ciq|--standard-only|--allow-prim] <cert.lambcert3>"

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  | .ok (mode, path) =>
    let text ← IO.FS.readFile path
    match parseCertText text with
    | .error e => IO.eprintln s!"REJECT: {e}"; return 1
    | .ok cert =>
      match checkCertV3Stats mode cert with
      | none => IO.eprintln "REJECT: verification failed"; return 1
      | some st =>
        let modeStr := match mode with
          | .standardOnly => "standard-only"
          | .standardCiq => "standard-ciq"
          | .standardCiq3 => "standard-ciq3"
          | .allowPrim => "allow-prim"
        let badAxiom := st.declaredUnsafe || st.usedAxioms.any (fun nm =>
          cert.hints.sorryAxNm == some nm || cert.hints.unsafeRecNms.contains nm)
        let hasPrim := st.primDecls > 0 || st.primSteps > 0 || st.primEqs > 0 || badAxiom
        let hasLitMi := st.litItems > 0 || st.miDecls > 0 || cert.hasLitExpr
        let hasCiq := st.ciqDecls > 0 || st.ciqSteps > 0 || st.ciqEqs > 0 || cert.hasProjExpr
        let scope := if hasPrim then "OUTSIDE_VERIFIED_SOUNDNESS"
          else if hasLitMi then "CIC_IND_QUOT_LIT_VERIFIED"
          else if hasCiq then "CIC_IND_QUOT_VERIFIED"
          else "PURE_CIC_VERIFIED"
        IO.println s!"OK mode={modeStr} scope={scope} pure_decls={st.pureDecls} ciq_decls={st.ciqDecls} ciq_steps={st.ciqSteps} ciq_eqs={st.ciqEqs} lit_items={st.litItems} mi_decls={st.miDecls} prim_decls={st.primDecls} prim_steps={st.primSteps} prim_eqs={st.primEqs} has_proj_expr={cert.hasProjExpr} has_lit_expr={cert.hasLitExpr} used_axioms={st.usedAxioms.reverse}"
        return 0
