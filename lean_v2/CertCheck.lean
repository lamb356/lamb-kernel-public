import LambKernelV2.CertKernel

/-!
# Standalone `lamb_cert_check` CLI (`CertCheck.lean`)

Thin fail-closed parser & CLI wrapper around verified `LambKernelV2.Cert`.
Modes:
- `--standard-only` (default): rejects any `n_prim > 0` or `ST PR`/`EQ PR`/`D PR`/`EX J`/`EX N`/`EX X`.
- `--allow-prim`: verifies pure declarations strictly and reports all primitive items separately.
-/

open LambKernelV2.Cert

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

private def parseHeader (line : String) : Except String CertHeader :=
  match line.splitOn " " with
  | ["LAMBCERT1", sha, cmp, nn, nl, ne, nd, ns, nq, np] => do
    if sha != "none" && !(sha.length == 64 && isHexStr sha) then throw s!"bad sha: {sha}"
    let compat ← if cmp == "v1" then pure false else if cmp == "lean4" then pure true
      else throw s!"bad compat: {cmp}"
    pure ⟨sha, compat, ← parseNat nn, ← parseNat nl, ← parseNat ne,
      ← parseNat nd, ← parseNat ns, ← parseNat nq, ← parseNat np⟩
  | _ => throw "bad LAMBCERT1 header"

private def parseNm (h : CertHeader) (c : Cert) (toks : List String) : Except String Cert :=
  match toks with
  | ["NM", "A"] =>
    if c.nmCount < h.nNames then pure { c with nmCount := c.nmCount + 1 } else throw "NM overflow"
  | ["NM", "S", p, hex] => do
    let _ ← parseLt p c.nmCount "NM"
    if !isHexStr hex || hex.length % 2 != 0 then throw "bad hex_utf8"
    if c.nmCount < h.nNames then pure { c with nmCount := c.nmCount + 1 } else throw "NM overflow"
  | ["NM", "N", p, n] => do
    let _ ← parseLt p c.nmCount "NM"; let _ ← parseNat n
    if c.nmCount < h.nNames then pure { c with nmCount := c.nmCount + 1 } else throw "NM overflow"
  | _ => throw "bad NM record"

private def parseLv (c : Cert) (toks : List String) : Except String Cert := do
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

private def parseEx (h : CertHeader) (c : Cert) (toks : List String) : Except String Cert := do
  let (e, prim) ← match toks with
    | ["EX", "B", i] => pure (CExpr.bvar (← parseNat i), false)
    | ["EX", "T", l] => pure (.sort (c.lv[← parseLt l c.lv.size "LV"]!), false)
    | "EX" :: "C" :: nm :: k :: rest => do
      let ni ← parseLt nm c.nmCount "NM"; let kn ← parseNat k
      let (lis, tl) ← takeN rest kn c.lv.size "LV"
      if !tl.isEmpty then throw "trailing EX C tokens"
      pure (.const ni (lis.map fun i => c.lv[i]!), false)
    | ["EX", "A", f, a] =>
      pure (.app (c.ex[← parseLt f c.ex.size "EX"]!) (c.ex[← parseLt a c.ex.size "EX"]!), false)
    | ["EX", "L", t, b] =>
      pure (.lam (c.ex[← parseLt t c.ex.size "EX"]!) (c.ex[← parseLt b c.ex.size "EX"]!), false)
    | ["EX", "F", t, b] =>
      pure (.pi (c.ex[← parseLt t c.ex.size "EX"]!) (c.ex[← parseLt b c.ex.size "EX"]!), false)
    | ["EX", "E", t, v, b] =>
      pure (.letE (c.ex[← parseLt t c.ex.size "EX"]!) (c.ex[← parseLt v c.ex.size "EX"]!)
        (c.ex[← parseLt b c.ex.size "EX"]!), false)
    | ["EX", "J", ind, fld, s] =>
      pure (.proj (← parseLt ind h.nNames "NM") (← parseNat fld)
        (c.ex[← parseLt s c.ex.size "EX"]!), true)
    | ["EX", "N", n] => pure (.litNat (← parseNat n), true)
    | ["EX", "X", hex] =>
      if !isHexStr hex || hex.length % 2 != 0 then throw "bad EX X hex"
      else pure (.litStr hex, true)
    | _ => throw "bad EX record"
  pure { c with ex := c.ex.push e, hasPrimExpr := c.hasPrimExpr || prim }

private def parseSt (h : CertHeader) (c : Cert) (toks : List String) : Except String Cert := do
  let r ← match toks with
    | ["ST", "BV", i, t] => pure (StepRec.bv (← parseNat i) (← parseLt t h.nExprs "EX"))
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
    | ["ST", "PR", kind, e, ty] =>
      if kind.isEmpty then throw "empty ST PR kind"
      else pure (.pr 0 (← parseLt e h.nExprs "EX") (← parseLt ty h.nExprs "EX"))
    | _ => throw "bad ST record"
  pure { c with steps := c.steps.push r }

private def parseEq (h : CertHeader) (c : Cert) (toks : List String) : Except String Cert := do
  let r ← match toks with
    | ["EQ", "RF", e] => pure (EqRec.rf (← parseLt e h.nExprs "EX"))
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
    | ["EQ", "PR", kind, l, r] =>
      if kind.isEmpty then throw "empty EQ PR kind"
      else pure (.pr 0 (← parseLt l h.nExprs "EX") (← parseLt r h.nExprs "EX"))
    | _ => throw "bad EQ record"
  pure { c with eqs := c.eqs.push r }

private def parseDecl (h : CertHeader) (c : Cert) (toks : List String) : Except String Cert := do
  let r ← match toks with
    | "D" :: "AX" :: nm :: ty :: tys :: k :: rest => do
      let (lps, tl) ← takeN rest (← parseNat k) h.nNames "NM"
      if !tl.isEmpty then throw "trailing D AX tokens"
      pure (DeclRec.ax (← parseLt nm h.nNames "NM") (← parseLt ty h.nExprs "EX")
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
    | "D" :: "PR" :: kind :: nm :: ty :: k :: rest => do
      if kind.isEmpty then throw "empty D PR kind"
      let (lps, tl) ← takeN rest (← parseNat k) h.nNames "NM"
      if !tl.isEmpty then throw "trailing D PR tokens"
      pure (.pr 0 (← parseLt nm h.nNames "NM") (← parseLt ty h.nExprs "EX") lps)
    | _ => throw "bad D record"
  pure { c with decls := c.decls.push r }

private def parseCertText (text : String) : Except String Cert := do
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
  let init : Cert := ⟨hdr, 0, #[], #[], false, #[], #[], #[], endN, lines.length⟩
  body.foldlM (fun c line =>
    match line.splitOn " " with
    | "NM" :: _ => parseNm hdr c (line.splitOn " ")
    | "LV" :: _ => parseLv c (line.splitOn " ")
    | "EX" :: _ => parseEx hdr c (line.splitOn " ")
    | "ST" :: _ => parseSt hdr c (line.splitOn " ")
    | "EQ" :: _ => parseEq hdr c (line.splitOn " ")
    | "D" :: _ => parseDecl hdr c (line.splitOn " ")
    | _ => throw s!"unknown record: {line}") init

private def parseArgs : List String → Except String (Bool × String)
  | [path] => pure (false, path)
  | ["--standard-only", path] => pure (false, path)
  | [path, "--standard-only"] => pure (false, path)
  | ["--allow-prim", path] => pure (true, path)
  | [path, "--allow-prim"] => pure (true, path)
  | _ => throw "usage: lamb_cert_check [--standard-only|--allow-prim] <cert.lambcert>"

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  | .ok (allowPrim, path) =>
    let text ← IO.FS.readFile path
    match parseCertText text with
    | .error e => IO.eprintln s!"REJECT: {e}"; return 1
    | .ok cert =>
      match checkCertStats allowPrim cert with
      | none => IO.eprintln "REJECT: verification failed"; return 1
      | some st =>
        let mode := if allowPrim then "allow-prim" else "standard-only"
        let scope := if allowPrim && (st.primDecls > 0 || st.primSteps > 0 || st.primEqs > 0 || cert.hasPrimExpr)
          then "OUTSIDE_STANDARD_ONLY_SOUNDNESS" else "PURE_CIC_VERIFIED"
        IO.println s!"OK mode={mode} scope={scope} pure_decls={st.pureDecls} prim_decls={st.primDecls} prim_steps={st.primSteps} prim_eqs={st.primEqs} has_prim_expr={cert.hasPrimExpr} used_axioms={st.usedAxioms.reverse}"
        return 0
