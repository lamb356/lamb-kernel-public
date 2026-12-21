import LambKernelV2.CertCIQ

/-!
# Standalone `lamb_cert_check_v2` CLI (`CertCheckV2.lean`)

Thin fail-closed parser & CLI wrapper around verified `LambKernelV2.CertCIQ`.
Modes:
- `--standard-ciq` (default): accepts `PURE_CIC_VERIFIED` or `CIC_IND_QUOT_VERIFIED`;
  rejects any `n_prim > 0` or `ST PR`/`EQ PR`/`D PR`/`EX N`/`EX X`.
- `--standard-only`: accepts `PURE_CIC_VERIFIED` only (rejects `n_ciq > 0`, `EX J`, and all prims).
- `--allow-prim`: verifies pure & CIQ declarations strictly and reports `OUTSIDE_CIQ_SOUNDNESS`
  when any primitive item is present.
-/

open LambKernelV2.Cert LambKernelV2.CertCIQ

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

private def parseCtors (h : CertHeader2) :
    Nat → List String → Except String (List CtorDeclRec × List String)
  | 0, xs => pure ([], xs)
  | k + 1, cnm :: cty :: ctys :: nf :: rest => do
    let cr : CtorDeclRec := ⟨← parseLt cnm h.nNames "NM", ← parseLt cty h.nExprs "EX",
      ← parseLt ctys h.nSteps "ST", ← parseNat nf⟩
    let (crs, tl) ← parseCtors h k rest
    pure (cr :: crs, tl)
  | _, _ => throw "malformed ctor record in D IN"

private def parseHeader (line : String) : Except String CertHeader2 :=
  match line.splitOn " " with
  | ["LAMBCERT2", sha, cmp, nn, nl, ne, nd, ns, nq, np, nc] => do
    if sha != "none" && !(sha.length == 64 && isHexStr sha) then throw s!"bad sha: {sha}"
    let compat ← if cmp == "v1" then pure false else if cmp == "lean4" then pure true
      else throw s!"bad compat: {cmp}"
    pure ⟨sha, compat, ← parseNat nn, ← parseNat nl, ← parseNat ne,
      ← parseNat nd, ← parseNat ns, ← parseNat nq, ← parseNat np, ← parseNat nc⟩
  | _ => throw "bad LAMBCERT2 header"

private def parseNm (h : CertHeader2) (c : Cert2) (toks : List String) : Except String Cert2 :=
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

private def parseLv (c : Cert2) (toks : List String) : Except String Cert2 := do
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

private def parseEx (h : CertHeader2) (c : Cert2) (toks : List String) : Except String Cert2 := do
  let (e, isProj, isPrim) ← match toks with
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
      else pure (.litStr hex, false, true)
    | _ => throw "bad EX record"
  pure { c with
    ex := c.ex.push e,
    hasProjExpr := c.hasProjExpr || isProj,
    hasPrimExpr := c.hasPrimExpr || isPrim }

private def parseSt (h : CertHeader2) (c : Cert2) (toks : List String) : Except String Cert2 := do
  let r ← match toks with
    | ["ST", "BV", i, t] => pure (StepRec2.bv (← parseNat i) (← parseLt t h.nExprs "EX"))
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
    | ["ST", "PR", kind, e, ty] =>
      if kind.isEmpty then throw "empty ST PR kind"
      else pure (.pr 0 (← parseLt e h.nExprs "EX") (← parseLt ty h.nExprs "EX"))
    | _ => throw "bad ST record"
  pure { c with steps := c.steps.push r }

private def parseEq (h : CertHeader2) (c : Cert2) (toks : List String) : Except String Cert2 := do
  let r ← match toks with
    | ["EQ", "RF", e] => pure (EqRec2.rf (← parseLt e h.nExprs "EX"))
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
    | ["EQ", "PR", kind, l, r] =>
      if kind.isEmpty then throw "empty EQ PR kind"
      else pure (.pr 0 (← parseLt l h.nExprs "EX") (← parseLt r h.nExprs "EX"))
    | _ => throw "bad EQ record"
  pure { c with eqs := c.eqs.push r }

private def parseDecl (h : CertHeader2) (c : Cert2) (toks : List String) : Except String Cert2 := do
  let r ← match toks with
    | "D" :: "AX" :: nm :: ty :: tys :: k :: rest => do
      let (lps, tl) ← takeN rest (← parseNat k) h.nNames "NM"
      if !tl.isEmpty then throw "trailing D AX tokens"
      pure (DeclRec2.ax (← parseLt nm h.nNames "NM") (← parseLt ty h.nExprs "EX")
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
        let (ctors, r3) ← parseCtors h (← parseNat ncStr) r2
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
    | "D" :: "PR" :: kind :: nm :: ty :: k :: rest => do
      if kind.isEmpty then throw "empty D PR kind"
      let (lps, tl) ← takeN rest (← parseNat k) h.nNames "NM"
      if !tl.isEmpty then throw "trailing D PR tokens"
      pure (.pr 0 (← parseLt nm h.nNames "NM") (← parseLt ty h.nExprs "EX") lps)
    | _ => throw "bad D record"
  pure { c with decls := c.decls.push r }

private def parseCertText (text : String) : Except String Cert2 := do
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
  let init : Cert2 := ⟨hdr, 0, #[], #[], false, false, #[], #[], #[], endN, lines.length⟩
  body.foldlM (fun c line =>
    let toks := line.splitOn " "
    match toks with
    | "NM" :: _ => parseNm hdr c toks
    | "LV" :: _ => parseLv c toks
    | "EX" :: _ => parseEx hdr c toks
    | "ST" :: _ => parseSt hdr c toks
    | "EQ" :: _ => parseEq hdr c toks
    | "D" :: _ => parseDecl hdr c toks
    | _ => throw s!"unknown record: {line}") init

private def parseArgs : List String → Except String (CIQMode × String)
  | [path] => pure (.standardCiq, path)
  | ["--standard-ciq", path] => pure (.standardCiq, path)
  | [path, "--standard-ciq"] => pure (.standardCiq, path)
  | ["--standard-only", path] => pure (.standardOnly, path)
  | [path, "--standard-only"] => pure (.standardOnly, path)
  | ["--allow-prim", path] => pure (.allowPrim, path)
  | [path, "--allow-prim"] => pure (.allowPrim, path)
  | _ => throw "usage: lamb_cert_check_v2 [--standard-ciq|--standard-only|--allow-prim] <cert.lambcert2>"

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  | .ok (mode, path) =>
    let text ← IO.FS.readFile path
    match parseCertText text with
    | .error e => IO.eprintln s!"REJECT: {e}"; return 1
    | .ok cert =>
      match checkCertCIQStats mode cert with
      | none => IO.eprintln "REJECT: verification failed"; return 1
      | some st =>
        let modeStr := match mode with
          | .standardOnly => "standard-only"
          | .standardCiq => "standard-ciq"
          | .allowPrim => "allow-prim"
        let hasPrim := st.primDecls > 0 || st.primSteps > 0 || st.primEqs > 0 || cert.hasPrimExpr
        let hasCiq := st.ciqDecls > 0 || st.ciqSteps > 0 || st.ciqEqs > 0 || cert.hasProjExpr
        let scope := if hasPrim then "OUTSIDE_CIQ_SOUNDNESS"
          else if hasCiq then "CIC_IND_QUOT_VERIFIED"
          else "PURE_CIC_VERIFIED"
        IO.println s!"OK mode={modeStr} scope={scope} pure_decls={st.pureDecls} ciq_decls={st.ciqDecls} ciq_steps={st.ciqSteps} ciq_eqs={st.ciqEqs} prim_decls={st.primDecls} prim_steps={st.primSteps} prim_eqs={st.primEqs} has_proj_expr={cert.hasProjExpr} has_prim_expr={cert.hasPrimExpr} used_axioms={st.usedAxioms.reverse}"
        return 0
