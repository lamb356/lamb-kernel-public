import LambKernelV2.CertCIQ2

/-!
# Literal, UTF-8, and `Nat` Op Soundness Proofs (`CertCIQ2LitProofs.lean`)

Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2.CertCIQ2

open LambKernelV2.Cert LambKernelV2.CertCIQ

theorem hexVal_lt_16 {c : Char} {v : Nat} (h : hexVal c = some v) : v < 16 := by
  unfold hexVal at h
  by_cases h1 : '0' ≤ c ∧ c ≤ '9'
  · rw [ite_eq_left h1] at h; cases h
    have : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat := h1
    change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at this
    change c.toNat - 48 < 16; omega
  · rw [ite_eq_right h1] at h
    by_cases h2 : 'a' ≤ c ∧ c ≤ 'f'
    · rw [ite_eq_left h2] at h; cases h
      have : 'a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'f'.toNat := h2
      change 97 ≤ c.toNat ∧ c.toNat ≤ 102 at this
      change c.toNat - 97 + 10 < 16; omega
    · rw [ite_eq_right h2] at h
      by_cases h3 : 'A' ≤ c ∧ c ≤ 'F'
      · rw [ite_eq_left h3] at h; cases h
        have : 'A'.toNat ≤ c.toNat ∧ c.toNat ≤ 'F'.toNat := h3
        change 65 ≤ c.toNat ∧ c.toNat ≤ 70 at this
        change c.toNat - 65 + 10 < 16; omega
      · rw [ite_eq_right h3] at h; cases h

theorem hexCharsToBytes_lt_256 :
    ∀ cs bs, hexCharsToBytes cs = some bs → ∀ b ∈ bs, b < 256
  | [], bs, h => by simp [hexCharsToBytes] at h; subst h; intro _ hm; nomatch hm
  | [_], _, h => by simp [hexCharsToBytes] at h
  | c1 :: c2 :: rest, bs, h => by
    simp only [hexCharsToBytes] at h
    cases h1 : hexVal c1 <;> simp [h1] at h
    cases h2 : hexVal c2 <;> simp [h2] at h
    cases hr : hexCharsToBytes rest <;> simp [hr] at h
    subst h
    have hv1 := hexVal_lt_16 h1
    have hv2 := hexVal_lt_16 h2
    intro b hb
    rcases List.mem_cons.mp hb with rfl | htl
    · omega
    · exact hexCharsToBytes_lt_256 rest _ hr b htl

theorem isValidUnicodeScalar_iff (cp : Nat) :
    isValidUnicodeScalar cp = true ↔ cp ≤ 0x10FFFF ∧ ¬(0xD800 ≤ cp ∧ cp ≤ 0xDFFF) := by
  unfold isValidUnicodeScalar
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem isContByte_iff (b : Nat) :
    isContByte b = true ↔ 0x80 ≤ b ∧ b ≤ 0xBF := by
  unfold isContByte
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem encodeUtf8_cons_eq (cp : Nat) (bs tail r : List Nat)
    (h1 : encodeUtf8Cp cp = bs) (h2 : encodeUtf8 tail = r) :
    encodeUtf8 (cp :: tail) = bs ++ r := by
  unfold encodeUtf8; rw [h1, h2]

private theorem validUtf8_1 (b0 : Nat) (h0 : b0 ≤ 0x7F) :
    isValidUnicodeScalar b0 = true ∧ encodeUtf8Cp b0 = [b0] :=
  ⟨(isValidUnicodeScalar_iff b0).mpr (by omega), by unfold encodeUtf8Cp; rw [ite_eq_left h0]⟩

private theorem validUtf8_2 (b0 b1 : Nat) (h0 : 0xC2 ≤ b0 ∧ b0 ≤ 0xDF) (h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF)
    (hmin : 0x80 ≤ (b0 - 0xC0) * 64 + (b1 - 0x80)) :
    isValidUnicodeScalar ((b0 - 0xC0) * 64 + (b1 - 0x80)) = true ∧
    encodeUtf8Cp ((b0 - 0xC0) * 64 + (b1 - 0x80)) = [b0, b1] := by
  refine ⟨(isValidUnicodeScalar_iff _).mpr (by omega), ?_⟩
  unfold encodeUtf8Cp
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have e1 : 0xC0 + ((b0 - 0xC0) * 64 + (b1 - 0x80)) / 64 = b0 := by omega
  have e2 : 0x80 + ((b0 - 0xC0) * 64 + (b1 - 0x80)) % 64 = b1 := by omega
  rw [e1, e2]

private theorem validUtf8_3 (b0 b1 b2 : Nat) (h0 : 0xE0 ≤ b0 ∧ b0 ≤ 0xEF)
    (h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF) (h2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF)
    (hmin : 0x800 ≤ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) :
    encodeUtf8Cp ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) = [b0, b1, b2] := by
  unfold encodeUtf8Cp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have e1 : 0xE0 + ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) / 4096 = b0 := by omega
  have e2 : 0x80 + (((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) / 64) % 64 = b1 := by omega
  have e3 : 0x80 + ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) % 64 = b2 := by omega
  rw [e1, e2, e3]

private theorem validUtf8_4 (b0 b1 b2 b3 : Nat) (h0 : 0xF0 ≤ b0 ∧ b0 ≤ 0xF4)
    (h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF) (h2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF) (h3 : 0x80 ≤ b3 ∧ b3 ≤ 0xBF)
    (hmin : 0x10000 ≤ (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80))
    (hmax : (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) ≤ 0x10FFFF) :
    isValidUnicodeScalar ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) = true ∧
    encodeUtf8Cp ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) = [b0, b1, b2, b3] := by
  refine ⟨(isValidUnicodeScalar_iff _).mpr (by omega), ?_⟩
  unfold encodeUtf8Cp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have e1 : 0xF0 + ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 262144 = b0 := by omega
  have e2 : 0x80 + (((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 4096) % 64 = b1 := by omega
  have e3 : 0x80 + (((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 64) % 64 = b2 := by omega
  have e4 : 0x80 + ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) % 64 = b3 := by omega
  rw [e1, e2, e3, e4]

theorem decodeUtf8BytesAux_sound :
    ∀ fuel bs cps,
      decodeUtf8BytesAux fuel bs = some cps →
      (∀ cp ∈ cps, isValidUnicodeScalar cp = true) ∧ encodeUtf8 cps = bs
  | _, [], cps, h => by
    unfold decodeUtf8BytesAux at h
    cases h
    exact And.intro (fun _ hm => nomatch hm) rfl
  | 0, _ :: _, _, h => by cases h
  | fuel + 1, b0 :: rest, cps, h => by
    unfold decodeUtf8BytesAux at h
    by_cases h1 : b0 ≤ 0x7F
    · rw [ite_eq_left h1] at h
      rcases Option.map_eq_some_iff.mp h with ⟨tail, ht, rfl⟩
      have ⟨hvt, het⟩ := decodeUtf8BytesAux_sound fuel rest tail ht
      have ⟨hv0, he0⟩ := validUtf8_1 b0 h1
      exact ⟨fun cp hcp => (List.mem_cons.mp hcp).elim (· ▸ hv0) (hvt cp),
        encodeUtf8_cons_eq b0 [b0] tail rest he0 het⟩
    · rw [ite_eq_right h1] at h
      by_cases h2 : (0xC2 ≤ b0 && b0 ≤ 0xDF) = true
      · rw [ite_eq_left h2] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        cases rest with
        | nil => cases h
        | cons b1 r1 =>
          dsimp only at h
          by_cases hc1 : isContByte b1 = true
          · rw [ite_eq_left hc1] at h
            rw [isContByte_iff] at hc1
            by_cases hmin : 0x80 ≤ (b0 - 0xC0) * 64 + (b1 - 0x80)
            · rw [ite_eq_left hmin] at h
              rcases Option.map_eq_some_iff.mp h with ⟨tail, ht, rfl⟩
              have ⟨hvt, het⟩ := decodeUtf8BytesAux_sound fuel r1 tail ht
              have ⟨hv0, he0⟩ := validUtf8_2 b0 b1 h2 hc1 hmin
              exact ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ hv0) (hvt x),
                encodeUtf8_cons_eq _ [b0, b1] tail r1 he0 het⟩
            · rw [ite_eq_right hmin] at h; cases h
          · rw [ite_eq_right hc1] at h; cases h
      · rw [ite_eq_right h2] at h
        by_cases h3 : (0xE0 ≤ b0 && b0 ≤ 0xEF) = true
        · rw [ite_eq_left h3] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
          cases rest with
          | nil => cases h
          | cons b1 rest1 => cases rest1 with
            | nil => cases h
            | cons b2 r2 =>
              dsimp only at h
              by_cases hc : (isContByte b1 && isContByte b2) = true
              · rw [ite_eq_left hc] at h
                simp only [Bool.and_eq_true, isContByte_iff] at hc
                by_cases hok : (0x800 ≤ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) &&
                    isValidUnicodeScalar ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80))) = true
                · rw [ite_eq_left hok] at h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                  rcases Option.map_eq_some_iff.mp h with ⟨tail, ht, rfl⟩
                  have ⟨hvt, het⟩ := decodeUtf8BytesAux_sound fuel r2 tail ht
                  have he0 := validUtf8_3 b0 b1 b2 h3 hc.1 hc.2 hok.1
                  exact ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ hok.2) (hvt x),
                    encodeUtf8_cons_eq _ [b0, b1, b2] tail r2 he0 het⟩
                · rw [ite_eq_right hok] at h; cases h
              · rw [ite_eq_right hc] at h; cases h
        · rw [ite_eq_right h3] at h
          by_cases h4 : (0xF0 ≤ b0 && b0 ≤ 0xF4) = true
          · rw [ite_eq_left h4] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
            cases rest with
            | nil => cases h
            | cons b1 rest1 => cases rest1 with
              | nil => cases h
              | cons b2 rest2 => cases rest2 with
                | nil => cases h
                | cons b3 r3 =>
                  dsimp only at h
                  by_cases hc : (isContByte b1 && isContByte b2 && isContByte b3) = true
                  · rw [ite_eq_left hc] at h
                    simp only [Bool.and_eq_true, isContByte_iff] at hc
                    by_cases hok : (0x10000 ≤ (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) &&
                        (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) ≤ 0x10FFFF) = true
                    · rw [ite_eq_left hok] at h
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                      rcases Option.map_eq_some_iff.mp h with ⟨tail, ht, rfl⟩
                      have ⟨hvt, het⟩ := decodeUtf8BytesAux_sound fuel r3 tail ht
                      have ⟨hv0, he0⟩ := validUtf8_4 b0 b1 b2 b3 h4 hc.1.1 hc.1.2 hc.2 hok.1 hok.2
                      exact ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ hv0) (hvt x),
                        encodeUtf8_cons_eq _ [b0, b1, b2, b3] tail r3 he0 het⟩
                    · rw [ite_eq_right hok] at h; cases h
                  · rw [ite_eq_right hc] at h; cases h
          · rw [ite_eq_right h4] at h; cases h

theorem decodeUtf8Hex_sound {hex : String} {cps : List Nat}
    (h : decodeUtf8Hex hex = some cps) :
    ∃ bs, hexCharsToBytes hex.toList = some bs ∧
      (∀ cp ∈ cps, isValidUnicodeScalar cp = true) ∧
      (∀ cp ∈ cps, cp ≤ 0x10FFFF ∧ ¬(0xD800 ≤ cp ∧ cp ≤ 0xDFFF)) ∧
      encodeUtf8 cps = bs := by
  unfold decodeUtf8Hex at h
  cases hb : hexCharsToBytes hex.toList with
  | none => rw [hb] at h; cases h
  | some bs =>
    rw [hb] at h; dsimp only [Option.bind] at h
    have ⟨hv, he⟩ := decodeUtf8BytesAux_sound bs.length bs cps h
    exact ⟨bs, rfl, hv, fun cp hcp => (isValidUnicodeScalar_iff cp).mp (hv cp hcp), he⟩

-- `Nat` binary arithmetic soundness

theorem natPowGuarded_sound {a b r : Nat} (h : natPowGuarded a b = some r) :
    r = Nat.pow a b := by
  unfold natPowGuarded at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

theorem natPowGuarded_zero (a : Nat) : natPowGuarded a 0 = some 1 := by
  simp [natPowGuarded]

theorem evalNatOp_sound {op : NatLitOp} {a b : Nat} {res : Sum Nat Bool}
    (h : evalNatOp op a b = some res) :
    match op, res with
    | .add, .inl r => r = Nat.add a b
    | .sub, .inl r => r = Nat.sub a b ∧ (a ≤ b → r = 0)
    | .mul, .inl r => r = Nat.mul a b
    | .div, .inl r => r = Nat.div a b ∧ (b = 0 → r = 0)
    | .mod, .inl r => r = Nat.mod a b ∧ (b = 0 → r = a)
    | .pow, .inl r => r = Nat.pow a b ∧ (b = 0 → r = 1)
    | .beq, .inr r => r = Nat.beq a b ∧ (r = true ↔ a = b)
    | .ble, .inr r => r = Nat.ble a b ∧ (r = true ↔ a ≤ b)
    | _, _ => False := by
  cases op with
  | add => simp [evalNatOp] at h; subst h; rfl
  | sub =>
    simp [evalNatOp] at h; subst h
    exact ⟨rfl, fun hle => Nat.sub_eq_zero_of_le hle⟩
  | mul => simp [evalNatOp] at h; subst h; rfl
  | div =>
    simp [evalNatOp] at h; subst h
    exact ⟨rfl, fun hb => by subst hb; exact Nat.div_zero a⟩
  | mod =>
    simp [evalNatOp] at h; subst h
    exact ⟨rfl, fun hb => by subst hb; exact Nat.mod_zero a⟩
  | pow =>
    simp only [evalNatOp, Option.map_eq_some_iff] at h
    rcases h with ⟨r, hr, rfl⟩
    have hp := natPowGuarded_sound hr
    exact ⟨hp, fun hb => by subst hb; simpa using hp⟩
  | beq =>
    simp [evalNatOp] at h; subst h
    exact ⟨rfl, ⟨Nat.eq_of_beq_eq_true, fun heq => by subst heq; exact Nat.beq_refl a⟩⟩
  | ble =>
    simp [evalNatOp] at h; subst h
    exact ⟨rfl, ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩⟩

theorem evalNatExpr_desugar (zeroNm succNm : Nat) (hneq : zeroNm ≠ succNm) :
    ∀ n, evalNatExpr zeroNm succNm (natDesugar zeroNm succNm n) = some n
  | 0 => by simp [natDesugar, evalNatExpr]
  | n + 1 => by
    simp [natDesugar, evalNatExpr, evalNatExpr_desugar zeroNm succNm hneq n]

theorem evalNatExpr_desugarStep (zeroNm succNm : Nat) :
    ∀ n, evalNatExpr zeroNm succNm (natDesugarStep zeroNm succNm n) = some n
  | 0 => by simp [natDesugarStep, evalNatExpr]
  | n + 1 => by simp [natDesugarStep, evalNatExpr]

theorem evalBoolExpr_sound {falseNm trueNm : Nat} (hneq : falseNm ≠ trueNm) (b : Bool) :
    evalBoolExpr falseNm trueNm (boolExpr falseNm trueNm b) = some b := by
  cases b <;> simp [boolExpr, evalBoolExpr, hneq.symm]

-- `Nat` inductive semantics proofs for `add`, `sub`, `mul`, `pow`, `beq`, `ble`

theorem natAddRec_sound (a : Nat) :
    ∀ b, Nat.rec (motive := fun _ => Nat) a (fun _ ih => Nat.succ ih) b = Nat.add a b
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (natAddRec_sound a k)

theorem natSubRec_sound (a : Nat) :
    ∀ b, Nat.rec (motive := fun _ => Nat) a (fun _ ih => Nat.pred ih) b = Nat.sub a b
  | 0 => rfl
  | k + 1 => congrArg Nat.pred (natSubRec_sound a k)

theorem natMulRec_sound (a : Nat) :
    ∀ b, Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => Nat.add ih a) b = Nat.mul a b
  | 0 => rfl
  | k + 1 => congrArg (fun x => Nat.add x a) (natMulRec_sound a k)

theorem natPowRec_sound (a : Nat) :
    ∀ b, Nat.rec (motive := fun _ => Nat) 1 (fun _ ih => Nat.mul ih a) b = Nat.pow a b
  | 0 => rfl
  | k + 1 => congrArg (fun x => Nat.mul x a) (natPowRec_sound a k)

theorem natBeqRec_sound :
    ∀ a b,
      Nat.rec (motive := fun _ => Nat → Bool)
        (fun m => Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) m)
        (fun _ ih m => Nat.rec (motive := fun _ => Bool) false (fun k _ => ih k) m)
        a b = Nat.beq a b
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => natBeqRec_sound a b

theorem natBleRec_sound :
    ∀ a b,
      Nat.rec (motive := fun _ => Nat → Bool)
        (fun _ => true)
        (fun _ ih m => Nat.rec (motive := fun _ => Bool) false (fun k _ => ih k) m)
        a b = Nat.ble a b
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => natBleRec_sound a b

theorem isValidNatInd_sound {env : CIQEnv} {natNm : Nat} (h : isValidNatInd env natNm = true) :
    ∃ im zC sC,
      env.decls natNm = some (.ind im) ∧ im.lps = [] ∧ im.numParams = 0 ∧ im.numIndices = 0 ∧
      im.ty = .sort (.succ .zero) ∧ im.ctors = [zC, sC] ∧
      zC.numFields = 0 ∧ zC.ty = .const natNm [] ∧
      sC.numFields = 1 ∧ sC.ty = .pi (.const natNm []) (.const natNm []) := by
  unfold isValidNatInd getNatInd at h
  cases hd : env.decls natNm with
  | none => rw [hd] at h; cases h
  | some de => cases de with
    | ind im =>
      rw [hd] at h; dsimp only at h
      cases hl : im.lps with
      | cons _ _ => rw [hl] at h; cases h
      | nil =>
        cases hc : im.ctors with
        | nil => rw [hl, hc] at h; cases h
        | cons zC rest => cases rest with
          | nil => rw [hl, hc] at h; cases h
          | cons sC rest2 => cases rest2 with
            | cons _ _ => rw [hl, hc] at h; cases h
            | nil =>
              rw [hl, hc] at h; dsimp only at h
              split at h
              · rename_i ok
                simp only [Bool.and_eq_true, beq_iff_eq] at ok
                rcases ok with ⟨⟨⟨⟨⟨⟨hnp, hni⟩, hty⟩, hznf⟩, hzty⟩, hsnf⟩, hsty⟩
                exact ⟨im, zC, sC, rfl, hl, hnp, hni, hty, hc, hznf, hzty, hsnf, hsty⟩
              · cases h
    | _ => rw [hd] at h; cases h

theorem isValidBoolInd_sound {env : CIQEnv} {boolNm : Nat} (h : isValidBoolInd env boolNm = true) :
    ∃ im fC tC,
      env.decls boolNm = some (.ind im) ∧ im.lps = [] ∧ im.numParams = 0 ∧ im.numIndices = 0 ∧
      im.ty = .sort (.succ .zero) ∧ im.ctors = [fC, tC] ∧
      fC.numFields = 0 ∧ fC.ty = .const boolNm [] ∧
      tC.numFields = 0 ∧ tC.ty = .const boolNm [] := by
  unfold isValidBoolInd getBoolInd at h
  cases hd : env.decls boolNm with
  | none => rw [hd] at h; cases h
  | some de => cases de with
    | ind im =>
      rw [hd] at h; dsimp only at h
      cases hl : im.lps with
      | cons _ _ => rw [hl] at h; cases h
      | nil =>
        cases hc : im.ctors with
        | nil => rw [hl, hc] at h; cases h
        | cons fC rest => cases rest with
          | nil => rw [hl, hc] at h; cases h
          | cons tC rest2 => cases rest2 with
            | cons _ _ => rw [hl, hc] at h; cases h
            | nil =>
              rw [hl, hc] at h; dsimp only at h
              split at h
              · rename_i ok
                simp only [Bool.and_eq_true, beq_iff_eq] at ok
                rcases ok with ⟨⟨⟨⟨⟨⟨hnp, hni⟩, hty⟩, hfnf⟩, hfty⟩, htnf⟩, htty⟩
                exact ⟨im, fC, tC, rfl, hl, hnp, hni, hty, hc, hfnf, hfty, htnf, htty⟩
              · cases h
    | _ => rw [hd] at h; cases h

theorem normLev3_eval : ∀ (l : CLevel) (ρ : Nat → Nat), (normLev3 l).eval ρ = l.eval ρ
  | .zero, _ => rfl
  | .param _, _ => rfl
  | .succ l, ρ => by simp only [normLev3, CLevel.eval, normLev3_eval l ρ]
  | .max a b, ρ => by
    simp only [normLev3]
    have ha := normLev3_eval a ρ
    have hb := normLev3_eval b ρ
    by_cases h1 : (normLev3 a == CLevel.zero) = true
    · simp only [h1, ↓reduceIte]; have h1' : normLev3 a = CLevel.zero := beq_iff_eq.mp h1
      rw [h1'] at ha; simp only [CLevel.eval] at ha ⊢; rw [hb, ← ha]; simp
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (normLev3 b == CLevel.zero) = true
      · simp only [h2, ↓reduceIte]; have h2' : normLev3 b = CLevel.zero := beq_iff_eq.mp h2
        rw [h2'] at hb; simp only [CLevel.eval] at hb ⊢; rw [ha, ← hb]; simp
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (normLev3 a == normLev3 b) = true
        · simp only [h3, ↓reduceIte]; have h3' : normLev3 a = normLev3 b := beq_iff_eq.mp h3
          rw [h3'] at ha ⊢; simp only [CLevel.eval]; rw [← ha, ← hb]; simp
        · simp only [h3, Bool.false_eq_true, ↓reduceIte, CLevel.eval, ha, hb]
  | .imax a b, ρ => by
    simp only [normLev3]
    have ha := normLev3_eval a ρ
    have hb := normLev3_eval b ρ
    have h01 : ∀ (x y : CLevel),
        (if (x == CLevel.zero || x == CLevel.succ CLevel.zero) = true then y
          else if (x == y) = true then x else CLevel.imax x y).eval ρ = (CLevel.imax x y).eval ρ := by
      intro x y
      by_cases hc : (x == CLevel.zero || x == CLevel.succ CLevel.zero) = true
      · rw [ite_eq_left hc]; simp only [Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with rfl | rfl <;> (simp only [CLevel.eval]; by_cases hy : y.eval ρ = 0 <;> simp only [hy, ↓reduceIte, Nat.max_def] <;> split <;> omega)
      · rw [ite_eq_right hc]
        by_cases hxy : (x == y) = true
        · rw [ite_eq_left hxy, beq_iff_eq.mp hxy]; simp only [CLevel.eval]
          by_cases hy : y.eval ρ = 0 <;> simp only [hy, ↓reduceIte, Nat.max_def] <;> split <;> omega
        · rw [ite_eq_right hxy]
    have hs : ∀ (x b' : CLevel),
        (if (x == CLevel.zero || x == CLevel.succ CLevel.zero) = true then CLevel.succ b'
          else if (x == CLevel.succ b') = true then x else CLevel.max x (CLevel.succ b')).eval ρ =
        (CLevel.imax x (CLevel.succ b')).eval ρ := by
      intro x b'
      by_cases hc : (x == CLevel.zero || x == CLevel.succ CLevel.zero) = true
      · rw [ite_eq_left hc]; simp only [Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with rfl | rfl <;> (simp only [CLevel.eval, Nat.add_eq_zero_iff, Nat.max_def]; repeat (first | split | omega))
      · rw [ite_eq_right hc]
        by_cases hxy : (x == CLevel.succ b') = true
        · rw [ite_eq_left hxy, beq_iff_eq.mp hxy]; simp only [CLevel.eval, Nat.add_eq_zero_iff, Nat.max_def]; repeat (first | split | omega)
        · rw [ite_eq_right hxy]; simp only [CLevel.eval, Nat.add_eq_zero_iff, Nat.max_def]; repeat (first | split | omega)
    have hgoal : CLevel.eval ρ (CLevel.imax (normLev3 a) (normLev3 b)) = CLevel.eval ρ (CLevel.imax a b) := by
      simp only [CLevel.eval, ha, hb]
    rw [← hgoal]
    cases normLev3 b with
    | zero => simp [CLevel.eval]
    | succ b' => exact hs _ b'
    | param p => exact h01 _ (.param p)
    | max x y => exact h01 _ (.max x y)
    | imax x y => exact h01 _ (.imax x y)

theorem isValidNatCasesOn_sound {env : CIQEnv} {natNm : Nat} {natIm : IndMeta} {cNm : Nat}
    (h : isValidNatCasesOn env natNm natIm cNm = true) :
    ∃ d u body, env.envDecl cNm = some d ∧ d.safe = true ∧ d.isPrim = false ∧
      d.lps = [u] ∧ d.val = some body := by
  unfold isValidNatCasesOn at h
  cases hd : env.envDecl cNm with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h; dsimp only at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hsafe, hprim⟩, hrest⟩
    cases hl : d.lps with
    | nil => rw [hl] at hrest; cases hrest
    | cons u rest => cases rest with
      | cons _ _ => rw [hl] at hrest; cases hrest
      | nil =>
        cases hv : d.val with
        | none => rw [hl, hv] at hrest; cases hrest
        | some v => exact ⟨d, u, v, rfl, hsafe, hprim, hl, hv⟩

theorem isValidNatBrecOnDef_sound {env : CIQEnv} {brecNm : Nat}
    (h : isValidNatBrecOnDef env brecNm = true) :
    ∃ d u body, env.envDecl brecNm = some d ∧ d.safe = true ∧ d.isPrim = false ∧
      d.lps = [u] ∧ d.val = some body := by
  unfold isValidNatBrecOnDef at h
  cases hd : env.envDecl brecNm with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h; dsimp only at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hsafe, hprim⟩, hrest⟩
    cases hl : d.lps with
    | nil => rw [hl] at hrest; cases hrest
    | cons u rest => cases rest with
      | cons _ _ => rw [hl] at hrest; cases hrest
      | nil =>
        cases hv : d.val with
        | none => rw [hl, hv] at hrest; cases hrest
        | some v => exact ⟨d, u, v, rfl, hsafe, hprim, hl, hv⟩

theorem isValidNatOp_sound {env : CIQEnv} {hints : NameHints} {op : NatLitOp} {opNm : Nat}
    (h : isValidNatOp env hints op opNm = true) :
    hints.natOpNm op = some opNm ∧
    ∃ natNm natIm zC sC d v,
      hints.natNm = some natNm ∧
      getNatInd env natNm = some (natIm, zC, sC) ∧
      env.envDecl opNm = some d ∧ d.lps = [] ∧ d.safe = true ∧ d.isPrim = false ∧
      d.val = some v := by
  unfold isValidNatOp at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hnm, hrest⟩
  cases hnat : hints.natNm with
  | none => rw [hnat] at hrest; cases hrest
  | some natNm =>
    rw [hnat] at hrest; dsimp only at hrest
    cases hni : getNatInd env natNm with
    | none => rw [hni] at hrest; cases hrest
    | some nt =>
      rcases nt with ⟨natIm, zC, sC⟩
      cases hd : env.envDecl opNm with
      | none => rw [hni, hd] at hrest; cases hrest
      | some d =>
        rw [hni, hd] at hrest; dsimp only at hrest
        simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hrest
        rcases hrest with ⟨⟨⟨hlps, hsafe⟩, hprim⟩, hbody⟩
        cases hv : d.val with
        | none => rw [hv] at hbody; cases hbody
        | some v => exact ⟨hnm, natNm, natIm, zC, sC, d, v, rfl, hni, rfl, hlps, hsafe, hprim, hv⟩

theorem isValidStrEqEnv_sound {env : CIQEnv} {hints : NameHints} {ofListNm strNm nilNm consNm charNm charOfNatNm : Nat}
    (h : isValidStrEqEnv env hints ofListNm = some (strNm, nilNm, consNm, charNm, charOfNatNm)) :
    hints.strOfListNm = some ofListNm ∧
    hints.strNm = some strNm ∧
    hints.charNm = some charNm ∧
    hints.charOfNatNm = some charOfNatNm ∧
    isValidStringInd env strNm = true ∧
    isValidCharInd env charNm = true ∧
    (∃ natNm, hints.natNm = some natNm ∧ isValidNatInd env natNm = true ∧
      isValidCharOfNat env charOfNatNm charNm natNm = true) ∧
    (∃ listNm, hints.listNm = some listNm ∧ isValidStringOfList env ofListNm strNm listNm charNm = true ∧
      ∃ im nilC consC, getListInd env listNm = some (im, nilC, consC) ∧
        nilC.nm = nilNm ∧ consC.nm = consNm) := by
  unfold isValidStrEqEnv at h
  cases hs : hints.strNm <;> simp [hs] at h
  cases hl : hints.listNm <;> simp [hl] at h
  cases hc : hints.charNm <;> simp [hc] at h
  cases hco : hints.charOfNatNm <;> simp [hco] at h
  cases hn : hints.natNm <;> simp [hn] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hof, hnatV⟩, hstrV⟩, hcharV⟩, hcoV⟩, hslV⟩, htail⟩
  cases hgl : getListInd env _ with
  | none => rw [hgl] at htail; cases htail
  | some p =>
    rcases p with ⟨im, nilC, consC⟩
    rw [hgl] at htail; dsimp only at htail; cases htail
    exact ⟨hof, rfl, rfl, rfl, hstrV, hcharV,
      ⟨_, rfl, hnatV, hcoV⟩, ⟨_, rfl, hslV, im, nilC, consC, hgl, rfl, rfl⟩⟩

end LambKernelV2.CertCIQ2
