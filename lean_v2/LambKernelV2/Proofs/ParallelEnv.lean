import LambKernelV2.Specs.Spec
import LambKernelV2.Specs.Guarantee

/-!
# Proofs 3: Parallel `SharedEnv` & Cross-File Batch Dedup Soundness
-/

namespace LambKernelV2.Proofs

open LambKernelV2.Specs

/-- Checking an independent stratum against immutable `pref` implies exact serial
    checking `serialCheck chk pref stratum = true`, regardless of worker order. -/
theorem parallel_stratum_implies_serial (chk : CheckFn) (pref stratum : List DeclItem)
    (hframe : ∀ d ∈ stratum, ∀ p_ext, prefixClosed pref.length d → chk (pref ++ p_ext) d = chk pref d)
    (hclosed : ∀ d ∈ stratum, prefixClosed pref.length d)
    (hpar : parallelStratumOk chk pref stratum) :
    serialCheck chk pref stratum = true := by
  have go : ∀ (acc rest : List DeclItem),
      (∀ d ∈ rest, d ∈ stratum) →
      (∀ d ∈ rest, prefixClosed pref.length d) →
      (∀ d ∈ rest, chk (pref ++ acc) d = chk pref d) →
      (∀ d ∈ rest, chk pref d = true) →
      serialCheck chk (pref ++ acc) rest = true := by
    intro acc rest
    induction rest generalizing acc with
    | nil => intros; rfl
    | cons d ds ih =>
      intro hmem hcl hfr hp
      unfold serialCheck
      have hd_ok : chk (pref ++ acc) d = true := by
        rw [hfr d (List.mem_cons_self ..), hp d (List.mem_cons_self ..)]
      have hrest_ok : serialCheck chk ((pref ++ acc) ++ [d]) ds = true := by
        rw [List.append_assoc]
        apply ih (acc ++ [d])
        · intro x hx; exact hmem x (List.mem_cons_of_mem d hx)
        · intro x hx; exact hcl x (List.mem_cons_of_mem d hx)
        · intro x hx
          exact hframe x (hmem x (List.mem_cons_of_mem d hx)) (acc ++ [d]) (hcl x (List.mem_cons_of_mem d hx))
        · intro x hx; exact hp x (List.mem_cons_of_mem d hx)
      rw [hd_ok, hrest_ok]; rfl
  have h0 := go [] stratum (fun _ h => h) hclosed
    (fun d hd => hframe d hd [] (hclosed d hd)) hpar
  simpa using h0

/-- Exact `CanonCert` structural equality safely transfers verification,
    independent of declaration names. -/
theorem dedup_transfer_sound (d1 d2 : DeclItem) (c1 c2 : CanonCert)
    (verify : CanonCert → Bool) (_hname : d1.name = d2.name)
    (helig : dedupEligible c1 c2) (hok : verify c1 = true) :
    verify c2 = true := by
  rw [← helig.1]
  exact hok

/-- Same-name declarations with different content keys are never eligible for dedup. -/
theorem dedup_content_distinct (c1 c2 : CanonCert) (h : c1.contentKey ≠ c2.contentKey) :
    ¬ dedupEligible c1 c2 := by
  intro ⟨heq, _⟩
  exact h (congrArg CanonCert.contentKey heq)

/-- Declarations under different `compat_lean4` modes are never eligible for dedup. -/
theorem dedup_compat_distinct (c1 c2 : CanonCert) (h : c1.compatLean4 ≠ c2.compatLean4) :
    ¬ dedupEligible c1 c2 := by
  intro ⟨heq, _⟩
  exact h (congrArg CanonCert.compatLean4 heq)

/-- Declarations under different implicit-builtin contexts are never eligible for dedup. -/
theorem dedup_builtins_distinct (c1 c2 : CanonCert) (h : c1.builtinsKey ≠ c2.builtinsKey) :
    ¬ dedupEligible c1 c2 := by
  intro ⟨heq, _⟩
  exact h (congrArg CanonCert.builtinsKey heq)

theorem proved_parallel_and_dedup : ParallelAndDedupSpec :=
  ⟨parallel_stratum_implies_serial, dedup_transfer_sound,
   dedup_content_distinct, dedup_compat_distinct, dedup_builtins_distinct⟩

end LambKernelV2.Proofs
