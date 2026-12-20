import X86Verify.Specs.Zen
import X86Verify.Proofs.Header.Zen.Perform
import X86Verify.Proofs.Header.Zen.Batches

/-! One source and destination at an arbitrary element number. The working registers
do not advance until all the addresses in the batch have been calculated. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User X86.User.WpEnv X86.Insn Machine StringCopy

theorem zen4 : ProfileForCopy (Vendor.amd.profile.seenOn .zen4) := ⟨rfl, rfl, rfl⟩

theorem profile_of_exact {h : UserConfig} (exact : h.cfg.Exact (.measured .zen4)) :
    ProfileForCopy h.cfg.profile := by
  have amd (j) : (h.cfg.cpu j).vendor = .amd := by
    have fit := exact.valid.fits j
    cases vendor : (h.cfg.cpu j).vendor
    · simp [CpuModel.fits, vendor, Vendor.chips] at fit
    · rfl
  have forced (d : Choice) (no : (Vendor.amd.profile.seenOn .zen4) d = .never) :
      h.cfg.profile d = .never := by
    have denied : ¬(h.cfg.profile d).admits true := by
      intro yes
      obtain ⟨j, seen⟩ := exact.least d true yes
      rw [CpuModel.profile, amd j, no] at seen
      contradiction
    have single (p : Policy) (never : ¬p.admits true) : p = .never := by
      cases p <;> first | rfl | contradiction
    exact single _ denied
  exact ⟨forced _ zen4.once, forced _ zen4.probe, forced _ zen4.alias⟩

def offset (gpr : Table Gpr U64) (g : Gpr) (i : Nat) :=
  gpr.get g + Bits.ofNat 64 i

structure Window (space : AddressSpace) (fp : Footprint) (gpr : Table Gpr U64)
    (m : Contents) (d : Row) (n : Nat) : Prop where
  source : ∀ i, i < n → Site space .read (offset gpr .rsi i) (d i).src
  target : ∀ i, i < n → Site space .write (offset gpr .rdi i) (d i).dst
  stable : ∀ i, i < n → fp.stable (d i).src
  writable : ∀ i, i < n → fp.writable (d i).dst
  value : ∀ i, i < n → m.get (d i).src = (d i).val
  apart : ∀ i, i < n → ∀ j, j < n → (d i).src ≠ (d j).dst
  unique : ∀ i, i < n → ∀ j, j < n → i ≠ j → (d i).dst ≠ (d j).dst

structure Access (s : WpEnv) (r : Regs) (x : InstrState) (i : Nat)
    (src dst : PAddr) (v : Byte) : Prop where
  source : Site s.space .read (offset r.gpr .rsi i) src
  target : Site s.space .write (offset r.gpr .rdi i) dst
  stable : s.footprint.stable src
  value : x.mem.get src = v
  forward : r.flags.df = false
  ordinary : Ordinary s.config r
  plain : Plain x.saved.user
  restart : s.Restarts x
  profile : ProfileForCopy s.config.cfg.profile

variable {s : WpEnv} {x y : InstrState} {r : Regs} {src dst : PAddr} {v : Byte}
  {i : Nat}

theorem Access.grow (h : Access s r x i src dst v) (xy : Extends x y) :
    Access s r y i src dst v :=
  ⟨h.source, h.target, h.stable, by rw [xy.memory, h.value], h.forward,
    h.ordinary, by rw [xy.saved]; exact h.plain, restartAfter h.restart xy, h.profile⟩

private theorem locateOne {p : U64} {kind : AccessKind} {a : PAddr} {seg : Seg}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restart : s.Restarts x)
    (flat : Segmentation.longModeBase r seg = 0#64) (site : Site s.space kind p a) :
    Exact s (Sem.locate seg p 1 kind) r x [a] := by
  have span : Span p 1 := ⟨site.low, by decide⟩
  have page : min 1 (pageBytes - p.toNat % pageBytes) = 1 := by unfold pageBytes; omega
  have line : 1 ≤ lineBytes - p.toNat % lineBytes := by unfold lineBytes; omega
  refine .bind (.done (o.linearAligned (.flat flat span) span)) ?_
  refine .bind (.done (o.programAccess _)) ?_
  change Probe s (· = ([a], r)) ((Physical.locate p 1 ⟨kind, .user, .b64⟩).bind
    (fun loc => .ret (loc, r))) x
  rw [Physical.locate, page, if_pos (beq_iff_eq.mpr rfl), Physical.locateLines,
    if_pos (leb_iff.mpr line), Physical.locateInPage]
  change Probe s _ (((Physical.translate p ⟨kind, .user, .b64⟩).bind
    fun pa => .ret (List.range' pa 1)).bind fun loc => .ret (loc, r)) x
  rw [Prog.bind_assoc]
  refine Probe.bind (Probe.translate plain site.low site.found restart) ?_
  rintro _ rfl
  exact rfl

theorem pointer {env : Sem.Env} (dir : r.flags.df = false) (g : Gpr) (k : Nat) :
    byteMove.pointer g k env r = .ret (offset r.gpr g k, r) := by
  change Prog.ret (r.gpr.get g + negateIf r.flags.df (Bits.ofNat 64 (k * 1)), r) = _
  rw [dir, Nat.mul_one]
  rfl

private theorem delayed {la acc cause} (restart : s.Restarts x)
    (mapped : (s.space.lookup acc.kind la.toNat).isSome = true)
    (xy : Extends { x with delayed := true } y) : s.onFault (.pageFault la acc cause) y := by
  have e : y = { x with delayed := true } := by
    calc y = ⟨y.saved, y.mem, y.delayed⟩ := rfl
         _ = { x with delayed := true } := by rw [xy.saved, xy.memory, xy.delayed rfl]
  rw [e]
  exact restart la acc cause mapped

private theorem source {a : PAddr} (o : Ordinary s.config r)
    (plain : Plain x.saved.user) (restart : s.Restarts x)
    (dir : r.flags.df = false) (site : Site s.space .read (offset r.gpr .rsi i) a) :
    Exact s (byteMove.copySource .ds i) r x [a] := by
  refine Exact.attempt (a := [a]) ?_ (.done rfl) ?_
  · intro fault env again
    refine .bind (.done (pointer dir _ i)) ?_
    exact locateOne o plain again rfl site
  · intro la acc cause granted
    exact Exact.raised fun _ xy => delayed restart granted xy

theorem target (h : Access s r x i src dst v) :
    Exact s (byteMove.target .write i) r x [dst] := by
  refine .bind (.done (pointer h.forward _ i)) ?_
  exact locateOne h.ordinary h.plain h.restart rfl h.target

private theorem checkedTarget (h : Access s r x i src dst v) :
    Exact s (byteMove.copyTarget .ds i) r x [dst] := by
  refine Exact.attempt (a := ([dst], r)) ?_ (.done rfl) ?_
  · intro fault env again
    refine .bind (a := [dst]) ?_ (.done rfl)
    refine .bind (.done (pointer h.forward _ i)) ?_
    exact locateOne h.ordinary h.plain again rfl h.target
  · intro la acc cause granted
    have later := h.grow (y := { x with delayed := true }) ⟨rfl, rfl, fun _ => rfl⟩
    have reread := source later.ordinary later.plain later.restart later.forward later.source
    refine .bind (.ignore (.bind reread (.done rfl))) ?_
    exact Exact.raised fun _ xy => delayed h.restart granted xy

private theorem distinct (h : Access s r x i src dst v) :
    Exact s (byteMove.aliased .ds i [src]) r x false := by
  have left : Span (offset r.gpr .rsi i) 1 := ⟨h.source.low, by decide⟩
  have right : Span (offset r.gpr .rdi i) 1 := ⟨h.target.low, by decide⟩
  refine .bind (.done (pointer h.forward _ i)) ?_
  refine .bind (.done (h.ordinary.linear (.flat rfl left) left)) ?_
  refine .bind (.done (pointer h.forward _ i)) ?_
  refine .bind (.done (h.ordinary.linear (.flat rfl right) right)) ?_
  refine .bind (.done (pointer h.forward _ i)) ?_
  refine .bind (.done (pointer h.forward _ i)) ?_
  refine .bind (.done rfl) ?_
  exact .bind (.neverIf _ h.profile.alias) (.done rfl)

theorem direct (h : Access s r x i src dst v) :
    Exact s (byteMove.copy .ds i) r x ⟨.memory [src], [dst]⟩ := by
  have first := source h.ordinary h.plain h.restart h.forward h.source
  refine .bind (first.par (checkedTarget h)) ?_
  exact .bind (distinct h) (.done rfl)

theorem readByte (h : Access s r x i src dst v) {z : InstrState} (xz : Extends x z)
    {seen : Contents} (same : s.footprint.Same z.mem seen) :
    0#8 ||| Bits.zext 8 (seen.read 8 [src]) <<< 0 = v := by
  have correct : seen.get src = v := (same src h.stable).trans (by rw [xz.memory, h.value])
  change 0#8 ||| Bits.zext 8 (Bits.ofBytes 8 [seen.get src]) <<< 0 = v
  have packed : [v] = v.toBytes := by
    change [v] = [Bits.zext 8 (v >>> 0)]
    simp [Bits.zext]
  rw [correct, packed, Machine.fromBytes (by unfold Machine.Scalar; decide)]
  simp [Bits.zext]

theorem loaded (h : Access s r x i src dst v) :
    Exact s (byteMove.loadCopied .ds i) r x ([src], v) := by
  have first := source h.ordinary h.plain h.restart h.forward h.source
  refine .bind first ?_
  refine .bind (.done rfl) ?_
  refine .bind (a := v) ?_ (.done rfl)
  refine .bind (.done rfl) ?_
  change Probe s (· = (v, r)) ((Physical.load s.env.cpu .ordinary 8 [src]).bind
    fun b => .ret (b, r)) x
  rw [Physical.load, Physical.split, show ([src] : Loc).headD 0 = src from rfl,
    show ([src] : Loc).length = 1 from rfl, single]
  refine ⟨trivial, fun z xz => Or.inl ⟨List.forall_mem_singleton.mpr ⟨_, h.source.found⟩,
    fun seen same => ⟨.refl, ?_⟩⟩⟩
  exact Prod.ext (readByte h xz same) rfl

end X86Verify.Header.Zen
