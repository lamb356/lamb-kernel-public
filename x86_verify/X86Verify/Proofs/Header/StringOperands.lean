import X86Verify.Proofs.Header.Exact
import X86Verify.Specs.Header

/-!
Memory operands for one iteration of the final REP MOVSB. Source and destination are
translated by the hardware model, with either operand allowed to fault first. Both
the direct memory-transfer and the load-before-translate forms are covered.
-/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.StringCopy
open X86 X86.User X86.User.WpEnv X86.Insn Machine

def byteMove : StringInstr := ⟨.movs .ds .counted, .b8, .b64⟩

def plan : StringBatch := ⟨0, .inOrder, false⟩

/-- A concrete family of profiles with the specified string choices. All other
choices, including concurrent address translation, are left to the underlying profile. -/
def profile (base : Profile) : Profile
  | .repOutlivesCode | .stringLoadsReorder | .repeatedStores | .repProbesTarget
  | .aliasedCopyUndefined => .never
  | d => base d

theorem profile_valid (base : Profile) : ByteProfile (profile base) := ⟨rfl, rfl, rfl, rfl, rfl⟩

structure Site (space : AddressSpace) (kind : AccessKind) (p : U64) (a : PAddr) : Prop where
  low : p.toNat < 2 ^ 47
  found : space.lookup kind p.toNat = some a

structure Accesses (s : WpEnv) (r : Regs) (x : InstrState) (src dst : PAddr) (v : Byte) : Prop where
  source : Site s.space .read (r.gpr.get .rsi) src
  target : Site s.space .write (r.gpr.get .rdi) dst
  stable : s.footprint.stable src
  writable : s.footprint.writable dst
  value : x.mem.get src = v
  forward : r.flags.df = false
  ordinary : Ordinary s.config r
  plain : Plain x.saved.user
  restart : s.Restarts x
  profile : ByteProfile s.config.cfg.profile

variable {s : WpEnv} {x y : InstrState} {r : Regs} {src dst : PAddr} {v : Byte}

theorem Accesses.grow (h : Accesses s r x src dst v) (xy : Extends x y) :
    Accesses s r y src dst v :=
  ⟨h.source, h.target, h.stable, h.writable, by rw [xy.memory, h.value], h.forward,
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

private theorem pointerZero {env : Sem.Env} (dir : r.flags.df = false) (g : Gpr) :
    byteMove.pointer g 0 env r = .ret (r.gpr.get g, r) := by
  change Prog.ret (r.gpr.get g + negateIf r.flags.df 0#64, r) = _
  rw [dir]
  simp [negateIf]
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
    (dir : r.flags.df = false) (site : Site s.space .read (r.gpr.get .rsi) a) :
    Exact s (byteMove.copySource .ds 0) r x [a] := by
  refine Exact.attempt (a := [a]) ?_ (.done rfl) ?_
  · intro fault env again
    refine .bind (.done (pointerZero dir _)) ?_
    exact locateOne o plain again rfl site
  · intro la acc cause granted
    exact Exact.raised fun _ xy => delayed restart granted xy

private theorem target (h : Accesses s r x src dst v) :
    Exact s (byteMove.target .write 0) r x [dst] := by
  refine .bind (.done (pointerZero h.forward _)) ?_
  exact locateOne h.ordinary h.plain h.restart rfl h.target

private theorem checkedTarget (h : Accesses s r x src dst v) :
    Exact s (byteMove.copyTarget .ds 0) r x [dst] := by
  refine Exact.attempt (a := ([dst], r)) ?_ (.done rfl) ?_
  · intro fault env again
    refine .bind (a := [dst]) ?_ (.done rfl)
    refine .bind (.done (pointerZero h.forward _)) ?_
    exact locateOne h.ordinary h.plain again rfl h.target
  · intro la acc cause granted
    have later := h.grow (y := { x with delayed := true }) ⟨rfl, rfl, fun _ => rfl⟩
    have reread := source later.ordinary later.plain later.restart later.forward later.source
    refine .bind (.ignore (.bind reread (.done rfl))) ?_
    exact Exact.raised fun _ xy => delayed h.restart granted xy

private theorem distinct (h : Accesses s r x src dst v) :
    Exact s (byteMove.aliased .ds 0 [src]) r x false := by
  have left : Span (r.gpr.get .rsi) 1 := ⟨h.source.low, by decide⟩
  have right : Span (r.gpr.get .rdi) 1 := ⟨h.target.low, by decide⟩
  refine .bind (.done (pointerZero h.forward _)) ?_
  refine .bind (.done (h.ordinary.linear (.flat rfl left) left)) ?_
  refine .bind (.done (pointerZero h.forward _)) ?_
  refine .bind (.done (h.ordinary.linear (.flat rfl right) right)) ?_
  refine .bind (.done (pointerZero h.forward _)) ?_
  refine .bind (.done (pointerZero h.forward _)) ?_
  refine .bind (.done rfl) ?_
  exact .bind (.neverIf _ h.profile.alias) (.done rfl)

private theorem direct (h : Accesses s r x src dst v) :
    Exact s (byteMove.copy .ds 0) r x ⟨.memory [src], [dst]⟩ := by
  have first := source h.ordinary h.plain h.restart h.forward h.source
  refine .bind (first.par (checkedTarget h)) ?_
  exact .bind (distinct h) (.done rfl)

private theorem batchOne {α : Type} {element : Nat → Sem α} {a : α}
    (h : Exact s (element 0) r x a) :
    Exact s (StringInstr.batch plan element) r x [a] := by
  let tree := ((element 0 s.env r).bind fun pair => .ret pair.1).bind fun v => .ret (some v)
  have success : Probe s (· = some a) tree x := by
    refine h.detached.bind ?_
    rintro _ rfl
    exact rfl
  have get : Exact s (Sem.lift tree) r x (some a) := by
    refine success.bind ?_
    rintro _ rfl
    exact rfl
  refine .bind (.done rfl) ?_
  refine .bind (.done rfl) ?_
  refine .bind (a := [some a]) ?_ (.done rfl)
  exact .bind get (.done rfl)

theorem directBatch (h : Accesses s r x src dst v) :
    Exact s (StringInstr.batch plan (byteMove.copy .ds)) r x [⟨.memory [src], [dst]⟩] :=
  batchOne (direct h)

theorem single (cpu : CpuModel) (a : PAddr) :
    Physical.tears cpu .ordinary a 1 = .ret false := by
  have whole : Physical.within 8 a 1 = true := leb_iff.mpr (by omega)
  rw [Physical.tears, Physical.tearing, if_pos whole]
  rfl

theorem readByte (h : Accesses s r x src dst v) {z : InstrState} (xz : Extends x z)
    {seen : Contents} (same : s.footprint.Same z.mem seen) :
    0#8 ||| Bits.zext 8 (seen.read 8 [src]) <<< 0 = v := by
  have correct : seen.get src = v := (same src h.stable).trans (by rw [xz.memory, h.value])
  change 0#8 ||| Bits.zext 8 (Bits.ofBytes 8 [seen.get src]) <<< 0 = v
  have packed : [v] = v.toBytes := by
    change [v] = [Bits.zext 8 (v >>> 0)]
    simp [Bits.zext]
  rw [correct, packed, Machine.fromBytes (by unfold Machine.Scalar; decide)]
  simp [Bits.zext]

private theorem loaded (h : Accesses s r x src dst v) :
    Exact s (byteMove.loadCopied .ds 0) r x ([src], v) := by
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

-- Preserve the operand tree as a term when instantiating the generic batch rule.
attribute [local irreducible] StringInstr.loadCopied

theorem loadedBatch (h : Accesses s r x src dst v) :
    Exact s (byteMove.copyLoaded plan .ds) r x [⟨.value v, [dst]⟩] := by
  rw [StringInstr.copyLoaded]
  have first := batchOne (s := s) (r := r) (x := x)
    (element := byteMove.loadCopied .ds) (a := ([src], v)) (loaded h)
  refine Exact.bind (m := StringInstr.batch plan (byteMove.loadCopied .ds)) first ?_
  refine Exact.bind (m := StringInstr.batch plan (byteMove.target .write))
    (batchOne (element := byteMove.target .write) (target h)) ?_
  have simple (b : Bool) : (b && false) = false := Bool.and_false b
  apply Exact.done
  change Prog.ret ([(⟨if overlap [src] [dst] && false then .memory [src] else .value v,
      [dst]⟩ : DataMove 8)], r) = _
  rw [simple]
  rfl

end X86Verify.Header.StringCopy
