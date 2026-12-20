import X86.Proofs.Bytes

/-!
A single processor can run with empty buffers and no prefetched copies at
every request boundary. Propagate a newly buffered store or fence immediately.
This realizes the contents used by the instruction WP in Rattle's memory LTS.
-/
namespace X86Verify.Machine.ExecutionPath
open X86

def Drains (p : Profile) (after : Memory Nat) (n : Contents) : Prop :=
  after = .initial n ∨ after.Internal p (.processor 0) (.initial n)

def Served (p : Profile) (m : Contents) (event : MemEvent) (n : Contents) : Prop :=
  ∃ after, Memory.Serve p (.initial m) (.processor 0) event after ∧ Drains p after n

variable (p : Profile) (m : Contents)

private theorem propagate (e : BufferEntry) :
    Drains p ((Memory.initial m).enqueue (.processor 0) e) (m.write e.bytes) := by
  let u : Memory Nat := (Memory.initial m).enqueue (.processor 0) e
  have held : u.buffer.get (.processor 0) = [] ++ e :: [] := by
    simp [u, Memory.enqueue, Memory.setBuffer, Memory.initial, Table.get_set_self]
  have step := Memory.Internal.propagate (p := p) (m := u) (i := .processor 0) [] e [] held rfl
  have empty : (Table.const ([] : List BufferEntry)).set (Agent.processor 0 : Agent Nat) [] =
      Table.const [] := Table.set_get ..
  right
  simpa only [u, Memory.enqueue, Memory.setBuffer, Memory.land, Memory.overwrite,
    Memory.initial, Agent.isProcessor, if_true, List.nil_append, Table.set_set, empty] using step

private theorem view :
    (Memory.initial (π := Nat) m).view (.processor 0) = m :=
  Memory.seenBy_drained (m := .initial m) rfl

theorem serveFetch (loc : Loc) : Served p m (.fetch loc (some (loc.map m.get))) m := by
  have fetch := Memory.Serve.fetch (π := Nat) (p := p) (m := .initial m) (i := .processor 0) loc
  rw [Memory.fetched_fresh (fun _ _ => rfl), view] at fetch
  exact ⟨_, fetch, .inl (Memory.setPrefetched_self (.initial m) (.processor 0))⟩

theorem serveLoad (loc : Loc) :
    Served p m (.load (loc.place (m.read (8 * loc.length) loc))) m := by
  refine ⟨_, .load _ ?_ ?_, .inl rfl⟩
  · simp [Memory.canLoad, Memory.fenced, Memory.pending, Memory.initial, forwardsWhole]
  · rw [view]
    exact (Contents.holds_place rfl).2 rfl

theorem serveStore (kind : StoreKind) (bytes : Bytes) :
    Served p m (.store kind bytes) (m.write bytes) := by
  refine ⟨_, .store kind bytes, ?_⟩
  rw [show ((Memory.initial (π := Nat) m).enqueue (.processor 0) (.write kind bytes)).noteWrites
      (.processor 0) kind bytes.loc = _ from Memory.setPrefetched_self _ _]
  exact propagate p m (.write kind bytes)

theorem serveRmw (who : RmwKind) (loc : Loc) (g : loc.Value → loc.Value) :
    let old := m.read (8 * loc.length) loc
    Served p m (.rmw who (loc.change old (g old))) (m.write (loc.place (g old))) := by
  intro old
  refine ⟨_, .rmw _ _ ?_ ?_, .inl ?_⟩
  · cases who <;> rfl
  · rw [Loc.oldBytes_change]
    exact (Contents.holds_place rfl).2 rfl
  · rw [Loc.newBytes_change]
    cases who <;> exact Memory.setPrefetched_self (.initial _) (.processor 0)

theorem serveFence (f : Fence) : Served p m (.fence f) m := by
  cases f with
  | buffered k => exact ⟨_, .buffered k, propagate p m (.fence k)⟩
  | lfence => exact ⟨_, .lfence rfl, .inl rfl⟩
  | drain => exact ⟨_, .drain rfl, .inl rfl⟩
  | discardPrefetch => exact ⟨_, .discardPrefetch, .inl (Memory.setPrefetched_self _ _)⟩
  | discardRewritten => exact ⟨_, .discardRewritten, .inl (Memory.setPrefetched_self _ _)⟩

end X86Verify.Machine.ExecutionPath
