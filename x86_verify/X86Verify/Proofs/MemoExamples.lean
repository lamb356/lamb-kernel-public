import X86Verify.Proofs.MemoTable
import X86Verify.Proofs.Realization
import X86Verify.Proofs.Abi.Witness

/-!
Direct user-machine witnesses for the linked memo routines. Two distinct
keys, passed with their larger component first, select the same set. Its
last word is the last word of the arena. Way zero holds a true result for
the resident key. The other ways start vacant.
-/
namespace X86Verify.MemoTable.Examples
open X86 X86.User Machine Machine.ExecutionPath
open Abi.Witness (ctx sp ret)

inductive Query | resident | fresh

def call (q : Query) : Call where
  table := 0x10000
  arena := 0x10028
  sp := sp
  ret := ret
  data := 0x10038
  len := 44
  base := 4
  power := 3
  mask := 1
  lhs := 0x23
  rhs := match q with | .resident => 0x13 | .fresh => 0x1a
  hash := 0x0123456789abcdef
  epoch := 0x2000000b

theorem offset (q : Query) : (call q).off = 24#32 := by cases q <;> decide

theorem address (q : Query) : (call q).ptr = 0x10098#64 := by
  rw [Call.ptr, offset]
  rfl

theorem active (q : Query) : (call q).active := by
  refine ⟨show 2 ≤ 3 by decide, ?_⟩
  rw [Call.fits, offset]
  exact (show 24 + 20 < 2 ^ 32 ∧ 24 + 20 ≤ 44 by decide)

theorem layout (q : Query) : Layout (call q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  all_goals try rw [address]
  all_goals try rw [offset]
  all_goals dsimp only [call, OffStack, Separate]; decide

def first : Way := ⟨0x13, 0x23, 0x89abcdef, 0x01234567, 0xc000000b⟩

def initial : State :=
  ⟨⟨0, 0, 0⟩, fun i => if i = 0 then first else ⟨0, 0, 0, 0, 0⟩⟩

/-- The ABI witness maps these bytes at 0x10000 and zero-fills the tail.
The descriptor and padding occupy 40 bytes, then the 16-byte slice header.
There are 24 words before the selected set in the slice. -/
def bytes : List Byte :=
  let t := call .resident
  List.replicate 24 0 ++ t.base.toBytes ++ t.power.toBytes ++ t.mask.toBytes ++
  List.replicate 4 0 ++ t.data.toBytes ++ t.len.toBytes ++
  List.replicate 96 0 ++ first.x.toBytes ++ first.y.toBytes ++
  first.lo.toBytes ++ first.hi.toBytes ++ first.metadata.toBytes

def raw : Contents := Abi.Witness.mem bytes

private theorem cell {n : Nat} {p : U64} {w : Bits n}
    (low : p.toNat + n / 8 ≤ 0x400000) (aligned : p.toNat % 8 + n / 8 ≤ 8)
    (data : (List.range' p.toNat (n / 8)).map raw.get = w.toBytes) : Cell ctx raw p w := by
  have held {k : AccessKind} (perm : k = .read ∨ k = .write) :
      PointsTo ctx.space ctx.fp raw k p.toNat w.toBytes := by
    refine ⟨fun i b hit => ?_⟩
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    rw [bytes_size] at lt
    rw [← data, List.getElem?_map, List.getElem?_range' lt, Nat.one_mul] at hit
    cases hit
    obtain ⟨map, allow⟩ := Abi.Witness.dataAt (p := p.toNat + i) (by omega) k perm
    exact ⟨_, map, rfl, allow⟩
  exact ⟨⟨by omega, aligned, held (.inl rfl)⟩, held (.inr rfl)⟩

/-- The seventh argument of insert is immediately above the return address. -/
def mem (v : Bool) := ctx.store raw (sp + 8#64) (Bits.ofBool 8 v)

private theorem arg : Cell ctx raw (sp + 8#64) 0#8 := cell (by decide) (by decide) (by decide)

theorem loaded (v : Bool) : programImage.Loaded ctx (mem v) :=
  arg.loaded (Abi.Witness.loaded bytes) _

private theorem keptCell {v : Bool} {n : Nat} {p : U64} {w : Bits n}
    (low : p.toNat + n / 8 ≤ (sp + 8#64).toNat) (aligned : p.toNat % 8 + n / 8 ≤ 8)
    (data : (List.range' p.toNat (n / 8)).map raw.get = w.toBytes) : Cell ctx (mem v) p w :=
  (cell (Nat.le_trans low (by decide)) aligned data).keep (.inl low)

private theorem stack (v : Bool) : Stack ctx (mem v) sp ret 12 := by
  have h := Abi.Witness.stack bytes
  have short : Stack ctx raw sp ret 12 :=
    ⟨h.ra, h.low, by decide, fun i pos le => h.cells i pos (by omega)⟩
  refine short.keep (Outside.single (v := Bits.ofBool 8 v)) ?_
  intro x lo hi inArg
  exact Nat.not_le.mpr hi inArg.1

local macro "memo_cell" : tactic =>
  `(tactic| exact keptCell (by decide) (by decide) (by decide))

private theorem rows (v : Bool) : Rows ctx (mem v) 0x10098#64 initial.ways := by
  intro i
  have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases all with rfl | rfl | rfl | rfl <;> constructor <;> memo_cell

private theorem stats (v : Bool) : Stats ctx (mem v) 0x10000#64 initial.stats := by
  constructor <;> memo_cell

private theorem heap (q : Query) (v : Bool) : Heap ctx (mem v) (call q) initial := by
  refine ⟨stats v, ?_, ?_, ?_, ?_, ?_, fun _ => by rw [address]; exact rows v⟩
  all_goals dsimp only [call]; apply Cell.toRead; memo_cell

def entry (q : Query) (op : Operation) : IntRegs where
  rip := op.pc
  flags := Flags.ofBits 0
  gpr := .ofFn fun
    | .rsp => sp
    | .rdi => (call q).table
    | .rsi => (call q).arena
    | .rdx => Bits.zext 64 (call q).lhs
    | .rcx => Bits.zext 64 (call q).rhs
    | .r8 => (call q).hash
    | .r9 => Bits.zext 64 (call q).epoch
    | _ => 0

theorem resident_hit : scan initial.ways (call .resident).key 0 none = .hit 0 :=
  scan_hit 0 none rfl rfl

theorem fresh_miss : scan initial.ways (call .fresh).key 0 none = .miss (some 1) := by
  refine (scan_skip 0 none rfl rfl).trans ?_
  refine (scan_stale 1 none rfl).trans ?_
  refine (scan_stale 2 (some 1) rfl).trans ?_
  refine (scan_stale 3 (some 1) rfl).trans ?_
  exact scan_done _ _ _

def hashEntry (q : Query) : IntRegs where
  rip := 0x423906
  flags := Flags.ofBits 0
  gpr := .ofFn fun
    | .rsp => sp
    | .rdi => (call q).table
    | .rsi => Bits.zext 64 (call q).key.x
    | .rdx => Bits.zext 64 (call q).key.y
    | .rcx => (call q).key.hash
    | .r8 => Bits.zext 64 (call q).key.epoch
    | _ => 0

/-- Both hashes return the offset proved in `offset`. -/
theorem setBase_trace (q : Query) :
    Trace ctx (SetBasePost ctx (hashEntry q) (mem false) (call q).table sp ret
      (call q).base (call q).mask (call q).key) (hashEntry q) (mem false) := by
  have h := stack false
  have pair : Stack ctx (mem false) sp ret 2 :=
    ⟨h.ra, h.low, by decide, fun i pos le => h.cells i pos (by omega)⟩
  refine Exec.traced (setBaseCorrect ctx (hashEntry q) (mem false) (call q).table sp ret
    (call q).base (call q).mask (call q).key _ _
    ⟨rfl, rfl, loaded false, rfl, rfl, dword _, dword _, rfl, dword _, rfl, pair,
      (layout q).table, ?_, (heap q false).base, (heap q false).mask⟩)
  dsimp only [call]
  decide

private theorem runLookup (q : Query) {m : Contents} {s : State}
    (code : programImage.Loaded ctx m) (st : Stack ctx m sp ret 12)
    (storage : Heap ctx m (call q) s) :
    Exec ctx (Returned ctx (entry q .lookup) m (call q)
      (lookup s (scan s.ways (call q).key 0 none))) (entry q .lookup) m := by
  have run := lookup_defeq ctx (entry q .lookup) m (call q) s _ _
    ⟨rfl, rfl, code, rfl, rfl, rfl, rfl, dword _, dword _, rfl, dword _,
      (fun _ e => nomatch e), st, layout q, storage⟩
  rw [result, if_pos (active q).1, if_pos (active q).2] at run
  exact run

private theorem runInsert (q : Query) (v : Bool) :
    Exec ctx (Returned ctx (entry q (.insert v)) (mem v) (call q)
      (insert initial (call q).key v (scan initial.ways (call q).key 0 none)))
      (entry q (.insert v)) (mem v) := by
  have run := insert_defeq v ctx (entry q (.insert v)) (mem v) (call q) initial _ _
    ⟨rfl, rfl, loaded v, rfl, rfl, rfl, rfl, dword _, dword _, rfl, dword _,
      fun _ e => by cases e; exact (arg.put _).toRead, stack v, layout q, heap q v⟩
  rw [result, if_pos (active q).1, if_pos (active q).2] at run
  exact run

/-- A resident hit returns true and increments only the hit counter. -/
theorem lookup_trace :
    Trace ctx (Returned ctx (entry .resident .lookup) (mem false) (call .resident)
      ⟨⟨⟨1, 0, 0⟩, touch initial.ways 0⟩, 0, some 1⟩)
      (entry .resident .lookup) (mem false) := by
  have run := runLookup .resident (loaded false) (stack false) (heap .resident false)
  rw [resident_hit] at run
  exact run.traced

/-- The colliding key misses after the scan of all four ways. -/
theorem lookup_miss_trace :
    Trace ctx (Returned ctx (entry .fresh .lookup) (mem false) (call .fresh)
      ⟨⟨⟨0, 1, 0⟩, initial.ways⟩, 0, some 2⟩)
      (entry .fresh .lookup) (mem false) := by
  have run := runLookup .fresh (loaded false) (stack false) (heap .fresh false)
  rw [fresh_miss] at run
  exact run.traced

/-- Change the resident value from true to false without evicting a way. -/
theorem insert_update_trace :
    Trace ctx (Returned ctx (entry .resident (.insert false)) (mem false) (call .resident)
      ⟨⟨initial.stats, touch (replace initial.ways 0 { first with metadata := 0x8000000b }) 0⟩,
        0xff, none⟩) (entry .resident (.insert false)) (mem false) := by
  have run := runInsert .resident false
  rw [resident_hit] at run
  exact run.traced

def filled (v : Bool) : State :=
  ⟨initial.stats, touch (fill initial.ways 1 (call .fresh).key v) 1⟩

theorem filled_row (v : Bool) :
    (filled v).ways 1 = ⟨0x1a, 0x23, 0x89abcdef, 0x01234567,
      if v then 0xc000000b else 0x8000000b⟩ := by cases v <;> rfl

theorem filled_hit (v : Bool) : scan (filled v).ways (call .fresh).key 0 none = .hit 1 := by
  cases v <;> exact (scan_skip 0 none rfl rfl).trans (scan_hit 1 none rfl rfl)

private theorem runFill (v : Bool) :
    Exec ctx (Returned ctx (entry .fresh (.insert v)) (mem v) (call .fresh)
      ⟨filled v, 0xff, none⟩) (entry .fresh (.insert v)) (mem v) := by
  have run := runInsert .fresh v
  rw [fresh_miss] at run
  exact run

/-- The first free way receives both halves of the hash and the supplied bit. -/
theorem insert_trace (v : Bool) :
    Trace ctx (Returned ctx (entry .fresh (.insert v)) (mem v) (call .fresh)
      ⟨filled v, 0xff, none⟩) (entry .fresh (.insert v)) (mem v) :=
  (runFill v).traced

-- The frame preserves the return address. The twelve scratch cells are
-- still writable, even when the first call changed their contents.
private theorem stackAfter {n : Contents} {v : Bool}
    (out : Outside ctx (mem v) n (Writes (call .fresh))) : Stack ctx n sp ret 12 := by
  have st := stack v
  refine ⟨out.read st.ra ?_, st.low, st.room, fun i pos le => ?_⟩
  · intro j lt
    apply (layout .fresh).stackArgs (Nat.le_add_right ..)
    change sp.toNat + j < sp.toNat + 16
    omega
  · obtain ⟨_, old⟩ := st.cells i pos le
    exact old.refresh n

/-- Two calls with separate entry registers. The lookup starts in the exact
memory returned by insert and recovers the inserted bit from way one. -/
theorem insert_lookup_trace (v : Bool) :
    Trace ctx (fun b n =>
      Returned ctx (entry .fresh (.insert v)) (mem v) (call .fresh)
        ⟨filled v, 0xff, none⟩ b n ∧
      Trace ctx (Returned ctx (entry .fresh .lookup) n (call .fresh)
          ⟨⟨⟨1, 0, 0⟩, touch (filled v).ways 1⟩, 0, some (Bits.ofBool 8 v)⟩)
        (entry .fresh .lookup) n)
      (entry .fresh (.insert v)) (mem v) := by
  refine ((runFill v).mono ?_).traced
  intro b n post
  have run := runLookup .fresh (s := filled v) post.code (stackAfter post.frame) post.heap
  rw [filled_hit] at run
  refine ⟨post, ?_⟩
  cases v <;> exact run.traced

end X86Verify.MemoTable.Examples
