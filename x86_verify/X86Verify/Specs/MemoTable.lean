import X86Verify.Machine.Frame
import X86Verify.ProgramImage

/-!
The release ABI of the four-way DefEq memo table. Offsets are in arena words.
Each way stores two sorted keys, both halves of a context hash and a metadata
word. The two hash multiplications, offsets and counters use wrapping arithmetic.
-/
namespace X86Verify.MemoTable
open X86 X86.User Machine

abbrev Word := Bits 32

/-- SplitMix64's finalizer, as used by the kernel. -/
def splitmix64 (z : U64) : U64 :=
  let a := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9#64
  let b := (a ^^^ (a >>> 27)) * 0x94d049bb133111eb#64
  b ^^^ (b >>> 31)

structure Key where
  x : Word
  y : Word
  hash : U64
  epoch : Word

def Key.seed (k : Key) : U64 :=
  ((Bits.zext 64 k.x <<< 32) ||| Bits.zext 64 k.y) ^^^
    (k.hash * 0x9e3779b97f4a7c15#64) ^^^ (Bits.zext 64 k.epoch * 0xbf58476d1ce4e5b9#64)

/-- The index is obtained from the low word of the mixed key, then scaled
by the twenty words in a set. The hash uses all 32 epoch bits. -/
def setBase (base mask : Word) (k : Key) : Word :=
  base + (Bits.zext 32 (splitmix64 k.seed) &&& mask) * 20#32

def Preserved (a b : IntRegs) (changed : List Gpr) : Prop :=
  ∀ g, g ∉ changed → b.gpr.get g = a.gpr.get g

/-- Arbitrary initial flags and arbitrary high halves of all 32-bit arguments. -/
structure SetBasePre (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64)
    (base mask : Word) (k : Key) (b : IntRegs) (m' : Contents) : Prop where
  before : b = a
  mem : m' = m
  code : programImage.Loaded c m'
  rip : b.rip = 0x423906#64
  rdi : b.gpr.get .rdi = p
  rsi : Bits.zext 32 (b.gpr.get .rsi) = k.x
  rdx : Bits.zext 32 (b.gpr.get .rdx) = k.y
  rcx : b.gpr.get .rcx = k.hash
  r8 : Bits.zext 32 (b.gpr.get .r8) = k.epoch
  rsp : b.gpr.get .rsp = sp
  stack : Stack c m' sp ret 2
  low : p.toNat + 36 ≤ 2 ^ 47
  apart : p.toNat + 36 ≤ sp.toNat - 16 ∨ sp.toNat + 8 ≤ p.toNat
  start : Read c m' (p + 24#64) base
  sets : Read c m' (p + 32#64) mask

structure SetBasePost (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64)
    (base mask : Word) (k : Key) (b : IntRegs) (m' : Contents) : Prop where
  rip : b.rip = ret
  rsp : b.gpr.get .rsp = sp + 8#64
  rax : b.gpr.get .rax = Bits.zext 64 (setBase base mask k)
  kept : Preserved a b [.rax, .rcx, .rdx, .rsi, .rdi, .rsp]
  code : programImage.Loaded c m'
  frame : Outside c m m' (Scratch sp 2)
  start : Read c m' (p + 24#64) base
  sets : Read c m' (p + 32#64) mask

def SetBaseCorrect : Prop :=
  ∀ c a m p sp ret base mask k, Triple c
    (SetBasePre c a m p sp ret base mask k) (SetBasePost c a m p sp ret base mask k)

/-- Numbering of ways and their five little-endian words. -/
abbrev WayNo := Fin 4

structure Way where
  x : Word
  y : Word
  lo : Word
  hi : Word
  metadata : Word

abbrev Bucket := WayNo → Way

def Key.lo (k : Key) : Word := Bits.zext 32 k.hash
def Key.hi (k : Key) : Word := Bits.zext 32 (k.hash >>> 32)
def Key.generation (k : Key) : Word := k.epoch &&& 0x1fffffff#32

def Way.live (w : Way) (k : Key) : Bool :=
  Bits.msb w.metadata && ((w.metadata &&& 0x1fffffff#32) == k.generation)

def Way.same (w : Way) (k : Key) : Bool :=
  (w.x == k.x) && (w.y == k.y) && (w.lo == k.lo) && (w.hi == k.hi)

def Way.value (w : Way) : Byte := Bits.ofBool 8 (Bits.bit w.metadata 30)

/-- Lookup returns the first live key match. Insert uses the same search,
remembering the first vacant or stale way in case no matching key is found. -/
inductive Choice
  | hit (i : WayNo)
  | miss (free : Option WayNo)

def scan (s : Bucket) (k : Key) (i : Nat) (free : Option WayNo) : Choice :=
  if h : i < 4 then
    let j : WayNo := ⟨i, h⟩
    if (s j).live k then
      if (s j).same k then .hit j else scan s k (i + 1) free
    else scan s k (i + 1) (free.or (some j))
  else .miss free
termination_by 4 - i

def replace (s : Bucket) (i : WayNo) (w : Way) : Bucket :=
  fun j => if j = i then w else s j

def mark (s : Bucket) (i : WayNo) (bit : Bool) : Bucket :=
  replace s i { s i with metadata :=
    if bit then (s i).metadata ||| 0x20000000#32 else (s i).metadata &&& 0xdfffffff#32 }

/-- The tree's root is in way zero, with its children in ways one and two. -/
def touch (s : Bucket) (i : WayNo) : Bucket :=
  if i = 0 then mark (mark s 0 true) 1 true
  else if i = 1 then mark (mark s 0 true) 1 false
  else if i = 2 then mark (mark s 0 false) 2 true
  else mark (mark s 0 false) 2 false

/-- Used only when every way is live in the current generation. -/
def victim (s : Bucket) : WayNo :=
  if Bits.bit (s 0).metadata 29 then
    if Bits.bit (s 2).metadata 29 then 3 else 2
  else if Bits.bit (s 1).metadata 29 then 1 else 0

def newMeta (k : Key) (value : Bool) : Word :=
  0x80000000#32 ||| (if value then 0x40000000#32 else 0#32) ||| k.generation

def writeMeta (old : Word) (k : Key) (value : Bool) : Word :=
  (old &&& 0x20000000#32) ||| newMeta k value

def fill (s : Bucket) (i : WayNo) (k : Key) (value : Bool) : Bucket :=
  replace s i ⟨k.x, k.y, k.lo, k.hi, writeMeta (s i).metadata k value⟩

structure Counters where
  hits : U64
  misses : U64
  evictions : U64

structure State where
  stats : Counters
  ways : Bucket

inductive Operation
  | lookup
  | insert (value : Bool)

def Operation.pc : Operation → U64
  | .lookup => 0x42372d#64
  | .insert _ => 0x4235cd#64

/-- Rust returns a discriminant in AL. A lookup also returns a payload in DL.
The three successful lookup payloads are 0 (false), 1 (true), 2 (absent). -/
structure Result where
  state : State
  al : Byte
  dl : Option Byte

def Result.regs (r : Result) (b : IntRegs) : Prop :=
  Bits.zext 8 (b.gpr.get .rax) = r.al ∧
    ∀ d, r.dl = some d → Bits.zext 8 (b.gpr.get .rdx) = d

def lookup (s : State) : Choice → Result
  | .hit i => ⟨⟨{ s.stats with hits := s.stats.hits + 1#64 }, touch s.ways i⟩,
      0#8, some (s.ways i).value⟩
  | .miss _ => ⟨{ s with stats.misses := s.stats.misses + 1#64 }, 0#8, some 2#8⟩

def insert (s : State) (k : Key) (v : Bool) : Choice → Result
  | .hit i =>
    let w := { s.ways i with metadata := writeMeta (s.ways i).metadata k v }
    ⟨{ s with ways := touch (replace s.ways i w) i }, 0xff#8, none⟩
  | .miss (some i) =>
    ⟨{ s with ways := touch (fill s.ways i k v) i }, 0xff#8, none⟩
  | .miss none =>
    let i := victim s.ways
    ⟨⟨{ s.stats with evictions := s.stats.evictions + 1#64 },
      touch (fill s.ways i k v) i⟩, 0xff#8, none⟩

/-- Input values and the concrete pointers used by the two Rust methods. -/
structure Call where
  table : U64
  arena : U64
  sp : U64
  ret : U64
  data : U64
  len : U64
  base : Word
  mask : Word
  power : Word
  lhs : Word
  rhs : Word
  hash : U64
  epoch : Word

def Call.key (t : Call) : Key :=
  ⟨if t.lhs.toNat < t.rhs.toNat then t.lhs else t.rhs,
   if t.rhs.toNat < t.lhs.toNat then t.lhs else t.rhs, t.hash, t.epoch⟩

def Call.off (t : Call) : Word := setBase t.base t.mask t.key
def Call.ptr (t : Call) : U64 := t.data + Bits.ofNat 64 (4 * t.off.toNat)
def Call.enabled (t : Call) : Prop := 2 ≤ t.power.toNat
def Call.fits (t : Call) : Prop :=
  t.off.toNat + 20 < 2 ^ 32 ∧ t.off.toNat + 20 ≤ t.len.toNat
def Call.active (t : Call) : Prop := t.enabled ∧ t.fits

instance (t : Call) : Decidable t.enabled :=
  inferInstanceAs (Decidable (2 ≤ t.power.toNat))
instance (t : Call) : Decidable t.fits :=
  inferInstanceAs (Decidable (t.off.toNat + 20 < 2 ^ 32 ∧ t.off.toNat + 20 ≤ t.len.toNat))

/-- Disabled tables bypass hashing and never increment counters. A bounds
failure returns ErrorKind::ArenaOom without touching the table. -/
def result (op : Operation) (t : Call) (s : State) : Result :=
  if t.enabled then
    if t.fits then
      let choice := scan s.ways t.key 0 none
      match op with
      | .lookup => lookup s choice
      | .insert v => insert s t.key v choice
    else
      match op with
      | .lookup => ⟨s, 1#8, some 0#8⟩
      | .insert _ => ⟨s, 0#8, none⟩
  else
    match op with
    | .lookup => ⟨s, 0#8, some 2#8⟩
    | .insert _ => ⟨s, 0xff#8, none⟩

def wayAddr (p : U64) (i : WayNo) : U64 := p + Bits.ofNat 64 (20 * i.val)

structure Row (c : Context) (m : Contents) (p : U64) (w : Way) : Prop where
  x : Cell c m p w.x
  y : Cell c m (p + 4#64) w.y
  lo : Cell c m (p + 8#64) w.lo
  hi : Cell c m (p + 12#64) w.hi
  metadata : Cell c m (p + 16#64) w.metadata

def Rows (c : Context) (m : Contents) (p : U64) (s : Bucket) : Prop :=
  ∀ i, Row c m (wayAddr p i) (s i)

structure Stats (c : Context) (m : Contents) (p : U64) (s : Counters) : Prop where
  hits : Cell c m p s.hits
  misses : Cell c m (p + 8#64) s.misses
  evictions : Cell c m (p + 16#64) s.evictions

structure Heap (c : Context) (m : Contents) (t : Call) (s : State) : Prop where
  stats : Stats c m t.table s.stats
  base : Read c m (t.table + 24#64) t.base
  power : Read c m (t.table + 28#64) t.power
  mask : Read c m (t.table + 32#64) t.mask
  data : Read c m t.arena t.data
  len : Read c m (t.arena + 8#64) t.len
  rows : t.active → Rows c m t.ptr s.ways

def OffStack (sp p : U64) (n : Nat) : Prop :=
  p.toNat + n ≤ sp.toNat - 96 ∨ sp.toNat + 16 ≤ p.toNat

/-- Only the selected set is required in memory. In particular a failed
read has no precondition on an out-of-range data pointer. -/
structure Layout (t : Call) : Prop where
  table : t.table.toNat + 36 ≤ 2 ^ 47
  arena : t.arena.toNat + 16 ≤ 2 ^ 47
  apart : Separate t.table 288 t.arena 128
  tableStack : OffStack t.sp t.table 36
  arenaStack : OffStack t.sp t.arena 16
  inArena : t.active → t.data.toNat + 4 * (t.off.toNat + 20) ≤ 2 ^ 47
  tableRows : t.active → Separate t.table 288 t.ptr 640
  arenaRows : t.active → Separate t.arena 128 t.ptr 640
  rowStack : t.active → OffStack t.sp t.ptr 80

def Writes (t : Call) (la : Nat) : Prop :=
  Scratch t.sp 12 la ∨ t.active ∧ (Region t.table 24 la ∨ Region t.ptr 80 la)

def Saved (a b : IntRegs) : Prop :=
  Preserved a b [.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r10, .r11]

structure Pre (op : Operation) (c : Context) (a : IntRegs) (m : Contents)
    (t : Call) (s : State) (b : IntRegs) (n : Contents) : Prop where
  before : b = a
  mem : n = m
  code : programImage.Loaded c n
  rip : b.rip = op.pc
  rsp : b.gpr.get .rsp = t.sp
  rdi : b.gpr.get .rdi = t.table
  rsi : b.gpr.get .rsi = t.arena
  rdx : Bits.zext 32 (b.gpr.get .rdx) = t.lhs
  rcx : Bits.zext 32 (b.gpr.get .rcx) = t.rhs
  r8 : b.gpr.get .r8 = t.hash
  r9 : Bits.zext 32 (b.gpr.get .r9) = t.epoch
  value : ∀ v, op = .insert v → Read c n (t.sp + 8#64) (Bits.ofBool 8 v)
  stack : Stack c n t.sp t.ret 12
  layout : Layout t
  heap : Heap c n t s

structure Returned (c : Context) (a : IntRegs) (m : Contents) (t : Call)
    (r : Result) (b : IntRegs) (n : Contents) : Prop where
  rip : b.rip = t.ret
  rsp : b.gpr.get .rsp = t.sp + 8#64
  values : r.regs b
  kept : Saved a b
  code : programImage.Loaded c n
  frame : Outside c m n (Writes t)
  heap : Heap c n t r.state

def CorrectFor (op : Operation) : Prop :=
  ∀ c a m t s, Triple c (Pre op c a m t s) (Returned c a m t (result op t s))

def Correct : Prop := SetBaseCorrect ∧ CorrectFor .lookup ∧ ∀ v, CorrectFor (.insert v)

end X86Verify.MemoTable
