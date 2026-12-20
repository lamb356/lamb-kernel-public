import X86Verify.Machine.Frame
import X86Verify.ProgramImage

/-!
Machine contracts for the 64-bit ELF's frozen LKIR v1 header. The ten counts are
arbitrary 32-bit words. Their meaning is specified in natural numbers in file order.
The parser only interprets the first 64 bytes, irrespective of the body length.
-/
namespace X86Verify.Header
open X86 X86.User Machine

abbrev Word := Bits 32

structure Counts where
  strings : Word
  names : Word
  levels : Word
  levelLists : Word
  nameLists : Word
  exprs : Word
  decls : Word
  indTypes : Word
  indCtors : Word
  mutDefs : Word

/-- Exact byte length, using the frozen section strides. -/
def Counts.total (s : Counts) : Nat :=
  64 + s.strings.toNat + 16 * s.names.toNat + 12 * s.levels.toNat +
    4 * s.levelLists.toNat + 4 * s.nameLists.toNat + 24 * s.exprs.toNat +
    8 * s.indCtors.toNat + 16 * s.indTypes.toNat + 32 * s.mutDefs.toNat + 32 * s.decls.toNat

/-- The ten fields accessed in an IrHeader. The first two words, version and flags,
do not enter the arithmetic. -/
structure CountsAt (c : Context) (m : Contents) (p : U64) (s : Counts) : Prop where
  strings : Read c m (p + 8#64) s.strings
  names : Read c m (p + 12#64) s.names
  levels : Read c m (p + 16#64) s.levels
  levelLists : Read c m (p + 20#64) s.levelLists
  nameLists : Read c m (p + 24#64) s.nameLists
  exprs : Read c m (p + 28#64) s.exprs
  decls : Read c m (p + 32#64) s.decls
  indTypes : Read c m (p + 36#64) s.indTypes
  indCtors : Read c m (p + 40#64) s.indCtors
  mutDefs : Read c m (p + 44#64) s.mutDefs

structure Kept (a b : IntRegs) : Prop where
  rbx : b.gpr.get .rbx = a.gpr.get .rbx
  rbp : b.gpr.get .rbp = a.gpr.get .rbp
  r12 : b.gpr.get .r12 = a.gpr.get .r12
  r13 : b.gpr.get .r13 = a.gpr.get .r13
  r14 : b.gpr.get .r14 = a.gpr.get .r14
  r15 : b.gpr.get .r15 = a.gpr.get .r15
  df : b.flags.df = a.flags.df

structure Return (c : Context) (a : IntRegs) (m : Contents) (dst sp ret : U64)
    (writes : Nat → Prop) (b : IntRegs) (m' : Contents) : Prop where
  rip : b.rip = ret
  rsp : b.gpr.get .rsp = sp + 8#64
  rax : b.gpr.get .rax = dst
  kept : Kept a b
  code : programImage.Loaded c m'
  frame : Outside c m m' writes

/-- A leaf call. The caller supplies writable result slots disjoint from the return address.
No hypothesis that the total fits is needed. -/
structure TotalEntry (c : Context) (p dst sp ret : U64) (s : Counts)
    (a : IntRegs) (m : Contents) : Prop where
  code : programImage.Loaded c m
  rip : a.rip = 0x40f821#64
  rsi : a.gpr.get .rsi = p
  rdi : a.gpr.get .rdi = dst
  rsp : a.gpr.get .rsp = sp
  stack : Stack c m sp ret 0
  counts : CountsAt c m p s
  tag : ∃ old : Byte, Cell c m dst old
  result : ∃ old : U64, Cell c m (dst + 8#64) old
  apart : dst.toNat + 16 ≤ sp.toNat ∨ sp.toNat + 8 ≤ dst.toNat

def TotalWrites (dst : U64) (la : Nat) : Prop :=
  Region dst 1 la ∨ Region (dst + 8#64) 8 la

/-- Successful Rust result, including the exact natural length, guard against overflow,
return control, callee-saved registers, code and a physical frame. -/
structure TotalPost (c : Context) (a : IntRegs) (m : Contents) (dst sp ret : U64) (s : Counts)
    (b : IntRegs) (m' : Contents) : Prop extends Return c a m dst sp ret (TotalWrites dst) b m' where
  tag : Cell c m' dst 0xff#8
  size : ∃ n : U64, Cell c m' (dst + 8#64) n ∧ n.toNat = s.total
  bound : 64 ≤ s.total ∧ s.total ≤ 64 + 149 * (2 ^ 32 - 1) ∧ s.total < 2 ^ 64

def TotalCorrect : Prop :=
  ∀ c a m p dst sp ret s, Triple c
    (fun b m' => b = a ∧ m' = m ∧ TotalEntry c p dst sp ret s b m')
    (TotalPost c a m dst sp ret s)

/-! ## IrView.parse_header -/

/-- LKIR v1's eight magic bytes, read as one little-endian word. -/
def magic : U64 := 0x31303052494c4b4c#64

/-- Raw, unvalidated fields. -/
structure Raw where
  signature : U64
  version : Word
  flags : Word
  counts : Counts
  reserved0 : Word
  reserved1 : Word

/-- Rust's first reported error in validation order. -/
inductive Failure
  | truncated | badMagic | unsupportedVersion | flags | reserved0 | reserved1 | names | levels

def Raw.error (r : Raw) (len : U64) : Option Failure :=
  if len.toNat < 64 then some .truncated
  else if r.signature ≠ magic then some .badMagic
  else if r.version ≠ 1#32 then some .unsupportedVersion
  else if r.flags ≠ 0#32 then some .flags
  else if r.reserved0 ≠ 0#32 then some .reserved0
  else if r.reserved1 ≠ 0#32 then some .reserved1
  else if r.counts.names = 0#32 then some .names
  else if r.counts.levels = 0#32 then some .levels
  else none

/-- The 48 defined bytes of the IrHeader, in memory order. -/
def Counts.headerBytes (s : Counts) (version flags : Word) : List Byte :=
  version.toBytes ++ flags.toBytes ++
    s.strings.toBytes ++ s.names.toBytes ++ s.levels.toBytes ++ s.levelLists.toBytes ++
    s.nameLists.toBytes ++ s.exprs.toBytes ++ s.decls.toBytes ++ s.indTypes.toBytes ++
    s.indCtors.toBytes ++ s.mutDefs.toBytes

/-- Exact payload for an accepted LKIR v1 header. -/
def Counts.bytes (s : Counts) : List Byte := s.headerBytes 1#32 0#32

def Raw.bytes (r : Raw) : List Byte :=
  r.signature.toBytes ++ r.counts.headerBytes r.version r.flags ++
    r.reserved0.toBytes ++ r.reserved1.toBytes

/-- Exactly the first 64 bytes of the slice, at any alignment. -/
structure Wire (c : Context) (m : Contents) (p : U64) (r : Raw) : Prop where
  low : p.toNat + 64 ≤ 2 ^ 47
  read : PointsTo c.space c.fp m .read p.toNat r.bytes

/-- A mapped, stable, readable and writable region. No initial byte values are assumed. -/
structure Writable (c : Context) (p : U64) (count : Nat) : Prop where
  low : p.toNat + count ≤ 2 ^ 47
  access : ∀ i, i < count → ∃ a, c.space.lookup .read (p.toNat + i) = some a ∧
    c.space.lookup .write (p.toNat + i) = some a ∧ c.fp.stable a ∧ c.fp.writable a

structure Call where
  p : U64
  len : U64
  dst : U64
  sp : U64
  ret : U64
  raw : Raw

def Call.error (t : Call) := t.raw.error t.len

def OffStack (sp : U64) (lo size : Nat) : Prop :=
  lo + size ≤ sp.toNat - 144 ∨ sp.toNat + 8 ≤ lo

/-- The only read from rodata is the eight-byte LKIR magic at 0x42afdf. -/
def MagicAt (c : Context) (m : Contents) :=
  PointsTo c.space c.fp m .read 0x42afdf ((List.range' 0x42afdf 8).map rodataImage.get)

/-- The truncated path has no precondition on the input mapping. The 18 slots below
RSP cover three saves, 112 bytes of local storage and one call or temporary push. -/
structure ParseEntry (c : Context) (t : Call) (a : IntRegs) (m : Contents) : Prop where
  code : programImage.Loaded c m
  rip : a.rip = 0x421335#64
  rsp : a.gpr.get .rsp = t.sp
  rdi : a.gpr.get .rdi = t.dst
  rsi : a.gpr.get .rsi = t.p
  rdx : a.gpr.get .rdx = t.len
  forward : a.flags.df = false
  stack : Stack c m t.sp t.ret 18
  output : Writable c t.dst 56
  aligned : t.dst.toNat % 8 = 0
  separate : OffStack t.sp t.dst.toNat 56
  header : 64 ≤ t.len.toNat → Wire c m t.p t.raw ∧ OffStack t.sp t.p.toNat 64 ∧
    MagicAt c m ∧ OffStack t.sp 0x42afdf 8

def ParsePre (c : Context) (a : IntRegs) (m : Contents) (t : Call) : Post :=
  fun b m' => b = a ∧ m' = m ∧ ParseEntry c t b m'

/-- Error names are FatPtr pairs into the pinned read-only segment. -/
def FieldError (c : Context) (m : Contents) (p addr length : U64) (v : Word) : Prop :=
  Read c m p 4#8 ∧ Read c m (p + 4#64) v ∧
    Read c m (p + 8#64) addr ∧ Read c m (p + 16#64) length

def TableError (c : Context) (m : Contents) (p addr length : U64) : Prop :=
  Read c m p 5#8 ∧ Read c m (p + 8#64) addr ∧ Read c m (p + 16#64) length

/-- The linked ABI's exact discriminant and the defined parts of the error payload. -/
def Rejection (c : Context) (m : Contents) (t : Call) : Failure → Prop
  | .truncated => Read c m t.dst 0#8 ∧ Read c m (t.dst + 8#64) 64#64 ∧
      Read c m (t.dst + 16#64) t.len
  | .badMagic => Read c m t.dst 2#8 ∧
      PointsTo c.space c.fp m .read (t.dst.toNat + 1) t.raw.signature.toBytes
  | .unsupportedVersion => Read c m t.dst 3#8 ∧ Read c m (t.dst + 4#64) t.raw.version
  | .flags => FieldError c m t.dst 0x42b014#64 5#64 t.raw.flags
  | .reserved0 => FieldError c m t.dst 0x42b00b#64 9#64 t.raw.reserved0
  | .reserved1 => FieldError c m t.dst 0x42b002#64 9#64 t.raw.reserved1
  | .names => TableError c m t.dst 0x42aff7#64 5#64
  | .levels => TableError c m t.dst 0x42affc#64 6#64

def ParseWrites (t : Call) (la : Nat) : Prop := Scratch t.sp 18 la ∨ Region t.dst 56 la

def ParseReturn (c : Context) (a : IntRegs) (m : Contents) (t : Call) : Post :=
  Return c a m t.dst t.sp t.ret (ParseWrites t)

/-- The validation cut is just before the final 48-byte REP MOVSB. All guards, the
bytewise magic check, the construction of the full header and the total length call
have finished. Reporting the register and stack layout makes this cut composable. -/
structure Prepared (c : Context) (a : IntRegs) (m : Contents) (t : Call)
    (b : IntRegs) (m' : Contents) : Prop where
  code : programImage.Loaded c m'
  rip : b.rip = 0x4214d2#64
  rsp : b.gpr.get .rsp = slot t.sp 17
  rbx : b.gpr.get .rbx = t.dst
  rsi : b.gpr.get .rsi = slot t.sp 16
  rdi : b.gpr.get .rdi = t.dst + 4#64
  rcx : b.gpr.get .rcx = 48#64
  r12 : b.gpr.get .r12 = a.gpr.get .r12
  r13 : b.gpr.get .r13 = a.gpr.get .r13
  r15 : b.gpr.get .r15 = a.gpr.get .r15
  forward : b.flags.df = false
  rbpSaved : Read c m' (slot t.sp 1) (a.gpr.get .rbp)
  r14Saved : Read c m' (slot t.sp 2) (a.gpr.get .r14)
  rbxSaved : Read c m' (slot t.sp 3) (a.gpr.get .rbx)
  bytes : PointsTo c.space c.fp m' .read (slot t.sp 16).toNat t.raw.counts.bytes
  size : ∃ n : U64, Read c m' (slot t.sp 9) n ∧ n.toNat = t.raw.counts.total
  frame : Outside c m m' (Scratch t.sp 18)

def ParsePost (c : Context) (a : IntRegs) (m : Contents) (t : Call) : Post := fun b m' =>
  match t.error with
  | some reason => ParseReturn c a m t b m' ∧ Rejection c m' t reason
  | none => Prepared c a m t b m'

def ParseCorrect : Prop :=
  ∀ c a m t, Triple c (ParsePre c a m t) (ParsePost c a m t)

/-! ## Returning through REP MOVSB

A suspended Rattle string instruction can set RF and resume at its own PC. This is
a different instruction boundary from a scalar Machine.Step. The restriction here
is on the profile of the copy only. The guard, helper calls and all error returns
above are quantified over the unrestricted scalar model.
-/

/-- A copy executes in one-byte batches, re-fetching between bytes. Its two operand
translations and the other processor choices remain under Rattle's control. -/
structure ByteProfile (profile : Profile) : Prop where
  fetch : profile .repOutlivesCode = .never
  order : profile .stringLoadsReorder = .never
  once : profile .repeatedStores = .never
  probe : profile .repProbesTarget = .never
  alias : profile .aliasedCopyUndefined = .never

/-- One full cycle of the x86 ISA, including the hardware fetch, decode, memory requests,
fault handling and permitted restart at the same RIP. Finishing the copy clears RF. -/
def CopyStep (c : Context) (a : IntRegs) (m : Contents) (Q : Post) : Prop :=
  ∀ (h : UserConfig) (cpu : CpuModel) (r : Regs) (fault : Exception → InstrState → Prop),
    let s : WpEnv := ⟨h, c.space, c.fp, fault, cpu, r⟩
    cpu.has .cmov = true → ByteProfile h.cfg.profile → Ordinary h r → intRegs r.user = a →
    s.Restarts ⟨r, m, false⟩ →
    s.Wp (x86Isa cpu r .instruction) ⟨r, m, false⟩ fun r' y =>
      y.saved = r ∧ Ordinary h r' ∧
      r' = withIntRegs { r with systemFlags.rf := r'.systemFlags.rf } (intRegs r'.user) ∧
      (r'.systemFlags.rf = false ∨ r'.rip = r.rip) ∧ Q (intRegs r'.user) y.mem

/-- A finite sequence of copy cycles at the single linked REP instruction, followed
by ordinary scalar instructions through RET. No execution hypothesis is provided by a caller. -/
inductive CopyExec (c : Context) (Q : Post) : Post where
  | scalar {a m} (rest : Exec c Q a m) : CopyExec c Q a m
  | copy {a m} (here : a.rip = 0x4214d2#64) (R : Post) (first : CopyStep c a m R)
      (rest : ∀ b n, R b n → CopyExec c Q b n) : CopyExec c Q a m

def Returned (c : Context) (a : IntRegs) (m : Contents) (t : Call) : Post := fun b m' =>
  ParseReturn c a m t b m' ∧
    match t.error with
    | some reason => Rejection c m' t reason
    | none => Read c m' t.dst 0xff#8 ∧
        PointsTo c.space c.fp m' .read (t.dst.toNat + 4) t.raw.counts.bytes

def ReturnCorrect : Prop :=
  ∀ c a m t, Triple c (ParsePre c a m t) (CopyExec c (Returned c a m t))

def Correct : Prop := TotalCorrect ∧ ParseCorrect ∧ ReturnCorrect

end X86Verify.Header
