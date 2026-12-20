import X86Verify.Specs.Abi

/-!
The entry to check_lkir_in_arena, from the wrapper's Rust CALL target to
one of two cuts. A memo power above 24 jumps to the construction of an
invalid-configuration error. Every other input goes through the parser.
The parser result describes the actual first 64 bytes, with no wire-format
hypothesis on the input. Short slices need no padding in machine memory.
-/
namespace X86Verify.Front
open X86 X86.User Machine

def word (bs : List Byte) (i : Nat) : Bits 32 :=
  Bits.ofBytes 32 ((bs.drop i).take 4)

def header (bs : List Byte) : Header.Raw where
  signature := Bits.ofBytes 64 (bs.take 8)
  version := word bs 8
  flags := word bs 12
  counts := ⟨word bs 16, word bs 20, word bs 24, word bs 28, word bs 32,
    word bs 36, word bs 40, word bs 44, word bs 48, word bs 52⟩
  reserved0 := word bs 56
  reserved1 := word bs 60

/-- Stack positions below the C caller. Slots 33–38 contain the six Rust
saves, 39–83 are locals, 84 holds the return address of parse_header. -/
def parser (x : Abi.Call) : Header.Call where
  p := x.input
  len := x.len
  dst := slot x.sp 80
  sp := slot x.sp 84
  ret := 0x40e593#64
  raw := header x.data

def writes (x : Abi.Call) (p : Nat) := x.inStack p ∧ p < x.sp.toNat - 256

def saved : Nat → Gpr
  | 1 => .rbp
  | 2 => .r15
  | 3 => .r14
  | 4 => .r13
  | 5 => .r12
  | _ => .rbx

structure Frame (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (k : Nat) (n : Contents) : Prop where
  code : programImage.Loaded c n
  stack : Stack c n x.sp x.ret (32 + x.depth)
  spills : ∀ i, 0 < i → i ≤ k → Read c n (slot x.sp (32+i)) (a.gpr.get (saved i))
  outside : Outside c m n (writes x)
  ra : Read c n (slot x.sp 32) 0x40d651#64
  ptr : Read c n (slot x.sp 31) 4#64
  count : Read c n (slot x.sp 30) 0#64

structure Common (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop extends Frame c x a m 6 n where
  rsp : b.gpr.get .rsp = slot x.sp 83
  budget : b.gpr.get .r15 = Bits.zext 64 x.budget
  memo : b.gpr.get .rbp = Bits.zext 64 x.memo
  forward : b.flags.df = false

structure BadMemo (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop extends Common c x a m b n where
  bad : 24 < x.memo.toNat
  rip : b.rip = 0x40e566#64
  result : b.gpr.get .rbx = x.result

structure Parsed (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop extends Common c x a m b n where
  good : x.memo.toNat ≤ 24
  rip : b.rip = 0x40e593#64
  dst : b.gpr.get .rbx = (parser x).dst
  words : b.gpr.get .r14 = x.words
  len : b.gpr.get .r13 = x.len
  input : b.gpr.get .r12 = x.input
  arena : Read c n (slot x.sp 81) x.arena
  result : Read c n (slot x.sp 82) x.result
  payload : match (header x.data).error x.len with
    | some reason => Header.Rejection c n (parser x) reason
    | none => Read c n (parser x).dst 0xff#8 ∧
        PointsTo c.space c.fp n .read ((parser x).dst.toNat + 4) (header x.data).counts.bytes

def Stop (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents) : Post :=
  fun b n => BadMemo c x a m b n ∨ Parsed c x a m b n

def Correct : Prop :=
  ∀ c x a m, Abi.CorePre c x a m → Run c (Stop c x a m) a m

end X86Verify.Front
