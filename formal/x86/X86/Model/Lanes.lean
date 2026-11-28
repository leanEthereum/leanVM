module

public import X86.Spec.Word

/-!
# The model of `lanes::mul`: the Rust, intrinsic by intrinsic

`crates/stable_prover/primitives/src/field/lanes/x86.rs` multiplies in `F128` with SSE intrinsics. Each intrinsic
here is the Kraken helper its instruction's semantics is, so that a function's contract states the Rust's value and
the lane lemmas (`X86.Sym.LaneSimp`) meet the machine's at the instructions.
-/

namespace X86.Model

@[expose] public section

/-- An `__m128i`. -/
abbrev V := BitVec 128

/-- `_mm_clmulepi64_si128::<IMM>`. -/
def clmul (imm : Nat) (a b : V) : V := BitVec.clmulLanes a b (BitVec.ofNat 8 imm)
/-- `_mm_shuffle_epi32::<0x4E>`, the qwords swapped. -/
def shuffle4E (a : V) : V := a.shuffleDwords (BitVec.ofNat 8 0x4E)
/-- `_mm_slli_epi64::<N>`. -/
def slli64 (n : Nat) (a : V) : V := a.mapLanes 64 fun v => if n < 64 then v <<< n else 0#64
/-- `_mm_srli_epi64::<N>`. -/
def srli64 (n : Nat) (a : V) : V := a.mapLanes 64 fun v => if n < 64 then v >>> n else 0#64
/-- `_mm_slli_si128::<8>`. -/
def slli128_8 (a : V) : V := a.shiftBytesLeft 8
/-- `_mm_unpacklo_epi64`, `_mm_unpackhi_epi64`. -/
def unpacklo (a b : V) : V := BitVec.unpackLanes 64 false a b
def unpackhi (a b : V) : V := BitVec.unpackLanes 64 true a b
/-- `_mm_shuffle_epi8(t, m)`. -/
def shuffleEpi8 (t m : V) : V := t.shuffleBytes m

/-- `lanes::mul(a, b)`, `g` the table `G_SPILL`. -/
def mulF128 (g a b : V) : V :=
  let sum := fun x => x ^^^ shuffle4E x
  let p0 := clmul 0x00 a b
  let p1 := clmul 0x11 a b
  let p01 := clmul 0x00 (sum a) (sum b)
  let timesX := slli64 1 p1 ||| slli128_8 (srli64 63 p1)
  let d0 := p0 ^^^ p1
  let d1 := (p01 ^^^ d0) ^^^ timesX
  let lo := unpacklo d0 d1
  let hi := unpackhi d0 d1
  let z := hi ^^^ slli64 1 hi
  let gSpill := shuffleEpi8 g (srli64 60 hi)
  (lo ^^^ z) ^^^ (slli64 3 z ^^^ gSpill)

/-- The 16 bytes at `a` as an element, the low 8 first. -/
def word128 (d : DataMem) (a : BitVec 64) : V := word d (a + BitVec.ofNat 64 8) ++ word d a

/-- The element in a register pair, `hi:lo`. -/
abbrev pair (hi lo : BitVec 64) : V := hi ++ lo

end

end X86.Model
