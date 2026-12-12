module

public import Mathlib.Data.UInt

/-!
# The caller's memory: words, areas and the context

Word addresses (`wd`), an area that does not wrap (`Fits`), two areas apart (`Disj`), and the
words of the context `leanvm_verify` reads (`lib.rs`): the proof's address and byte count, the
prepared program's address and word count, the public input, the working area's address and word
count.
-/

@[expose] public section

namespace NativeVm.Transcript

/-! ## Words -/

/-- The address of word `k` of the area at `b`. -/
def wd (b : UInt64) (k : Nat) : UInt64 := b + (8 * k).toUInt64

/-- The area of `n` words at `b` does not wrap around the address space. -/
def Fits (b : UInt64) (n : Nat) : Prop := b.toNat + 8 * n ≤ 2 ^ 64

/-- The areas of `n` words at `a` and `m` words at `b` do not overlap. -/
def Disj (a : UInt64) (n : Nat) (b : UInt64) (m : Nat) : Prop :=
  a.toNat + 8 * n ≤ b.toNat ∨ b.toNat + 8 * m ≤ a.toNat

/-! ## The context's words -/

/-- The proof's address. -/
def ctxProof : Nat := 0
/-- The proof's byte count `L`. -/
def ctxProofLen : Nat := 1
/-- The prepared program's address. -/
def ctxProgram : Nat := 2
/-- The prepared program's word count. -/
def ctxProgramLen : Nat := 3
/-- The public input's digest, four words. -/
def ctxPublic : Nat := 4
/-- The working area's address. -/
def ctxWork : Nat := 8
/-- The working area's word count. -/
def ctxWorkLen : Nat := 9

end NativeVm.Transcript
