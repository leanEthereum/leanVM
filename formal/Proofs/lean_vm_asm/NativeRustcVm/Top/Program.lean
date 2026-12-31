module

public import NativeVm.Model.Program
public import NativeRustcVm.Transcript.Rep

/-!
# The prepared program in memory

`program.rs`'s `Program { words: &[u64] }` (`#[repr(C)]`, passed by value as the address and the
count) names the caller's prepared words, read in place (`ProgramAt`): the area `leanvm_verify`
checks nonzero and 8-aligned, holding the model's `Program`'s words.
-/

namespace NativeRustcVm.Top

open NativeVm.Model

@[expose] public section

/-- **The prepared program at `q` is `p`**: its words from `q`, which is nonzero and 8-aligned,
fewer than `2^32` of them, not wrapping around the address space. -/
def ProgramAt (d : Mem 64) (q : BitVec 64) (p : Program) : Prop :=
  q ≠ 0 ∧ q.toNat % 8 = 0 ∧ p.words.size < 2 ^ 32 ∧ NoWrap q (8 * p.words.size) ∧
    WordsAt d q p.words.toList

end

end NativeRustcVm.Top
