module

public import NativeRustcArm.Spec.Sphincs
public import NativeRustcArm.Spec.Keccak

/-!
# The contract of `tree_fold`

`tree_fold(out, pk_seed, key, leaf, path, n)` (X0 to X5; `leaf` by pointer): the 20 bytes at `out`
become `Sphincs.treeFold` of the 20-byte `PK.seed` at `pk_seed`, the `OtsKey` struct at `key`, the
20-byte leaf and the `n` digests of 20 bytes at `path`, with `1 ≤ n ≤ 20` (the loop tests its
counter at its end). It reads the round constants through its callees, uses the stack below SP
(`treeFoldStack` bytes: its frame, then `Hasher::finalize`'s stack) and changes no byte outside
`out` and that stack. The leaf is read before `out` is written, so `out` may be the leaf's
buffer. The leaf and the key are apart (the function's blocks see them as separate regions).
-/

namespace NativeRustcArm

open NativeRustc

@[expose] public section

/-- The stack `tree_fold` uses: 96 bytes of saved registers, a 528-byte frame, then
`Hasher::finalize`'s stack (`Hasher::update`, `memset` and `memcpy` use less). -/
def treeFoldStack : Nat := 96 + 528 + finalizeStack

section
variable [Kraken.Labels]

/-- `tree_fold`'s precondition. -/
def TreeFoldPre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let s := m.regs.X1.toBitVec; let k := m.regs.X2.toBitVec
  let l := m.regs.X3.toBitVec; let p := m.regs.X4.toBitVec; let n := m.regs.X5.toNat
  1 ≤ n ∧ n ≤ 20 ∧ StackOk m treeFoldStack ∧ RcAt m treeFoldStack ∧
    Mapped m.dmem o 20 ∧ NoWrap o 20 ∧ Mapped m.dmem s 20 ∧ NoWrap s 20 ∧
    Mapped m.dmem k 24 ∧ NoWrap k 24 ∧ Mapped m.dmem l 20 ∧ NoWrap l 20 ∧
    Mapped m.dmem p (20 * n) ∧ NoWrap p (20 * n) ∧
    Apart o 20 s 20 ∧ Apart o 20 k 24 ∧ Apart o 20 p (20 * n) ∧
    Apart o 20 (stackBelow m treeFoldStack) treeFoldStack ∧
    Apart s 20 (stackBelow m treeFoldStack) treeFoldStack ∧
    Apart k 24 (stackBelow m treeFoldStack) treeFoldStack ∧
    Apart l 20 (stackBelow m treeFoldStack) treeFoldStack ∧
    Apart p (20 * n) (stackBelow m treeFoldStack) treeFoldStack ∧ Apart l 20 k 24

/-- `tree_fold`'s postcondition. -/
def TreeFoldPost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let s := m.regs.X1.toBitVec; let k := m.regs.X2.toBitVec
  let l := m.regs.X3.toBitVec; let p := m.regs.X4.toBitVec; let n := m.regs.X5.toNat
  BytesAt m'.dmem o (Sphincs.treeFold (bytesOf m.dmem s 20) (keyOfMem m.dmem k) (bytesOf m.dmem l 20)
      (digestsOfMem m.dmem p n)) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 20 q ∨ InRange (stackBelow m treeFoldStack)
      treeFoldStack q) ∧ Saved m m'

end

end

end NativeRustcArm
