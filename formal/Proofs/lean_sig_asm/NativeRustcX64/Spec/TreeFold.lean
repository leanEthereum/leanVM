module

public import NativeRustcX64.Spec.Sphincs
public import NativeRustcX64.Spec.Keccak

/-!
# The contract of `tree_fold`

`tree_fold(out, pk_seed, key, leaf, path, n)` (RDI, RSI, RDX, RCX, R8, R9; `leaf` by pointer): the
20 bytes at `out` become `Sphincs.treeFold` of the 20-byte `PK.seed` at `pk_seed`, the `OtsKey`
struct at `key`, the 20-byte leaf and the `n` digests of 20 bytes at `path`, with `1 ≤ n ≤ 20` (the
loop tests its counter at its end). It reads the round constants and the GOT slots of `memcpy` and
`memset` through its callees, uses the stack below RSP (`treeFoldStack` bytes: its pushes, its
frame, then `Hasher::finalize`'s return address and stack) and changes no byte outside `out` and
that stack. The leaf is read before `out` is written.
-/

namespace NativeRustcX64

open NativeRustc

@[expose] public section

/-- The stack `tree_fold` uses: 6 pushes, a 536-byte frame, then `Hasher::finalize`'s return
address and stack (`Hasher::update`, `memset` and `memcpy` use less). -/
def treeFoldStack : Nat := 48 + 536 + 8 + finalizeStack

section
variable [Kraken.Labels]

/-- `tree_fold`'s precondition. -/
def TreeFoldPre (m : MachineData) : Prop :=
  let o := reg m .rdi; let s := reg m .rsi; let k := reg m .rdx; let l := reg m .rcx
  let p := reg m .r8; let n := (reg m .r9).toNat
  1 ≤ n ∧ n ≤ 20 ∧ StackOk m treeFoldStack ∧ RcAt m treeFoldStack ∧
    Mapped m.dmem o 20 ∧ NoWrap o 20 ∧ Mapped m.dmem s 20 ∧ NoWrap s 20 ∧
    Mapped m.dmem k 24 ∧ NoWrap k 24 ∧ Mapped m.dmem l 20 ∧ NoWrap l 20 ∧
    Mapped m.dmem p (20 * n) ∧ NoWrap p (20 * n) ∧
    Apart o 20 s 20 ∧ Apart o 20 k 24 ∧ Apart o 20 p (20 * n) ∧
    Apart o 20 (stackBelow m treeFoldStack) (treeFoldStack + 8) ∧
    Apart s 20 (stackBelow m treeFoldStack) (treeFoldStack + 8) ∧
    Apart k 24 (stackBelow m treeFoldStack) (treeFoldStack + 8) ∧
    Apart l 20 (stackBelow m treeFoldStack) (treeFoldStack + 8) ∧
    Apart p (20 * n) (stackBelow m treeFoldStack) (treeFoldStack + 8) ∧
    GotAt m treeFoldStack [(o, 20)] ["memcpy", "memset"]

/-- `tree_fold`'s postcondition. -/
def TreeFoldPost (m m' : MachineData) : Prop :=
  let o := reg m .rdi; let s := reg m .rsi; let k := reg m .rdx; let l := reg m .rcx
  let p := reg m .r8; let n := (reg m .r9).toNat
  BytesAt m'.dmem o (Sphincs.treeFold (bytesOf m.dmem s 20) (keyOfMem m.dmem k) (bytesOf m.dmem l 20)
      (digestsOfMem m.dmem p n)) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 20 q ∨ InRange (stackBelow m treeFoldStack)
      treeFoldStack q) ∧ Saved m m'

end

end

end NativeRustcX64
