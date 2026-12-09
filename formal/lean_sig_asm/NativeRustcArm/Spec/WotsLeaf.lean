module

public import NativeRustcArm.Spec.Sphincs
public import NativeRustcArm.Spec.Keccak

/-!
# The contract of `lean_sphincs::wots::wots_leaf`

`wots_leaf(out, pk_seed, key, message, c, signature)` (X0, X1, X2, X3, W4, X5): `pk_seed` is 18
bytes, `key` an `OtsKey` struct (`keyOfMem`), `message` 18 bytes, `signature` 72 digests of 18
bytes. It reads the round constants and uses the stack below SP (`wotsLeafStack` bytes, its
callees' included). It writes the 91 bytes at `out`: `[0]` if `Sphincs.wotsLeaf` gives `none`,
else `1`, the 72 digits and the 18-byte leaf. It returns with the callee-saved registers and SP
kept, and changes no byte outside `out` and its stack.
-/

namespace NativeRustcArm

open NativeRustc

@[expose] public section

/-- The stack `wots_leaf` uses: its frame (96 bytes of saved registers and 3552 of locals) and
`keccak256::hash`'s, the deepest callee's. -/
def wotsLeafStack : Nat := 3648 + hashStack

section
variable [Labels]

/-- `wots_leaf`'s precondition. -/
def WotsLeafPre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let p := m.regs.X1.toBitVec; let k := m.regs.X2.toBitVec
  let x := m.regs.X3.toBitVec; let s := m.regs.X5.toBitVec
  StackOk m wotsLeafStack ∧ RcAt m wotsLeafStack ∧
    Mapped m.dmem o 91 ∧ NoWrap o 91 ∧ Mapped m.dmem p 18 ∧ NoWrap p 18 ∧
    Mapped m.dmem k 24 ∧ NoWrap k 24 ∧ Mapped m.dmem x 18 ∧ NoWrap x 18 ∧
    Mapped m.dmem s 1296 ∧ NoWrap s 1296 ∧
    Apart o 91 (stackBelow m wotsLeafStack) wotsLeafStack ∧
    Apart p 18 (stackBelow m wotsLeafStack) wotsLeafStack ∧
    Apart k 24 (stackBelow m wotsLeafStack) wotsLeafStack ∧
    Apart x 18 (stackBelow m wotsLeafStack) wotsLeafStack ∧
    Apart s 1296 (stackBelow m wotsLeafStack) wotsLeafStack ∧
    Apart o 91 p 18 ∧ Apart o 91 k 24 ∧ Apart o 91 x 18 ∧ Apart o 91 s 1296 ∧
    Apart p 18 k 24 ∧ Apart p 18 x 18 ∧ Apart k 24 x 18 ∧ Apart o 91 rcAddr 192

/-- `wots_leaf`'s postcondition. -/
def WotsLeafPost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  (match Sphincs.wotsLeaf (bytesOf m.dmem m.regs.X1.toBitVec 18) (keyOfMem m.dmem m.regs.X2.toBitVec)
      (bytesOf m.dmem m.regs.X3.toBitVec 18) (UInt32.ofNat m.regs.X4.toNat)
      (digestsOfMem m.dmem m.regs.X5.toBitVec 72) with
    | none => BytesAt m'.dmem o [0]
    | some (x, leaf) => BytesAt m'.dmem o (1 :: (x ++ leaf))) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 91 p ∨
      InRange (stackBelow m wotsLeafStack) wotsLeafStack p) ∧ Saved m m'

end

end

end NativeRustcArm
