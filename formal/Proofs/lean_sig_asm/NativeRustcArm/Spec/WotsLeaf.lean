module

public import NativeRustcArm.Spec.Sphincs
public import NativeRustcArm.Spec.Keccak

/-!
# The contract of `lean_sphincs::wots::wots_leaf`

`wots_leaf(out, pk_seed, key, message, c, signature)` (X0, X1, X2, X3, W4, X5): `pk_seed` is 20
bytes, `key` an `OtsKey` struct (`keyOfMem`), `message` 20 bytes, `signature` 40 digests of 20
bytes. It reads the round constants and uses the stack below SP (`wotsLeafStack` bytes, its
callees' included). It writes the 61 bytes at `out`: `[0]` if `Sphincs.wotsLeaf` gives `none`,
else `1`, the 40 digits and the 20-byte leaf. It returns with the callee-saved registers and SP
kept, and changes no byte outside `out` and its stack.
-/

namespace NativeRustcArm

open NativeRustc

@[expose] public section

/-- The stack `wots_leaf` uses: its frame (96 bytes of saved registers and 2240 of locals) and
`keccak256::hash`'s, the deepest callee's. -/
def wotsLeafStack : Nat := 2336 + hashStack

section
variable [Kraken.Labels]

/-- `wots_leaf`'s precondition. -/
def WotsLeafPre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let p := m.regs.X1.toBitVec; let k := m.regs.X2.toBitVec
  let x := m.regs.X3.toBitVec; let s := m.regs.X5.toBitVec
  StackOk m wotsLeafStack ∧ RcAt m wotsLeafStack ∧
    Mapped m.dmem o 61 ∧ NoWrap o 61 ∧ Mapped m.dmem p 20 ∧ NoWrap p 20 ∧
    Mapped m.dmem k 24 ∧ NoWrap k 24 ∧ Mapped m.dmem x 20 ∧ NoWrap x 20 ∧
    Mapped m.dmem s 800 ∧ NoWrap s 800 ∧
    Apart o 61 (stackBelow m wotsLeafStack) wotsLeafStack ∧
    Apart p 20 (stackBelow m wotsLeafStack) wotsLeafStack ∧
    Apart k 24 (stackBelow m wotsLeafStack) wotsLeafStack ∧
    Apart x 20 (stackBelow m wotsLeafStack) wotsLeafStack ∧
    Apart s 800 (stackBelow m wotsLeafStack) wotsLeafStack ∧
    Apart o 61 p 20 ∧ Apart o 61 k 24 ∧ Apart o 61 x 20 ∧ Apart o 61 s 800 ∧
    Apart p 20 k 24 ∧ Apart p 20 x 20 ∧ Apart k 24 x 20 ∧ Apart o 61 rcAddr 192

/-- `wots_leaf`'s postcondition. -/
def WotsLeafPost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  (match Sphincs.wotsLeaf (bytesOf m.dmem m.regs.X1.toBitVec 20) (keyOfMem m.dmem m.regs.X2.toBitVec)
      (bytesOf m.dmem m.regs.X3.toBitVec 20) (UInt32.ofNat m.regs.X4.toNat)
      (digestsOfMem m.dmem m.regs.X5.toBitVec 40) with
    | none => BytesAt m'.dmem o [0]
    | some (x, leaf) => BytesAt m'.dmem o (1 :: (x ++ leaf))) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 61 p ∨
      InRange (stackBelow m wotsLeafStack) wotsLeafStack p) ∧ Saved m m'

end

end

end NativeRustcArm
