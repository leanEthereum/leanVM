module

public import NativeRustcX64.Spec.Sphincs
public import NativeRustcX64.Spec.Keccak

/-!
# The contract of `lean_sphincs::wots::wots_leaf`

`wots_leaf(pk_seed, key, message, c, signature)`, with the sret pointer in RDI, `pk_seed` (18 bytes)
in RSI, the `OtsKey` (24 bytes) in RDX, the message (18 bytes) in RCX, the counter in R8D and the
72 signature digests (1296 bytes) in R9: the 91 bytes at RDI become `Sphincs.wotsLeaf` of the
inputs, a tag byte 0, or 1 followed by the 72 digits and the leaf. Every other byte changes only
in the function's stack (`wotsLeafStack`, its pushes, its frame and the deepest callee's return
address and stack), and the callee-saved registers are kept. The inputs are read only; the seed, key and message are apart from each other, the
output and the stack.
-/

namespace NativeRustcX64

open NativeRustc

@[expose] public section

/-- The stack `wots_leaf` uses: 6 pushes, a 3640-byte frame, then `Hasher::finalize`'s return address
and stack (the deepest callee; `keccak256::hash`, `Hasher::update` and `keccak_f` need less). -/
def wotsLeafStack : Nat := 48 + 3640 + 8 + finalizeStack

section
variable [Labels]

/-- `wots_leaf`'s precondition. -/
def WotsLeafPre (m : MachineData) : Prop :=
  let o := reg m .rdi; let s := reg m .rsi; let k := reg m .rdx; let g := reg m .rcx
  let sg := reg m .r9
  StackOk m wotsLeafStack ∧ RcAt m wotsLeafStack ∧
    Mapped m.dmem o 91 ∧ NoWrap o 91 ∧ Mapped m.dmem s 18 ∧ NoWrap s 18 ∧
    Mapped m.dmem k 24 ∧ NoWrap k 24 ∧ Mapped m.dmem g 18 ∧ NoWrap g 18 ∧
    Mapped m.dmem sg 1296 ∧ NoWrap sg 1296 ∧
    Apart o 91 (stackBelow m wotsLeafStack) (wotsLeafStack + 8) ∧
    Apart s 18 (stackBelow m wotsLeafStack) (wotsLeafStack + 8) ∧
    Apart k 24 (stackBelow m wotsLeafStack) (wotsLeafStack + 8) ∧
    Apart g 18 (stackBelow m wotsLeafStack) (wotsLeafStack + 8) ∧
    Apart sg 1296 (stackBelow m wotsLeafStack) (wotsLeafStack + 8) ∧
    Apart o 91 s 18 ∧ Apart o 91 k 24 ∧ Apart o 91 g 18 ∧ Apart o 91 sg 1296 ∧
    Apart s 18 k 24 ∧ Apart s 18 g 18 ∧ Apart k 24 g 18 ∧
    GotAt m wotsLeafStack [(o, 91), (s, 18), (k, 24), (g, 18), (sg, 1296)] ["memcpy", "memset"]

/-- `wots_leaf`'s postcondition. -/
def WotsLeafPost (m m' : MachineData) : Prop :=
  let o := reg m .rdi
  let seed := bytesOf m.dmem (reg m .rsi) 18
  let key := keyOfMem m.dmem (reg m .rdx)
  let msg := bytesOf m.dmem (reg m .rcx) 18
  let c := UInt32.ofNat (reg m .r8).toNat
  let sig := digestsOfMem m.dmem (reg m .r9) 72
  (match Sphincs.wotsLeaf seed key msg c sig with
    | none => BytesAt m'.dmem o [0]
    | some (x, leaf) => BytesAt m'.dmem o (1 :: (x ++ leaf))) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 91 p ∨
      InRange (stackBelow m wotsLeafStack) wotsLeafStack p) ∧ Saved m m'

end

end

end NativeRustcX64
