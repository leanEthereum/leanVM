module

public import NativeRustcX64.Spec.Sphincs
public import NativeRustcX64.Spec.Keccak

/-!
# The contract of `lean_sphincs::wots::wots_leaf`

`wots_leaf(pk_seed, key, message, c, signature)`, with the sret pointer in RDI, `pk_seed` (20 bytes)
in RSI, the `OtsKey` (24 bytes) in RDX, the message (20 bytes) in RCX, the counter in R8D and the
40 signature digests (800 bytes) in R9: the 61 bytes at RDI become `Sphincs.wotsLeaf` of the
inputs, a tag byte 0, or 1 followed by the 40 digits and the leaf. Every other byte changes only
in the function's stack (`wotsLeafStack`, its pushes, its frame and the deepest callee's return
address and stack), and the callee-saved registers are kept. The inputs are read only; the seed, key and message are apart from each other, the
output and the stack.
-/

namespace NativeRustcX64

open NativeRustc

@[expose] public section

/-- The stack `wots_leaf` uses: 6 pushes, a 2360-byte frame, then `Hasher::finalize`'s return address
and stack (the deepest callee; `keccak256::hash`, `Hasher::update` and `keccak_f` need less). -/
def wotsLeafStack : Nat := 48 + 2360 + 8 + finalizeStack

section
variable [Kraken.Labels]

/-- `wots_leaf`'s precondition. -/
def WotsLeafPre (m : MachineData) : Prop :=
  let o := reg m .rdi; let s := reg m .rsi; let k := reg m .rdx; let g := reg m .rcx
  let sg := reg m .r9
  StackOk m wotsLeafStack ∧ RcAt m wotsLeafStack ∧
    Mapped m.dmem o 61 ∧ NoWrap o 61 ∧ Mapped m.dmem s 20 ∧ NoWrap s 20 ∧
    Mapped m.dmem k 24 ∧ NoWrap k 24 ∧ Mapped m.dmem g 20 ∧ NoWrap g 20 ∧
    Mapped m.dmem sg 800 ∧ NoWrap sg 800 ∧
    Apart o 61 (stackBelow m wotsLeafStack) (wotsLeafStack + 8) ∧
    Apart s 20 (stackBelow m wotsLeafStack) (wotsLeafStack + 8) ∧
    Apart k 24 (stackBelow m wotsLeafStack) (wotsLeafStack + 8) ∧
    Apart g 20 (stackBelow m wotsLeafStack) (wotsLeafStack + 8) ∧
    Apart sg 800 (stackBelow m wotsLeafStack) (wotsLeafStack + 8) ∧
    Apart o 61 s 20 ∧ Apart o 61 k 24 ∧ Apart o 61 g 20 ∧ Apart o 61 sg 800 ∧
    Apart s 20 k 24 ∧ Apart s 20 g 20 ∧ Apart k 24 g 20 ∧
    GotAt m wotsLeafStack [(o, 61), (s, 20), (k, 24), (g, 20), (sg, 800)] ["memcpy", "memset"]

/-- `wots_leaf`'s postcondition. -/
def WotsLeafPost (m m' : MachineData) : Prop :=
  let o := reg m .rdi
  let seed := bytesOf m.dmem (reg m .rsi) 20
  let key := keyOfMem m.dmem (reg m .rdx)
  let msg := bytesOf m.dmem (reg m .rcx) 20
  let c := UInt32.ofNat (reg m .r8).toNat
  let sig := digestsOfMem m.dmem (reg m .r9) 40
  (match Sphincs.wotsLeaf seed key msg c sig with
    | none => BytesAt m'.dmem o [0]
    | some (x, leaf) => BytesAt m'.dmem o (1 :: (x ++ leaf))) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 61 p ∨
      InRange (stackBelow m wotsLeafStack) wotsLeafStack p) ∧ Saved m m'

end

end

end NativeRustcX64
