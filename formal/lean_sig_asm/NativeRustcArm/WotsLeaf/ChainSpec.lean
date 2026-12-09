module

public import NativeRustcArm.WotsLeaf.Sum
public import NativeRustcArm.WotsLeaf.Frame

/-!
# `wots_leaf`'s chains: the region's statement (AArch64)

From `b6` with chain 0 (`Ready`: the codeword at `F + 432`, the key's cells in the frame) the
machine reaches `b37` with the 72 chain ends `chainEnd` at `F + 1800` (`AtEnds`): **`ChainsSpec`**.
Chain `i` walks `3 - x_i` steps of the inlined hasher from the signature's value.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- Chain `i`'s end: `3 - x_i` steps from the signature's value. -/
def chainEnd (m0 : MachineData) (i : Nat) : List UInt8 :=
  Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i
    ((digOf m0).getD i 0).toNat (3 - ((digOf m0).getD i 0).toNat)
    ((digestsOfMem m0.dmem (sigA m0) 72).getD i [])

/-- The 72 chain ends, concatenated. -/
def chainEnds (m0 : MachineData) : List UInt8 := ((List.range 72).map (chainEnd m0)).flatten

/-- **At `b37`**: what the leaf needs: SP, the seed's pointer, `X26`, `X29`, the output's pointer,
the saved registers and the key's cells in the frame, the codeword at `F + 432`, the chain ends at
`F + 1800`; the bytes changed are the output's and the stack's. -/
structure AtEnds (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x20 : (m.regs.getXReg .X20).toBitVec = seedA m0
  x26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 3184
  x29 : (m.regs.getXReg .X29).toBitVec = frA m0 + BitVec.ofNat 64 3552
  c384 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 384) (wordB (outA m0))
  slots : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  c28 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 28) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c16 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 16) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c12 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 12) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  digits : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 432) (digOf m0)
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1800) (chainEnds m0)
  same : SameOutside m0.dmem m.dmem (ChgW m0)
  kept : Kept m0.dmem m.dmem

end

@[expose] public section

variable [Host]

/-- **The chains' region**: from `b6` (`Ready`) to `b37`. -/
def ChainsSpec : Prop :=
  ∀ (k : Nat) {m0 m : MachineData}, Placed code k → Callees → WotsLeafPre m0 → Ready m0 m →
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = Host.addrOf (k + b37Offset) ∧ AtEnds m0 st.data)
      ⟨m, Host.addrOf (k + b6Offset)⟩

end

end NativeRustcArm.WotsLeaf
