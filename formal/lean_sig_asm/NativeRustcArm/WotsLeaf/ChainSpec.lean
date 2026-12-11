module

public import NativeRustcArm.WotsLeaf.Sum
public import NativeRustcArm.WotsLeaf.Frame

/-!
# `wots_leaf`'s chains: the region's statement (AArch64)

From `b4` with chain 0 (`Ready`: the codeword at `F + 148`, the key's cells in the frame) the
machine reaches `b35` with the 36 chain ends `chainEnd` at `F + 832` (`AtEnds`): **`ChainsSpec`**.
Chain `i` walks `15 - x_i` steps of the inlined hasher from the signature's value.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- Chain `i`'s end: `15 - x_i` steps from the signature's value. -/
def chainEnd (m0 : MachineData) (i : Nat) : List UInt8 :=
  Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i
    ((digOf m0).getD i 0).toNat (15 - ((digOf m0).getD i 0).toNat)
    ((digestsOfMem m0.dmem (sigA m0) 36).getD i [])

/-- The 36 chain ends, concatenated. -/
def chainEnds (m0 : MachineData) : List UInt8 := ((List.range 36).map (chainEnd m0)).flatten

/-- **At `b35`**: what the leaf needs: SP, `X26`, `X28`, the output's and the seed's pointers, the
saved registers and the key's cells in the frame, the codeword at `F + 148`, the chain ends at
`F + 832`; the bytes changed are the output's and the stack's. -/
structure AtEnds (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 832
  x28 : (m.regs.getXReg .X28).toBitVec = frA m0 + BitVec.ofNat 64 1568
  c80 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 80) (wordB (outA m0))
  c136 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 136) (wordB (seedA m0))
  slots : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  c20 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 20) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c8 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 8) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c16 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 16) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  digits : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 148) (digOf m0)
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 832) (chainEnds m0)
  same : SameOutside m0.dmem m.dmem (ChgW m0)
  kept : Kept m0.dmem m.dmem

end

@[expose] public section

variable [Host]

/-- **The chains' region**: from `b4` (`Ready`) to `b35`. -/
def ChainsSpec : Prop :=
  ∀ (k : Nat) {m0 m : MachineData}, Placed code k → Callees → WotsLeafPre m0 → Ready m0 m →
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = Host.addrOf (k + b35Offset) ∧ AtEnds m0 st.data)
      ⟨m, Host.addrOf (k + b4Offset)⟩

end

end NativeRustcArm.WotsLeaf
