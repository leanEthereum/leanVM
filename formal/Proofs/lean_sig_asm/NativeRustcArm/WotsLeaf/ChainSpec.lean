module

public import NativeRustcArm.WotsLeaf.Sum
public import NativeRustcArm.WotsLeaf.Frame

/-!
# `wots_leaf`'s chains: the region's statement (AArch64)

From `b4` with chain 0 (`Ready`: the codeword at `F + 144`, the key's cells in the frame) the
machine reaches `b35` with the 40 chain ends `chainEnd` at `F + 984` (`AtEnds`): **`ChainsSpec`**.
Chain `i` walks `15 - x_i` steps of the inlined hasher from the signature's value.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- Chain `i`'s end: `15 - x_i` steps from the signature's value. -/
def chainEnd (m0 : MachineData) (i : Nat) : List UInt8 :=
  Sphincs.chain (bytesOf m0.dmem (seedA m0) 20) (keyOfMem m0.dmem (keyA m0)) i
    ((digOf m0).getD i 0).toNat (15 - ((digOf m0).getD i 0).toNat)
    ((digestsOfMem m0.dmem (sigA m0) 40).getD i [])

/-- The 40 chain ends, concatenated. -/
def chainEnds (m0 : MachineData) : List UInt8 := ((List.range 40).map (chainEnd m0)).flatten

/-- **At `b35`**: what the leaf needs: SP, `X26`, the seed's pointer in `X20`, the output's pointer,
the saved registers and the key's cells in the frame, the codeword at `F + 144`, the chain ends at
`F + 984`; the bytes changed are the output's and the stack's. -/
structure AtEnds (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x20 : (m.regs.getXReg .X20).toBitVec = seedA m0
  x26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 1872
  c96 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 96) (wordB (outA m0))
  slots : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  c12 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 12) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c0 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 0) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c8 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 8) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  digits : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 144) (digOf m0)
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 984) (chainEnds m0)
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
