module

public import NativeRustcArm.WotsLeaf.Frame

/-!
# The leaf region's statement

From `b35` (the 36 chain ends at `F + 832`, the frame as the chains leave it) the machine reaches
the shared epilogue `b33` with the output holding `1`, the 36 digits and the leaf, the hash of
`PK.seed`, the address of type 1 and the ends (`LeafSpec`). `LeafIn`: the state at `b35`;
`LeafOut`: the state at `b33`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

section
variable [Labels]

/-- At `b35`, with the chain ends `E` (the 36 ends, 18 bytes each) at `F + 832`. -/
structure LeafIn (m0 m : MachineData) (E : List UInt8) : Prop where
  len : E.length = 648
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
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 832) E
  rc : BytesAt m.dmem rcAddr rcBytes
  same : SameOutside m0.dmem m.dmem (ChgW m0)
  kept : Kept m0.dmem m.dmem

/-- The leaf: the hash of `PK.seed`, the address of type 1 and the ends. -/
def leafOf (m0 : MachineData) (E : List UInt8) : List UInt8 :=
  Sphincs.th (bytesOf m0.dmem (seedA m0) 18) ((keyOfMem m0.dmem (keyA m0)).adrs 1 0 0) E

/-- At `b35`: what the epilogue needs, and the output holding the tag, the digits and the leaf. -/
structure LeafOut (m0 m : MachineData) (E : List UInt8) : Prop where
  ep : Ep m0 m
  out : BytesAt m.dmem (outA m0) (1 :: (digOf m0 ++ leafOf m0 E))

end

section
variable [Host]

/-- **The leaf region**: from `b35` with the chain ends to `b33`. -/
def LeafSpec : Prop :=
  ∀ {k : Nat}, Placed code k → Callees → ∀ {m0 m : MachineData} {E : List UInt8}, WotsLeafPre m0 →
    LeafIn m0 m E →
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b33Offset) ∧ LeafOut m0 st.data E)
      ⟨m, Host.addrOf (k + b35Offset)⟩

end

end

end NativeRustcArm.WotsLeaf
