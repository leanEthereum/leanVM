module

public import NativeRustcArm.WotsLeaf.ChainSpec

/-!
# The chains' invariants

`CB`: what every state of the chains' loops keeps (the frame's cells, the codeword, the changes).
`Roam`: the bytes the chains' code writes: the cell at `F + 424`, the bytes `F + 504 .. F + 3552`
and the stack below the frame. `CI` (loop head `b6`, chain `i`), `CT` (chain end at `b5`),
`CS` (a step's head `b8`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The bytes the chains' code writes. -/
def Roam (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (frA m0 + BitVec.ofNat 64 424) 4 p ∨ InRange (frA m0 + BitVec.ofNat 64 504) 3048 p ∨
    InRange (frA m0 - BitVec.ofNat 64 592) 592 p

/-- What the chains' loops keep. -/
structure CB (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x20 : (m.regs.getXReg .X20).toBitVec = seedA m0
  x26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 3184
  x27 : (m.regs.getXReg .X27).toBitVec = BitVec.ofNat 64 136
  x29 : (m.regs.getXReg .X29).toBitVec = frA m0 + BitVec.ofNat 64 3552
  x22 : (m.regs.getXReg .X22).toBitVec = frA m0 + BitVec.ofNat 64 704
  c384 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 384) (wordB (outA m0))
  c392 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 392) (wordB (sigA m0))
  slots : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  c28 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 28) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c16 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 16) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c12 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 12) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  c416 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 416) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c408 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 408) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c400 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 400) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  digits : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 432) (digOf m0)
  same : SameOutside m0.dmem m.dmem (ChgW m0)
  kept : Kept m0.dmem m.dmem

/-- The registers the chains' blocks keep and the loops need. -/
def keptRegs : List XReg := [.X20, .X22, .X26, .X27, .X29]

/-- The chain ends of chains `< i`. -/
def endsBefore (m0 : MachineData) (i : Nat) : List UInt8 := ((List.range i).map (chainEnd m0)).flatten

/-- At the loop head `b6`, chain `i`. -/
structure CI (m0 m : MachineData) (i : Nat) : Prop extends CB m0 m where
  x7 : (m.regs.getXReg .X7).toBitVec = BitVec.ofNat 64 i
  x8 : (m.regs.getXReg .X8).toBitVec = sigA m0
  x10 : (m.regs.getXReg .X10).toBitVec = frA m0 + BitVec.ofNat 64 432
  x12 : (m.regs.getXReg .X12).toBitVec = BitVec.ofNat 64 18
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1800) (endsBefore m0 i)

/-- At `b5`: chain `i` ended with the value `v` at `F + 3128`. -/
structure CT (m0 m : MachineData) (i : Nat) (v : List UInt8) : Prop extends CB m0 m where
  x19 : (m.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 i
  cur : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3128) v
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1800) (endsBefore m0 i)

/-- At a step's head `b8`: chain `i` at position `pos` with the value `v` at `F + 3128`. -/
structure CS (m0 m : MachineData) (i pos : Nat) (v : List UInt8) : Prop extends CB m0 m where
  x19 : (m.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 i
  x28 : (m.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 pos
  c424 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 424) (Sphincs.be32 (UInt32.ofNat i))
  cur : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3128) v
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1800) (endsBefore m0 i)

/-- A range of the frame is among `Roam`. -/
theorem roam_frame {m0 : MachineData} (g : Geo m0) {o n : Nat} (h : 504 ≤ o ∧ o + n ≤ 3552)
    {p : BitVec 64} (hp : InRange (frA m0 + BitVec.ofNat 64 o) n p) : Roam m0 p := by
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  right; left
  exact inRange_sub (by omega) (by omega) ⟨h.1, by omega⟩ hp

/-- The stack below the frame is among `Roam`. -/
theorem roam_below {m0 : MachineData} (g : Geo m0) {k : Nat} (hk : k ≤ 592) {p : BitVec 64}
    (hp : InRange (frA m0 - BitVec.ofNat 64 k) k p) : Roam m0 p := by
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  right; right
  have h1 : (frA m0 - BitVec.ofNat 64 k).toNat = m0.regs.SP.toNat - 3648 - k := by
    rw [toNat_sub_ofNat'' (by omega), hf]
  have h2 : (frA m0 - BitVec.ofNat 64 592).toNat = m0.regs.SP.toNat - 3648 - 592 := by
    rw [toNat_sub_ofNat'' (by omega), hf]
  rw [inRange_iff (by omega), h1] at hp
  rw [inRange_iff (by omega), h2]
  omega

end

end NativeRustcArm.WotsLeaf
