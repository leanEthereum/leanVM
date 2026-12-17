module

public import NativeRustcArm.WotsLeaf.ChainSpec

/-!
# The chains' invariants

`CB`: what every state of the chains' loops keeps (the frame's cells, the codeword, the changes).
`Roam`: the bytes the chains' code writes: the big-endian index at `F + 136`, the hasher's area
`F + 184 .. F + 528`, the chain ends `F + 984 .. F + 1784`, the cells `F + 1816 .. F + 2232` and the
stack below the frame. `CI` (loop head `b4`, chain `i`), `CH` (after the head, `b5`), `CT` (chain
end at `b3`), `CS` (a step's head `b6`). The chain's index is in `X19`, the position in `X28`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The bytes the chains' code writes. -/
def Roam (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (frA m0 + BitVec.ofNat 64 136) 4 p ∨
    InRange (frA m0 + BitVec.ofNat 64 184) 344 p ∨ InRange (frA m0 + BitVec.ofNat 64 984) 800 p ∨
    InRange (frA m0 + BitVec.ofNat 64 1816) 416 p ∨ InRange (frA m0 - BitVec.ofNat 64 592) 592 p

/-- What the chains' loops keep. -/
structure CB (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x20 : (m.regs.getXReg .X20).toBitVec = seedA m0
  x22 : (m.regs.getXReg .X22).toBitVec = frA m0 + BitVec.ofNat 64 384
  x26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 1872
  x27 : (m.regs.getXReg .X27).toBitVec = BitVec.ofNat 64 136
  x29 : (m.regs.getXReg .X29).toBitVec = frA m0 + BitVec.ofNat 64 2240
  c96 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 96) (wordB (outA m0))
  c104 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 104) (wordB (sigA m0))
  slots : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  c12 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 12) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c0 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 0) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c8 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 8) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  c132 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 132) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c120 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 120) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c116 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 116) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  digits : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 144) (digOf m0)
  same : SameOutside m0.dmem m.dmem (ChgW m0)
  kept : Kept m0.dmem m.dmem

/-- The registers the chains' blocks keep and the loops need. -/
def keptRegs : List XReg := [.X20, .X22, .X26, .X27, .X29]

/-- The chain ends of chains `< i`. -/
def endsBefore (m0 : MachineData) (i : Nat) : List UInt8 := ((List.range i).map (chainEnd m0)).flatten

/-- At the loop head `b4`, chain `i`. -/
structure CI (m0 m : MachineData) (i : Nat) : Prop extends CB m0 m where
  x8 : (m.regs.getXReg .X8).toBitVec = sigA m0
  x10 : (m.regs.getXReg .X10).toBitVec = frA m0 + BitVec.ofNat 64 144
  x12 : (m.regs.getXReg .X12).toBitVec = BitVec.ofNat 64 i
  x13 : (m.regs.getXReg .X13).toBitVec = BitVec.ofNat 64 20
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 984) (endsBefore m0 i)

/-- At `b3`: chain `i` ended with the value `v` at `F + 1816`. -/
structure CT (m0 m : MachineData) (i : Nat) (v : List UInt8) : Prop extends CB m0 m where
  x19 : (m.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 i
  cur : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1816) v
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 984) (endsBefore m0 i)

/-- At `b5`: chain `i` at position `pos`, the value `v` at `F + 1816`. -/
structure CH (m0 m : MachineData) (i pos : Nat) (v : List UInt8) : Prop extends CB m0 m where
  x28 : (m.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 pos
  x19 : (m.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 i
  cur : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1816) v
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 984) (endsBefore m0 i)

/-- At a step's head `b6`: chain `i` at position `pos` with the value `v` at `F + 1816`. -/
structure CS (m0 m : MachineData) (i pos : Nat) (v : List UInt8) : Prop extends CB m0 m where
  x28 : (m.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 pos
  x19 : (m.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 i
  c136 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 136) (Sphincs.be32 (UInt32.ofNat i))
  cur : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1816) v
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 984) (endsBefore m0 i)

/-- A range of the frame inside the hasher's area, the chain ends or the step's cells is among `Roam`. -/
theorem roam_frame {m0 : MachineData} (g : Geo m0) {o n : Nat}
    (h : (184 ≤ o ∧ o + n ≤ 528) ∨ (984 ≤ o ∧ o + n ≤ 1784) ∨ (1816 ≤ o ∧ o + n ≤ 2232))
    {p : BitVec 64} (hp : InRange (frA m0 + BitVec.ofNat 64 o) n p) : Roam m0 p := by
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  rcases h with h | h | h
  · right; left
    exact inRange_sub (by omega) (by omega) ⟨h.1, by omega⟩ hp
  · right; right; left
    exact inRange_sub (by omega) (by omega) ⟨h.1, by omega⟩ hp
  · right; right; right; left
    exact inRange_sub (by omega) (by omega) ⟨h.1, by omega⟩ hp

/-- The stack below the frame is among `Roam`. -/
theorem roam_below {m0 : MachineData} (g : Geo m0) {k : Nat} (hk : k ≤ 592) {p : BitVec 64}
    (hp : InRange (frA m0 - BitVec.ofNat 64 k) k p) : Roam m0 p := by
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  right; right; right; right
  have h1 : (frA m0 - BitVec.ofNat 64 k).toNat = m0.regs.SP.toNat - 2336 - k := by
    rw [toNat_sub_ofNat'' (by omega), hf]
  have h2 : (frA m0 - BitVec.ofNat 64 592).toNat = m0.regs.SP.toNat - 2336 - 592 := by
    rw [toNat_sub_ofNat'' (by omega), hf]
  rw [inRange_iff (by omega), h1] at hp
  rw [inRange_iff (by omega), h2]
  omega

end

end NativeRustcArm.WotsLeaf
