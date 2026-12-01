module

public import X86.Auto.FRFam3
import all Kraken.Mem

/-!
# `fold_reduce` for `find_first`: the closure at `dispatch`'s entry

The closure's words at `d` (`cw`) are the frame's slots' addresses and the buffer (`V`), so the chain of the captures
over `d` is the entry's (`chain_of`).
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

theorem word_shift {d d' : DataMem} {a a' : BitVec 64}
    (h : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : word d' a' = word d a := by
  unfold word Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]

/-- What `dispatch`'s entry knows of the closure: the slots' addresses, the buffer, the captures' chain. -/
structure V (m0 : MachineData) (G : BitVec 64) (d : MachineData) : Prop where
  nP : nPQ d = B0 m0 + BitVec.ofNat 64 16
  bP : bPQ d = B0 m0 + BitVec.ofNat 64 32
  r1 : r1Q d = B0 m0 + BitVec.ofNat 64 24
  out : outQ d = G
  p1 : p1Q d = pE m0
  bc : bcQ d = bcE m0
  wP : wPQ d = wPE m0
  tpl : tplQ d = tplE m0
  lP : lanePQ d = lanePE m0
  fP : fromPQ d = fromPE m0
  bP' : bitsPQ d = bitsPE m0
  n : nOf d = nb m0
  w16 : word d.dmem (B0 m0 + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nE m0)
  w32 : word d.dmem (B0 m0 + BitVec.ofNat 64 32) = BitVec.ofNat 64 (nb m0)

section
variable [XHostV] [AllocModel] {D : Nat} {m0 m d : MachineData} {G : BitVec 64}

/-- The closure's words at `d` are its source's at `m`. -/
theorem AtD.cw (a : AtD D m0 m d G) {o : Nat} (ho : o + 8 ≤ 32) :
    cw d o = word m.dmem (B0 m0 + BitVec.ofNat 64 (64 + o)) := by
  have e : B0 m0 + BitVec.ofNat 64 (64 + o) = reg m .rdx + BitVec.ofNat 64 o := by
    rw [a.hL.rdx, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  exact word_shift fun i hi => by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact a.hS.clo (o + i) (by show o + i < 32; omega)

theorem AtD.fr (a : AtD D m0 m d G) {x : BitVec 64 × Nat} (hx : x ∈ frR m0) (ho : 8 ≤ x.2) :
    word d.dmem x.1 = word m.dmem x.1 :=
  wd0 (a.hr.nw x (a.mem (List.mem_append_left _ hx))) ho (a.agD (List.mem_append_left _ hx))

theorem AtD.v (a : AtD D m0 m d G) : V m0 G d := by
  have hc : Chain m0 d.dmem := chain_of a.h fun x hx => a.agE hx
  have hN := nums a.h
  have f16 : (B0 m0 + BitVec.ofNat 64 16, 8) ∈ frR m0 := by simp [frR]
  have f32 : (B0 m0 + BitVec.ofNat 64 32, 8) ∈ frR m0 := by simp [frR]
  have f24 : (B0 m0 + BitVec.ofNat 64 24, 8) ∈ frR m0 := by simp [frR]
  have hnP : nPQ d = B0 m0 + BitVec.ofNat 64 16 := (a.cw (o := 8) (by omega)).trans a.hL.c8
  have hbP : bPQ d = B0 m0 + BitVec.ofNat 64 32 := (a.cw (o := 16) (by omega)).trans a.hL.c16
  have hr1 : r1Q d = B0 m0 + BitVec.ofNat 64 24 := (a.cw (o := 24) (by omega)).trans a.hL.c24
  have hp1 : p1Q d = pE m0 := by
    unfold p1Q; rw [hr1]; exact (a.fr f24 (Nat.le_refl 8)).trans a.hL.w24
  have hbc : bcQ d = bcE m0 := by unfold bcQ; rw [hp1]; exact hc.bc
  exact ⟨hnP, hbP, hr1, a.hS.buf, hp1, hbc, by unfold wPQ; rw [hp1]; exact hc.wP,
    by unfold tplQ; rw [hbc]; exact hc.tpl, by unfold lanePQ; rw [hbc]; exact hc.lP,
    by unfold fromPQ; rw [hbc]; exact hc.fP, by unfold bitsPQ; rw [hbc]; exact hc.bP,
    a.hS.n.trans (a.hL.nInEq hN), (a.fr f16 (Nat.le_refl 8)).trans a.hL.w16,
    (a.fr f32 (Nat.le_refl 8)).trans a.hL.w32⟩

end

end

end X86.Auto.FR
