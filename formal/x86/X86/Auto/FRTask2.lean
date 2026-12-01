module

public import X86.Auto.FRTask

/-!
# `fold_reduce` for `find_first`: the grind task's values at a range's entry

`Same2`: the values `GrindTask` reads at a range's entry `m1` are the entry's (`same2`).
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)

@[expose] public section

/-- The values the task reads are the entry's. -/
structure Same2 (m0 : MachineData) (G : BitVec 64) (d : MachineData) (s e : Nat) (m1 : MachineData) : Prop where
  cl : GrindTask.clOf m1 = dataOf d
  nP : GrindTask.nPOf m1 = B0 m0 + BitVec.ofNat 64 16
  bP : GrindTask.bPOf m1 = B0 m0 + BitVec.ofNat 64 32
  r1 : GrindTask.r1Of m1 = B0 m0 + BitVec.ofNat 64 24
  out : GrindTask.outBOf m1 = G
  n : GrindTask.nOf m1 = BitVec.ofNat 64 (nE m0)
  nb : GrindTask.nbOf m1 = BitVec.ofNat 64 (nb m0)
  p1 : GrindTask.p1Of m1 = pE m0
  bc : GrindTask.bcOf m1 = bcE m0
  wP : GrindTask.wPOf m1 = wPE m0
  w : GrindTask.wOf m1 = wE m0
  tpl : GrindTask.tplOf m1 = tplE m0
  lP : GrindTask.lanePOf m1 = lanePE m0
  lane : GrindTask.laneOf m1 = laneE m0
  fP : GrindTask.fromPOf m1 = fromPE m0
  frm : GrindTask.fromOf m1 = fromE m0
  bP' : GrindTask.bitsPOf m1 = bitsPE m0
  bits : GrindTask.bitsOf m1 = bitsE m0
  lanes : lanesAt m1.dmem (tplE m0) = lanesAt m0.dmem (tplE m0)
  s : GrindTask.sOf m1 = s
  e : GrindTask.eOf m1 = e

section
variable [XHostV] [AllocModel] {D : Nat} {m0 m d m1 : MachineData} {G : BitVec 64} {s e : Nat}

theorem sC (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) {o : Nat} (ho : o + 8 ≤ 40) :
    word m1.dmem (GrindTask.clOf m1 + BitVec.ofNat 64 o) = cw d o := by
  have hcl : GrindTask.clOf m1 = dataOf d := hi.data
  obtain ⟨-, fn, -⟩ := frame_at a.hW a.hS.ent (o := 8) (n := 40) (by omega) (by omega)
  have hd : dataOf d = rspOf d + BitVec.ofNat 64 8 := a.hS.data
  rw [hcl]
  refine word_of_agree (a := dataOf d) (n := 40) (o := o) (by rw [hd]; exact fn) ho
    fun q hq => hi.shared q (.inl (.inl hq))

theorem sF (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) {x : BitVec 64 × Nat} (hx : x ∈ frS m0) :
    word m1.dmem x.1 = word d.dmem x.1 := by
  have h8 : 8 ≤ x.2 := by
    simp only [frS, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact Nat.le_refl 8
  exact wd0 (a.hr.nw x (a.mem (mem_rS (List.mem_append_left _ hx)))) h8
    fun q hq => hi.shared q (.inl (.inr ⟨x, a.mem (mem_rS (List.mem_append_left _ hx)), hq⟩))

theorem same2 (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) (hs : s < e) (he : e ≤ nb m0) :
    Same2 m0 G d s e m1 := by
  have hV := a.v
  have hN := nums a.h
  have hc : Chain m0 m1.dmem := chain_of a.h fun x hx q hq =>
    (hi.shared q (.inl (.inr ⟨x, a.mem (List.mem_append_right _ hx), hq⟩))).trans (a.agE hx q hq)
  have f16 : (B0 m0 + BitVec.ofNat 64 16, 8) ∈ frS m0 := List.mem_cons_self
  have f32 : (B0 m0 + BitVec.ofNat 64 32, 8) ∈ frS m0 := List.mem_cons_of_mem _ List.mem_cons_self
  have f24 : (B0 m0 + BitVec.ofNat 64 24, 8) ∈ frS m0 :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnP : GrindTask.nPOf m1 = B0 m0 + BitVec.ofNat 64 16 := (sC a hi (o := 8) (by omega)).trans hV.nP
  have hbP : GrindTask.bPOf m1 = B0 m0 + BitVec.ofNat 64 32 := (sC a hi (o := 16) (by omega)).trans hV.bP
  have hr1 : GrindTask.r1Of m1 = B0 m0 + BitVec.ofNat 64 24 := (sC a hi (o := 24) (by omega)).trans hV.r1
  have hp1 : GrindTask.p1Of m1 = pE m0 := by
    unfold GrindTask.p1Of; rw [hr1]; exact (sF a hi f24).trans ((a.fr (x := (B0 m0 + BitVec.ofNat 64 24, 8))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (Nat.le_refl 8)).trans a.hL.w24)
  have hbc : GrindTask.bcOf m1 = bcE m0 := by unfold GrindTask.bcOf; rw [hp1]; exact hc.bc
  have hwP : GrindTask.wPOf m1 = wPE m0 := by unfold GrindTask.wPOf; rw [hp1]; exact hc.wP
  have hlP : GrindTask.lanePOf m1 = lanePE m0 := by unfold GrindTask.lanePOf; rw [hbc]; exact hc.lP
  have hfP : GrindTask.fromPOf m1 = fromPE m0 := by unfold GrindTask.fromPOf; rw [hbc]; exact hc.fP
  have hbP' : GrindTask.bitsPOf m1 = bitsPE m0 := by unfold GrindTask.bitsPOf; rw [hbc]; exact hc.bP
  have hn64 := hN.n64
  have hnb := hN.nb128
  exact ⟨hi.data, hnP, hbP, hr1, (sC a hi (o := 32) (by omega)).trans hV.out,
    by unfold GrindTask.nOf; rw [hnP]; exact (sF a hi f16).trans hV.w16,
    by unfold GrindTask.nbOf; rw [hbP]; exact (sF a hi f32).trans hV.w32, hp1, hbc, hwP,
    by unfold GrindTask.wOf; rw [hwP]; exact hc.w, by unfold GrindTask.tplOf; rw [hbc]; exact hc.tpl, hlP,
    by unfold GrindTask.laneOf; rw [hlP]; exact hc.lane, hfP, by unfold GrindTask.fromOf; rw [hfP]; exact hc.frm, hbP',
    by unfold GrindTask.bitsOf bitsE; rw [hbP']; exact congrArg BitVec.toNat hc.bits, hc.lanes,
    (congrArg BitVec.toNat hi.start).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))),
    (congrArg BitVec.toNat hi.stop).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))⟩

end

end

end X86.Auto.FR
