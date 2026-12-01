module

public import X86.Auto.RoundInv
public import X86.Auto.ViewMatch
public meta import X86.Auto.ViewMatch

/-!
# `Sumcheck::round`: the entry as views
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [AllocModel] in
/-- The entry's cells: the frame, `self`, `ps`, the stack arguments, `one`. -/
theorem entryCells_eq (m : MachineData) :
    entryCellsA m 112 8 regs = [(rspOf m - BitVec.ofNat 64 112, 120), (selfOf m, 40),
      (rspOf m + BitVec.ofNat 64 8, 24), (oneP m, 24)] := by
  simp [entryCellsA, regs, entryA, entryG, fixedG, selfOf, oneP, allRegs, Reg64.idx, reg]

omit [AllocModel] in
/-- The entry's regions, as the cut keeps them. -/
theorem cE_reg (m : MachineData) : cE.regions (entryA m 112 8) = [(rspOf m - BitVec.ofNat 64 112, 120),
    (selfOf m, 40), (rspOf m + BitVec.ofNat 64 8, 24), (oneP m, 24)] := by
  rw [← entryCells_eq]
  rfl

/-- **The entry's cells** as separated cells: the stack cell cut into the window, the frame and the arguments. -/
theorem entrySep (hv : PreV m) : Sep m.dmem (entryCellsA m 112 8 regs) [] := by
  rw [entryCells_eq]
  have hn := (geo hv).w0
  have hW := (geo hv).hW
  have h0 := (geo hv).h0
  have h1 : Sep m.dmem ([] ++ (W 760 m, stack + 792) :: ([(psOf m, 256), (selfOf m, 40)] ++
      blkCells m.dmem (selfOf m) 16)) (ro m) := hv.ps.sepO
  have h2 := h1.cut (o := stack + 648) (by omega)
  have h3 := h2.cut (pre := [(W 760 m, stack + 648)]) (x := W 760 m + BitVec.ofNat 64 (stack + 648))
    (n := stack + 792 - (stack + 648)) (o := 120) (by omega)
  have e1 : W 760 m + BitVec.ofNat 64 (stack + 648) = rspOf m - BitVec.ofNat 64 112 := by
    apply BitVec.eq_of_toNat_eq
    unfold W
    rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega_only [h0])]; omega_only [hW, h0, hn]),
      toNat_below (by omega_only [h0]), toNat_below (by omega_only [h0])]
    omega_only [h0]
  have e2 : W 760 m + BitVec.ofNat 64 (stack + 648) + BitVec.ofNat 64 120 = rspOf m + BitVec.ofNat 64 8 := by
    rw [e1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega_only [h0, hn, this]
  have e3 : stack + 792 - (stack + 648) - 120 = 24 := by omega
  rw [e2, e3, e1] at h3
  have hS := Sep.toOwn (h3.sub2 (own' := [(rspOf m - BitVec.ofNat 64 112, 120), (selfOf m, 40),
    (rspOf m + BitVec.ofNat 64 8, 24)]) (ro' := [(oneP m, 24)]) [1, 4, 2]
    [([(W 760 m, stack + 648)] ++ (rspOf m - BitVec.ofNat 64 112, 120) :: (rspOf m + BitVec.ofNat 64 8, 24) ::
      ([(psOf m, 256), (selfOf m, 40)] ++ blkCells m.dmem (selfOf m) 16)).length]
    (by match_cells) (.cons ⟨(oneP m, 24), by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl,
      wi_refl _⟩ .nil) (by decide) (by
      intro j hj
      rw [List.mem_singleton] at hj
      subst hj
      simp only [List.length_append, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false]
      omega))
  exact hS

omit [XHostV] [AllocModel] in
theorem stkAl_eq : stkAl = stkAliases 112 2 3 := by decide

/-- **The entry as views**: the frame, `self`, `ps`, the stack arguments and `one` separated cells at the entry. -/
theorem entryAt (hv : PreV m) : At2H k m 112 (OA m) cE (fun _ _ => True) (entryA m 112 8) ⟨m, Host.addrOf k⟩ := by
  have hS := entrySep hv
  have g := geo hv
  have hc := hv.toClassic
  have h0 := g.h0
  have hW := g.hW
  have hn := g.w0
  have e1 : (rspOf m - BitVec.ofNat 64 112).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (rspOf m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hn])
  unfold cE
  rw [stkAl_eq]
  refine At2H.entryVA (r := 2) (n := 3) (sz := 24) (by decide) (by decide) rfl hS (by simp [regs]) ?_
    (allocWin hv).onw
  rw [entryCells_eq]
  intro c hc' o ho
  simp only [OA, allocO, winBase_eq, List.mem_cons, List.not_mem_nil, or_false] at ho
  have hr := fun c' (hc'' : c' ∈ entryCellsA m 112 8 regs) => hS.reg c' (List.mem_append_left _ hc'')
  rw [entryCells_eq] at hr
  rcases ho with rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl <;> unfold Apart <;> dsimp only
    · omega_only [e1, hW, h0]
    · have := hc.qW; unfold Apart at this; omega_only [this, hW, h0, g.qW]
    · omega_only [e2, hW, h0]
    · have := hc.oW; unfold Apart at this; omega_only [this, hW, h0]
  · exact hr c hc'

/-- **The state at the entry** over the cut stack. -/
theorem ps_zero (hv : PreV m) : Ps m (t0 m) [] m.dmem := by
  have h0 := hv.sp
  have h1 : Sep m.dmem ([] ++ (W 760 m, stack + 792) :: ([(psOf m, 256), (selfOf m, 40)] ++
      blkCells m.dmem (selfOf m) 16 ++ blkCells m.dmem (vS (psOf m)) 16)) (ro m) := hv.ps.sep
  have h2 := h1.cut (o := stack + 656) (by omega)
  have h3 := h2.cut (pre := [(W 760 m, stack + 656)]) (x := W 760 m + BitVec.ofNat 64 (stack + 656))
    (n := stack + 792 - (stack + 656)) (o := 104) (by omega)
  have e1 : W 760 m + BitVec.ofNat 64 (stack + 656) + BitVec.ofNat 64 104 = rspOf m := by
    rw [← r104 h0, rsp_eq104]
  rw [e1, ← r104 h0, show stack + 792 - (stack + 656) - 104 = 32 by omega] at h3
  refine ⟨⟨?_, by rw [List.append_nil]; exact hv.ps.ps⟩, VecMov.refl _ _ _ _⟩
  exact h3

end

end

end X86.Auto.Rnd
