module

public import X86.Auto.ProjNewDefs
public import X86.Auto.ProjNewWalks
public import X86.Auto.ViewFn
public import X86.Auto.ViewAt
public import X86.Auto.AlignJ
public meta import X86.Auto.ProjNewWalks
public meta import X86.Sym

/-!
# `Projection::new`: the entry

The cuts run over `m` with the outer ranges `allocO m 96 296` (the callees' window below the frame, the registry):
`from_elem`'s window is `stack + 296` bytes below its entry RSP, which is the frame's base. `sepE`: the entry's regions
(the frame, the result, `terms`) from the precondition's views, the window beside them. `entryA`: the entry cut.
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot

@[expose] public section

/-- The callees' window below the frame. -/
abbrev cW : Nat := 296

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] in
theorem fb_eq (h : stack + 392 ≤ (rspOf m).toNat) :
    W m + BitVec.ofNat 64 (stack + cW) = rspOf m - BitVec.ofNat 64 96 := by
  unfold W
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below_add h (by show stack + 296 ≤ stack + 392; omega), toNat_below (by omega_only [h])]
  show (rspOf m).toNat - (stack + 392) + (stack + 296) = (rspOf m).toNat - 96
  omega_only [h]

omit [AllocModel] in
theorem entryCells_eq : entryCells m 96 [(5, 592), (4, 72)] =
    [(rspOf m - BitVec.ofNat 64 96, 104), (outP m, 592), (termsP m, 72)] := rfl

/-- **The entry's cells** from the precondition's views: the frame, the result and `terms` owned, the window beside
them. -/
theorem sepE (hp : PreV m) :
    Sep m.dmem (entryCells m 96 [(5, 592), (4, 72)] ++ []) [(W m, stack + cW)] := by
  have hS := hp.sep
  have e : own m = [] ++ (W m, stack + 400) :: [(outP m, 592)] := rfl
  have hS' : Sep m.dmem ([] ++ (W m, stack + 400) :: [(outP m, 592)]) (ro m) := e ▸ hS
  have hc := Sep.cut (o := stack + cW) hS' (by show stack + 296 < stack + 400; omega)
  rw [fb_eq hp.sp, show stack + 400 - (stack + cW) = 104 by unfold cW; omega] at hc
  have ht := Sep.toOwn (c := (termsP m, 72)) hc
  rw [entryCells_eq]
  refine ht.sub (I := [1, 2, 3]) (J := [0]) (by decide) ?_ ?_ ?_
  · exact .cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil))
  · exact .cons ⟨_, rfl, wi_refl _⟩ .nil
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst hj
    decide

omit [XHostV] in
theorem winBase_eq : winBase m 96 cW = W m := by
  unfold winBase W
  rfl

/-- **The entry cut** over `m`. -/
theorem entryA (hp : PreV m) :
    At2H k m 96 (allocO m 96 cW) cE (fun _ _ => True) (entryG m 96 []) ⟨m, Host.addrOf k⟩ := by
  have hS := sepE hp
  have hW : (W m, stack + cW) ∈ [(W m, stack + cW)] := List.mem_singleton_self _
  have w0 : 0 < stack + cW := by show 0 < stack + 296; omega
  refine At2H.entryH (rest := [(5, 592), (4, 72)]) hS (by simp) rfl (fun c hc hc0 o ho => ?_) fun o ho => ?_
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [winBase_eq]
      exact ((hS.ro c hc _ hW).apart hc0 w0)
    · exact hS.reg c (List.mem_append_left _ hc)
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [winBase_eq]
      exact hS.nw _ (List.mem_append_right _ hW)
    · exact base_nw

end

end

end X86.Auto.ProjNew
