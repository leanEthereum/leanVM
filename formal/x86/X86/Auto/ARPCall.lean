module

public import X86.Auto.ARPJ

/-!
# `add_round_poly`: `add_scalar`'s call as views

`callPreV`: `add_scalar`'s precondition (`AddScalarV.PreV`) from the state after the scalars `ds` (`PSV.sub`: its
window inside the stack, `self`, the round constants). `callPost`: its postcondition gives the state one scalar
further (`PSV.call`, the move extended).
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Add_round_poly_7884dce4
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf eqOf t0 doneL fixOf)
open X86.Pilot.KeccakF (rcL rcBytes tbl rcBytes_length)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- `add_scalar`'s window at the call. -/
theorem w384 (hv : PreV m) {d1 : MachineData} (hsp : rspOf d1 = R 48 m) :
    W 384 d1 = W 432 m ∧ Wi (W 432 m, stack + 384 + 8) (W 648 m, stack + 656) ∧
      Wi (W 432 m, stack + 384) (W 648 m, stack + 648) ∧ Wi (W 432 m, stack + 384) (W 648 m, stack + 656) := by
  have h0 := hv.sp
  have hW := (geoV hv).hW
  have hR : (R 48 m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  have h4 : (W 432 m).toNat = (rspOf m).toNat - (stack + 432) := toNat_below (by omega_only [h0])
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_, ?_, ?_⟩
  · unfold W
    rw [hsp, toNat_below (by rw [hR]; omega_only [h0]), hR, toNat_below (by omega_only [h0])]
    omega_only [h0]
  all_goals
    show Within _ _ _ _
    unfold Within
    omega_only [h4, hW, h0]

/-- **`add_scalar`'s precondition** at the call. -/
theorem callPreV (hv : PreV m) {ds : List (List (BitVec 64))} {d1 : MachineData} (hl : ds.length < nOf m)
    (h : Ps m ds d1.dmem) (hs : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = R 48 m) (hdf : d1.df = m.df) :
    AddScalarV.PreV (observeAll (t0 m) ds) (ys0 m ++ ds) d1 := by
  obtain ⟨hW, hwi, -⟩ := w384 hv hsp
  have h0 := hv.sp
  have hR : (R 48 m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  have hfit := hv.fit
  refine AddScalarV.preOf h.1 hs (iW := 0) (iS := 1) (jR := 1) ⟨_, rfl, by rw [hW]; exact hwi⟩ rfl (by decide)
    ⟨_, rfl, wi_refl _⟩ (by rw [hsp, hR]; omega_only [h0]) (hdf.trans hv.df)
    (by rw [hsp, hR]; have := hv.al; omega_only [this, h0]) (fun i hi => (roKeep hv h (c := (tbl rcL, 192))
      (by simp [ro]) _ (in_off _ (by rw [rcBytes_length] at hi; exact hi))).trans (hv.rcAt i hi)) ?_
  rw [List.length_append]
  omega

/-- **`add_scalar`'s postcondition**: the state one scalar further. -/
theorem callPost (hv : PreV m) {ds : List (List (BitVec 64))} {d1 d2 : MachineData} (h : Ps m ds d1.dmem)
    (hs : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = R 48 m)
    (hq : AddScalarV.PostV (observeAll (t0 m) ds) (ys0 m ++ ds) d1 d2) :
    Ps m (ds ++ [[reg d1 .rsi, reg d1 .rdx]]) d2.dmem := by
  obtain ⟨hW, -, hwi', hwi⟩ := w384 hv hsp
  obtain ⟨hV2, hm⟩ := AddScalarV.postOf h.1 hs hq (iW := 0) (iS := 1) ⟨_, rfl, by rw [hW]; exact hwi⟩ rfl
  have hw : NoWrap (W 648 m) (stack + 648) := by have := (geoV hv).w0; unfold NoWrap; omega_only [this]
  refine ⟨by rw [observeAll_snoc, ← List.append_assoc]; exact hV2, (h.2.trans hm).mono fun a ⟨x, hx, h'⟩ => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | rfl | rfl
  · exact ⟨x, hx, h'⟩
  · exact ⟨_, by simp [Fw], h'⟩
  · rw [hW] at h'
    exact ⟨(W 648 m, stack + 648), by simp [Fw], in_wi hwi' hw h'⟩

end

end

end X86.Auto.ARP
