module

public import X86.Auto.ADSOc458
public import X86.Auto.ADS458Walks
public import X86.Auto.ADS458Inv
public import X86.Auto.Leaf
public import X86.Auto.VcL
public import X86.Auto.ViewFn
public import X86.Auto.ViewLoop
public meta import X86.Auto.ADSTpl
public meta import X86.Sym

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Sym X86.Cfg X86.Auto X86.Auto.V X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section


section
variable [XHostV] [AllocModel]

omit [AllocModel] in
/-- A ghost an edge solves, as the term `infer` gives it (`ADSSc447.edgeG_val`). -/
theorem edgeG_val458 {σ0 : List (Nat × Sym)} {A B : Cut2H} {S : SState} {env : Env} {j : Nat} {v : Sym}
    (h : (infer (solveσ σ0 A.toCut B.toCut S) [] A.toCut B.toCut
      (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S)).lookup j = some v) :
    edgeG σ0 A B S env j = v.eval env :=
  At2H.g'_eq h

omit [XHostV] [AllocModel] in
/-- `v - 1` as the binary computes it. -/
theorem sub1_458 {v : Nat} (h : 1 ≤ v) (h' : v < 2 ^ 64) :
    BitVec.ofNat 64 v - 1#64 = BitVec.ofNat 64 (v - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem back {k : Nat} (K Kc : Nat) (hp : Placed code k) (m : MachineData) (hpre : X86.Pilot.ADDefs.Pre K Kc m)
    (p : Nat × Nat) : StepOk stepX (fun s' => RetQ (Post K) m s' ∨ Tgt [cutc458 k K Kc m, cutc468 k K Kc m]
      (2 * 2 ^ 40 + (vars m - 10 - p.2)) s') (cutA k K Kc m p ()) [] := by
  intro _ st h
  obtain ⟨J, hJ, g, hA⟩ := h
  obtain ⟨hvw, hlt, hleft, hhi⟩ := hA.p
  refine hA.walk hp w465 (by walk_ret) ?_
  auto_leaves
    cut (cut_to [t458 => (
      auto_toL hA t458 (I458 K m p.1 (p.2 + 1)) [I458] with (Skel.idσ [57]) pre (
        conds hc [hvw, hleft] [hlt]
        have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hA.wf (by decide +kernel))
      case inv =>
        have v40 := hpre.v40
        refine ⟨?_, by omega, ?_, hd ▸ hhi⟩
        · rw [edgeG_kept (σ0 := Skel.idσ [57]) (A := r1) (B := t458) (S := w465.S0) (js := [57]) (by decide +kernel)
            (by simp), vars_envAt]
          exact hvw
        · rw [edgeG_val458 (v := .bin .sub .W64 (.var 34) (.lit 1)) (by decide +kernel), ev_bin,
            ev_lit, ev_var, vars_envAt, hleft]
          exact sub1_458 (by omega) (by omega)
      case cont =>
        refine .inl (.inr (.inl ⟨(p.1, p.2 + 1), ?_, J, hJ, _, hB⟩))
        show 2 * 2 ^ 40 + (vars m - 10 - (p.2 + 1)) < 2 * 2 ^ 40 + (vars m - 10 - p.2)
        have v40 := hpre.v40
        omega),
      t468 => (
      refine (leafToH hA (σ0 := Skel.idσ [57]) (B := t468) (P' := I468 K m p.1) (by decide +kernel)
        fun st' hm hc => ?_)
      conds hc [hvw, hleft] [hlt]
      have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hA.wf (by decide +kernel)
      refine ⟨?el, ?inv, fun hB => ?cont⟩
      case' el => exact fun q hq => nomatch hq
      case inv =>
        have v40 := hpre.v40
        refine ⟨?_, ?_, hd ▸ ?_⟩
        · rw [edgeG_kept (σ0 := Skel.idσ [57]) (A := r1) (B := t468) (S := w465.S1) (js := [57]) (by decide +kernel)
            (by simp), vars_envAt]
          exact hvw
        · rw [edgeG_val458 (v := .load 0 168 8) (by decide +kernel), At2H.ldF hA rfl 168 (by decide), hd]
          unfold lenAt
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have e : fb (E0 m) 800 + 168#64 = fa m 144 + BitVec.ofNat 64 16 := by
            show rspOf (E0 m) - BitVec.ofNat 64 800 + BitVec.ofNat 64 168 = _
            unfold fa
            rw [show rspOf (E0 m) = rspOf m from rfl]
            bv_omega
          rw [e]
        · have : p.2 + 1 = vars m - 10 := by omega
          rw [← this]
          exact hhi
      case cont =>
        refine .inl (.inr (.inr (.inl ⟨p.1, ?_, J, hJ, _, hB⟩)))
        show 2 ^ 40 < 2 * 2 ^ 40 + (vars m - 10 - p.2)
        omega)])

end

end

end X86.Auto.ADS
