/-
  Rv64mc.Proof.Bus.TableSumcheckW.Mid.TC

  A terminal pass's forms' values' buffer with values (instructions 372 to 414): `TableSumcheckT.tc_ok`, carrying
  beside its invariants the pass's values (`VB` at the pass's start, kept: `VK`), the constraints' `dot` `s` (moved
  to `x25`, `x26`), the next cursor `x18` and the weight's second limb `x23`. With no forms (the forms `t` empty, by
  their length word at the entry, `forms_t`) it reaches instruction 427 with the empty values (`S427F`); else the
  forms' loop head at the form `0` (`L7F`), the buffer allocated above the pass's start's `NEXT`.

  ## Main definitions

  * `L7F`

  ## Main results

  * `tc_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Mid.TB

namespace Rv64mc.Proof.Bus.TableSumcheckW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM PM S372 L7 S427 BufOk rs_seal rspre_of pm_call pm_slot ovf16 forms_ok
  rs_keep grow_out grow_not next_slot keep_low shl_toNat RsPost)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `PM` back through a frame store. -/
local macro "pms" : tactic => `(tactic| refine (pm_slot hC ?_ hlim (by decide) (by decide) (by tn) (by tn)).1)

set_option hygiene false in
/-- `VK` back through a frame store. -/
local macro "vks" : tactic => `(tactic| refine vk_slot' ?_ hlim hnx0 (by decide) (by tn) (by tn))

/-- The forms' loop head with values (instruction 415), at the form `j`: `L7`; checked, the run from there the
    pass's tail at `s`; the values of the pass's start `M0` (`VB`, `PM`), kept (`VK`), the buffer above its `NEXT`;
    the forms `t` at `FP` (`c` of them, as the entry's header reads); the first `j` forms' values in the buffer;
    `s` in `x25`, `x26`, the next cursor in `x18`, the weight's second limb in `x23`. -/
def L7F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (FP B : Word) (c j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  L7 env ret top regs m W RP n Z t FP B c j R M ∧ ∃ (g : Gh) (s : E) (M0 : MachineState),
    g.tc.checked = true ∧ a.G = termTail a g.ws g.claim g.rs g.tc t g.acc s ∧
    VB env a top regs m W RP t g M0 ∧ PM env ret top regs m W RP n M0 ∧ g.rs.length = n ∧ VK env top M0 M ∧
    (env.next M0).toNat ≤ B.toNat ∧ FP = m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64) ∧
    c = (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64)).toNat ∧
    (∀ k, k < j → EAt M (B + BitVec.ofNat 64 (16 * k)) (Model.limbs ((fvals a t g).getD k 0))) ∧
    R .x25 = (Model.limbs s).1 ∧ R .x26 = (Model.limbs s).2 ∧
    (R .x18).toNat = g.acc.2 + (a.tables.getD t default).nConstraints ∧
    R .x23 = (Model.limbs (g.ws.getD t 0)).2

-- The symbolic run of `tc_ok` with the values' keeping across its three calls and seven stores beside it.
set_option maxHeartbeats 480000 in
set_option rv_sym.heap true in
/-- **The forms' values' buffer with values** (instructions 372 to 414). -/
theorem tc_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needH : Nat} (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need)
    (hnH : 336 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hloop : ∀ FP B c R M, L7F env a ret top regs m W RP n Z t FP B c 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩)
    (hnone : ∀ B R M, S427F env a ret top regs m W RP n Z t B 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S372F env a ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 744, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h8, h24, h22, h27, htZ, hZL, hZn, hZf, hP⟩, g, s, M0, hck, hG, hVB, hPM0, hrs, hK, h10, h11,
    h18, h23⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hres' := rs_seal hres
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have hnm := hn0.trans hnM
  have hnx0 : (env.next M0).toNat ≤ env.heapEnd.toNat := hPM0.1.1.1.2.1
  have hn0M : (env.next M0).toNat ≤ (env.next M).toNat := hK.1.1
  obtain h0 | ⟨hFw, hFa, -⟩ := hC.forms.1
  · omega
  have hlF := hFw.lt
  have ef : (R .x24).toNat = (regs .x15 + BitVec.ofNat 64 (24 * t)).toNat := by
    rw [h24, toNat_add_ofNat (by omega)]
  have ef' : R .x24 = regs .x15 + BitVec.ofNat 64 (24 * t) := BitVec.eq_of_toNat_eq ef
  have hFo := forms_ok hC.forms (t := t) (by omega) hnm
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have hFl : t < a.forms.length := by
    obtain ⟨-, -, -, -, hFo, hFoL⟩ := hA.1.1
    have := hFo.1
    unfold Env.Live at hFoL
    have := (env.next m).isLt
    simp only [Layouts.Vec.byteSize] at hFoL
    have e : (regs .x16).toNat = a.forms.length := by rw [hFo.1, BitVec.toNat_ofNat]; omega
    omega
  obtain ⟨hcl, -⟩ := forms_t hA hFl
  have hX := PLift.up (And.intro hP hK)
  clear hP hK
  rv_introT hR
  rv_symT hp stop [830, 854] with [hL, hlim] using [hal', hres', hhe]
  all_goals
    have hP := hX.down.1
    have hK := hX.down.2
    have hRo := hP.2.2.2.1
  all_goals obtain ⟨hs16, h16c⟩ := ovf16 hc_1
  · refine rspre_of (cap := 0#64) (ptr := 8#64) (a := top + 18446744073709551424#64)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (.inl rfl) (by decide) <;>
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
  · obtain ⟨P2, rd2⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC
      (by pms; pms; pms; pms; pms; exact hP) hlim
      hret2_14 hret2_17 hret2_15
      (fun a ha => grow_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim
        hW.top_le ha) keep2_1 hx2
    have hk := rs_keep (a := top + 18446744073709551424#64) (k := M.getMem (R .x24 + 16#64)) hret2_16
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
          exact ‹M.getMem (R .x24 + 16#64) = 0#64›.symm)
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq])
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq] at hk
    have K2 : VK env top M0 m2 := vk_call (by vks; vks; vks; vks; vks; exact hK) hret2_14 hlim
      (by rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn),
        next_slot hlim (by tn)]; exact hnM)
      (fun a ha => grow_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim
        hW.top_le ha) rd2
    obtain ⟨hTr, hCl, hWs, hRows, hA1, hA2, hw1⟩ := vb_keep hVB hPM0 hrs hC hA hx2 hlim K2
    have hcm : M.getMem (R .x24 + 16#64) = m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64) := by
      have e0 : (regs .x15 + BitVec.ofNat 64 (24 * t)).toNat = (regs .x15).toNat + 24 * t :=
        toNat_add_ofNat (by omega)
      have e16 : (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64).toNat = (regs .x15).toNat + 24 * t + 16 := by
        rw [toNat_add_ofNat (by omega), e0]
      obtain ⟨hFw', -, hFn⟩ := hC.forms.1.resolve_left (by omega)
      rw [ef']; exact keep_low hC hx2 hP.1 hnm (by omega) (by rw [e16]; omega)
    have hf0 : (a.forms.getD t []).length = 0 := by
      rw [← hcl, ← hcm, ‹M.getMem (R .x24 + 16#64) = 0#64›]; rfl
    refine hnone (m2.getMem (top + 18446744073709551432#64)) _ _ ⟨⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_, htZ, hZL, hZn, hZf,
      ?_, .inl ⟨rfl, hk.1⟩, P2⟩, g.ws, g.claim, g.tc, g.rs, g.acc, s, hck, hG, hTr, hCl, hWs, hrs, hRows, ?_, ?_,
      ?_, ?_, hA1, hA2, hw1, ?_⟩
    · rw [Tactic.rf_get_x12]
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x27, hk.2]; rfl
    · rw [rd2 _ (by tn) fun ha => by
        have := grow_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim
          hW.top_le ha
        have : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
        omega]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
      exact h27
    · rw [Tactic.rf_get_x25]; exact h10
    · rw [Tactic.rf_get_x26]; exact h11
    · rw [List.eq_nil_of_length_eq_zero hf0]
      exact ⟨rfl, by simp only [List.map_nil, List.length_nil]; omega, fun k hk => absurd hk (by simp)⟩
    · rw [Tactic.rf_get_x18]; exact h18
    · rw [Tactic.rf_get_x23]; exact h23
  · exfalso
    have e := congrArg BitVec.toNat ‹M.getMem (R .x24 + 16#64) <<< 4 = 0#64›
    rw [hs16] at e
    exact hc (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat] at e ⊢; omega))
  · rw [hs16]; exact h16c
  · rw [hs16] at hret3_18
    refine rspre_of (cap := M.getMem (R .x24 + 16#64)) (ptr := r3 .x10) (a := top + 18446744073709551424#64)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (.inr ⟨by have := hW.next_ge; omega, ?_, hret3_17⟩) (by omega)
    rotate_right
    · unfold Env.Live
      rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)]
      omega
    all_goals simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
  · exact absurd (by rw [‹M.getMem (R .x24 + 16#64) = 0#64›]; rfl) hc_2
  · rw [hs16] at hret3_18
    obtain ⟨P3, rd3⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC (by pms; exact hP) hlim hret3_14
      hret3_19 hret3_15 (fun _ h => h.elim) (fun a h _ => keep3_1 a h) hx2
    obtain ⟨P5, rd5⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC (by pms; pms; pms; pms; exact P3) hlim
      hret5_14 hret5_17 hret5_15 (fun a ha => grow_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte]) hlim hW.top_le ha) keep5_1 hx2
    have hk := rs_keep (a := top + 18446744073709551424#64) (k := M.getMem (R .x24 + 16#64)) hret5_16
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq])
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq] at hk
    obtain ⟨hk1, hk2⟩ := hk
    obtain ⟨hFw', -, hFn⟩ := hC.forms.1.resolve_left (by omega)
    have e0 : (regs .x15 + BitVec.ofNat 64 (24 * t)).toNat = (regs .x15).toNat + 24 * t := toNat_add_ofNat (by omega)
    have e8 : (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64).toNat = (regs .x15).toNat + 24 * t + 8 := by
      rw [toNat_add_ofNat (by omega), e0]
    have e16 : (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64).toNat = (regs .x15).toNat + 24 * t + 16 := by
      rw [toNat_add_ofNat (by omega), e0]
    have hcm : M.getMem (R .x24 + 16#64) = m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64) := by
      rw [ef']; exact keep_low hC hx2 hP.1 hnm (by omega) (by rw [e16]; omega)
    have hfm : M.getMem (R .x24 + 8#64) = m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64) := by
      rw [ef']; exact keep_low hC hx2 hP.1 hnm (by omega) (by rw [e8]; omega)
    have hcz : (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64)).toNat ≠ 0 := fun h =>
      hc (by rw [hcm]; exact BitVec.eq_of_toNat_eq h)
    obtain ⟨-, hFP⟩ := id hFo
    obtain h0 | ⟨-, -, hFPn⟩ := hFP
    · exact absurd h0 hcz
    rw [hcm] at hs16 h16c hret3_18
    have hn3 := hret3_14.1
    have hn5 := hret5_14.1
    rw [next_slot hlim (by tn)] at hn3
    rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)] at hn5
    have hnX := P5.1.1.1.2.1
    have hge := hW.next_ge
    have hRL := hRo.1
    have K3 : VK env top M0 m3 := vk_call (by vks; exact hK) hret3_14 hlim
      (by rw [next_slot hlim (by tn)]; exact hnM) (fun _ h => h.elim) rd3
    have K5 : VK env top M0 m5 := vk_call (by vks; vks; vks; vks; exact K3) hret5_14 hlim
      (by rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)]
          exact hret3_14.2.1)
      (fun a ha => grow_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim
        hW.top_le ha) rd5
    refine hloop (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64)) (r3 .x10)
      ((m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64)).toNat) _ _ ⟨⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, by omega, htZ, hZL, hZn, hZf, ?_, ?_, hFo, ?_, (pm_slot hC P5 hlim (by decide) (by decide) (by tn)
      (by tn)).1⟩, g, s, M0, hck, hG, hVB, hPM0, hrs, vk_slot' K5 hlim hnx0 (by decide) (by tn) (by tn), by omega,
      rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), ?_, ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x8]; exact h8
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x21, hfm, toNat_add_ofNat (by omega)]
    · rw [Tactic.rf_get_x20, hfm, hcm, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, shl_toNat (by omega),
        shl_toNat (by omega), BitVec.toNat_ofNat]
      omega
    · rw [Tactic.rf_get_x24, hk1, hk2, toNat_add_ofNat (by simp; omega)]; simp
    · rw [Tactic.rf_get_x27, hk2, BitVec.add_zero, hcm]
    · rw [MachineState.getMem_setMem_eq, hk1]
    · simp (disch := decide) only [Transcript.getMem_setMem_off]
      have z5 := rd5 (top + 18446744073709551360#64) (by tn) (grow_not
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by left; tn))
      have z3 : m3.getMem (top + 18446744073709551360#64) = R .x27 :=
        (keep3_1 (top + 18446744073709551360#64) (Tactic.le_of_toNat (by
          have : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
          rw [this, hsp]; omega))).trans MachineState.getMem_setMem_eq
      rw [z5]
      simp (disch := decide) only [Transcript.getMem_setMem_off]
      rw [z3]
      exact h27
    · unfold BufOk
      rw [next_slot hlim (by tn)]
      refine .inr ⟨.inl ⟨by omega, by omega⟩, hret3_17, by omega, hRL.imp id fun h => by omega, by omega⟩
    · rw [Tactic.rf_get_x25]; exact h10
    · rw [Tactic.rf_get_x26]; exact h11
    · rw [Tactic.rf_get_x18]; exact h18
    · rw [Tactic.rf_get_x23]; exact h23

end Rv64mc.Proof.Bus.TableSumcheckW.Mid

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Mid.tc_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Mid.tc_okF
