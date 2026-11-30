/-
  Rv64mc.Proof.Bus.TableSumcheckW.Mid.TD

  A terminal pass's forms' values with values (instructions 415 to 426): `TableSumcheckT.l7` and `x426_ok`, per form
  `j` `Form::evaluate`'s functional contract (`FormEvaluateWE.EvalF`) on the form's terms as the code reads them
  (`ESumFormModel.termsW`, from the form in the entry's memory by `FormIdxGlue.termDataE_of_formIn`, moved to the
  call's memory by `termDataE_move`) and the row `t`'s values; its value is `formEvaluateRust` of the form on them
  (`ESumFormModel.eSum_tval_eq`, the indices below `2^64` by `Bounds`), stored as the buffer's element `j`
  (`pre_step`). Past the last form, the buffer holds the forms' values (`S427F`).

  ## Main definitions

  * `FePreF`, `FePostF`, `S426F`

  ## Main results

  * `fe_sealF`, `formIn_q`, `fepreF_at`, `pre_step`, `l7F`, `x426F`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Mid.TC

namespace Rv64mc.Proof.Bus.TableSumcheckW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Field.ESumFormWE (TermDataE)
open Rv64mc.Proof.Field.ESumFormModel (termsW)
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM PM L7 S426 S427 BufOk FormsOk FePre fepre_of keep_low pm_call pm_buf
  row_slice RowsOk.win)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `Form::evaluate`'s functional precondition at the terms `ts` and the column `cs`, sealed. -/
@[irreducible] def FePreF (env : Env) (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  Layout.FormEvaluateWE.PreF env ts cs regs m

/-- Its postcondition, sealed. -/
@[irreducible] def FePostF (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Layout.FormEvaluateW.PostF ts cs regs m r' m'

theorem fe_sealF {env : Env} {p : Lprog (Op Reg) Reg} {j k : Nat} (h : Layout.FormEvaluateWE.EvalF env p j k)
    (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) :
    HoldsT env p j k (FePreF env ts cs) (FePostF ts cs) (Stop := AbortStop) := by
  unfold FePreF FePostF; exact h ts cs

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- A form's terms' buffer within `[lo, hi)`, unless it has none. -/
theorem formIn_q {lo hi a : Word} {fm : Form} (h : Spec.Layout.FormIn lo hi m a fm) :
    (termsW fm).length = 0 ∨ (vecPtr m a).toNat + 40 * (termsW fm).length ≤ hi.toNat := by
  obtain ⟨q, cap, hv, hb⟩ := h
  have hl := hv.len_le
  rw [hv.ptr_eq]
  simp only [termsW, List.length_map]
  rcases hb with h0 | ⟨-, h2⟩
  · left; omega
  · right; simp only [Layouts.VecUsizeE.byteSize] at h2; omega

/-- **`Form::evaluate`'s functional precondition at the call**: the form `fm` at `f` (live at the entry, its header
    read through `M`), the row `t`'s values at `(a2, a3)` from the rows at `RP`. -/
theorem fepreF_at {r : Reg → Word} {f x8 RP : Word} {fm : Form} {rs : List (List E × List E)} {t : Nat}
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hB : BaseM env ret top regs m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hF : LiveFormAt env m f fm) (hFT : FormT env m f) (hfl : f.toNat + 24 ≤ (env.next m).toNat)
    (h10 : r .x10 = M.getMem (f + 8#64))
    (h11 : r .x11 = M.getMem (f + 16#64)) (h12 : r .x12 = M.getMem (x8 + 32#64))
    (h13 : r .x13 = M.getMem (x8 + 40#64)) (hRows : RowsF env M RP rs) (ht : t < rs.length)
    (ha : (x8 + 32#64).toNat = RP.toNat + 48 * t + 32) (hb : (x8 + 40#64).toNat = RP.toNat + 48 * t + 40)
    (hT : Rv64mc.Proof.Field.ESumWinT.TabW env (r .x12) (r .x13)) :
    FePreF env (termsW fm) ((rs.getD t default).2.map Model.limbs) r M := by
  have hT' := fepre_of hC hx2 hB hnx (by omega) hFT hfl h10 h11 hT
  unfold FePre at hT'
  have e8 : (f + 8#64).toNat = f.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (f + 16#64).toNat = f.toNat + 16 := toNat_add_ofNat (by omega)
  have k8 : M.getMem (f + 8#64) = vecPtr m f := keep_low hC hx2 hB hnx (by omega) (by rw [e8]; omega)
  have k16 : M.getMem (f + 16#64) = vecLen m f := keep_low hC hx2 hB hnx (by omega) (by rw [e16]; omega)
  obtain ⟨htd, hlen⟩ := Layout.FormIdxGlue.termDataE_of_formIn (top := BitVec.allOnes 64) hF (le_refl _)
  have htdM := termDataE_move (top' := r .x2) htd (formIn_q hF) (anchor hC hx2 (by omega) hB)
  obtain ⟨hv1, hv2, hv3⟩ := row_vals (sp := r .x2) hRows ht ha hb
  unfold FePreF Layout.FormEvaluateWE.PreF
  rw [h10, k8]
  refine ⟨hT', by rw [h11, k16, hlen], htdM, by rw [h12]; exact hv1, by rw [h13]; exact hv2, ?_⟩
  rw [h12]
  simpa only [List.length_map] using hv3

/-- **A buffer's first `j + 1` elements** after storing the element `j` (at `a0`, `a1`) into a memory keeping the
    first `j`. -/
theorem pre_step {B a0 a1 v0 v1 : Word} {X : MachineState} {j : Nat} {vs : Nat → Model.Limbs}
    (hpre : ∀ k, k < j → EAt M (B + BitVec.ofNat 64 (16 * k)) (vs k))
    (hkeep : ∀ b : Word, b.toNat < B.toNat + 16 * j → X.getMem b = M.getMem b)
    (hB : B.toNat + 16 * (j + 1) < 2 ^ 64) (ha0 : a0.toNat = B.toNat + 16 * j) (ha1 : a1.toNat = B.toNat + 16 * j + 8)
    (hv : vs j = (v0, v1)) :
    ∀ k, k < j + 1 → EAt ((X.setMem a0 v0).setMem a1 v1) (B + BitVec.ofNat 64 (16 * k)) (vs k) := by
  intro k hk
  have ek : (B + BitVec.ofNat 64 (16 * k)).toNat = B.toNat + 16 * k := toNat_add_ofNat (by omega)
  have e0 : (B + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 Layouts.E.c0).toNat = B.toNat + 16 * k := by
    simp only [Layouts.E.c0]; rw [toNat_add_ofNat (by omega), ek]; rfl
  have e1 : (B + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 Layouts.E.c1).toNat = B.toNat + 16 * k + 8 := by
    simp only [Layouts.E.c1]; rw [toNat_add_ofNat (by omega), ek]
  unfold EAt
  rcases Nat.lt_or_ge k j with hkj | hkj
  · obtain ⟨p0, p1⟩ := hpre k hkj
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hkeep _ (by omega), p0,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hkeep _ (by omega), p1]
    exact ⟨rfl, rfl⟩
  · have hkj' : k = j := by omega
    subst hkj'
    have x0 : B + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 Layouts.E.c0 = a0 :=
      BitVec.eq_of_toNat_eq (by rw [e0, ha0])
    have x1 : B + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 Layouts.E.c1 = a1 :=
      BitVec.eq_of_toNat_eq (by rw [e1, ha1])
    rw [x0, x1, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_eq, hv]
    exact ⟨rfl, rfl⟩

/-- Instruction 426 with values (after the last form): `S426`; as `L7F` with all `c` forms' values in the buffer. -/
def S426F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (B : Word) (c : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S426 env ret top regs m W RP n Z t B c R M ∧ ∃ (g : Gh) (s : E) (M0 : MachineState),
    g.tc.checked = true ∧ a.G = termTail a g.ws g.claim g.rs g.tc t g.acc s ∧
    VB env a top regs m W RP t g M0 ∧ PM env ret top regs m W RP n M0 ∧ g.rs.length = n ∧ VK env top M0 M ∧
    c = (a.forms.getD t []).length ∧
    (∀ k, k < c → EAt M (B + BitVec.ofNat 64 (16 * k)) (Model.limbs ((fvals a t g).getD k 0))) ∧
    R .x25 = (Model.limbs s).1 ∧ R .x26 = (Model.limbs s).2 ∧
    (R .x18).toNat = g.acc.2 + (a.tables.getD t default).nConstraints ∧
    R .x23 = (Model.limbs (g.ws.getD t 0)).2

set_option rv_sym.heap true in
/-- **The buffer reloaded with values** (instruction 426). -/
theorem x426F (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hA : PreA env a regs m)
    (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat} {B : Word} {c : Nat}
    (hok : ∀ R M, S427F env a ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S426F env a ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 852, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h60, h22, h27, htZ, hZL, hZn, hZf, h50, hBo, hP⟩, g, s, M0, hck, hG, hVB, hPM0, hrs, hK, hcf,
    hpre, h25, h26, h18, h23⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hc0 := hP.1.1.2.1
  obtain ⟨hTr, hCl, hWs, hRows, hA1, hA2, hw1⟩ := vb_keep hVB hPM0 hrs hC hA hx2 hlim hK
  have hlen : ((fvals a t g).map Model.limbs).length = c := by simp only [fvals, List.length_map, hcf]
  have hBl : B.toNat + 16 * c < 2 ^ 64 := by
    rcases hBo with ⟨h0, rfl⟩ | ⟨hw, -⟩
    · rw [h0]; decide
    · exact hw.lt
  have hS : SliceArgs EListAt M B (BitVec.ofNat 64 c) ((fvals a t g).map Model.limbs) := by
    refine ⟨by rw [hlen], by simp only [Layouts.E.byteSize]; rw [hlen]; omega, fun k hk => ?_⟩
    rw [List.getElem_map, ← getD_of_lt 0 (by simpa [hlen] using hk)]
    exact hpre k (by rw [← hlen]; exact hk)
  have hX := PLift.up (And.intro hBo (And.intro hP (And.intro hTr (And.intro hCl (And.intro hWs (And.intro hRows
    (And.intro hS (And.intro hA1 (And.intro hA2 hw1)))))))))
  have htop := hW.top_le
  clear hBo hP hTr hCl hWs hRows hS hA1 hA2 hw1 hK hpre
  rv_introT hR
  rv_symT hp stop [854] with [hlim]
  obtain ⟨hBo, hP, hTr, hCl, hWs, hRows, hS, hA1, hA2, hw1⟩ := hX.down
  refine hok _ _ ⟨⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, htZ, hZL, hZn, hZf, h50, hBo, hP⟩, g.ws, g.claim, g.tc, g.rs, g.acc, s,
    hck, hG, hTr, hCl, hWs, hrs, hRows, ?_, ?_, hS, ?_, hA1, hA2, hw1, ?_⟩
  · rw [Tactic.rf_get_x9]
  · rw [Tactic.rf_get_x19]
  · rw [Tactic.rf_get_x12]; exact h60
  · rw [Tactic.rf_get_x22]; exact h22
  · rw [Tactic.rf_get_x27]; exact h27
  · rw [Tactic.rf_get_x25]; exact h25
  · rw [Tactic.rf_get_x26]; exact h26
  · rw [Tactic.rf_get_x18]; exact h18
  · rw [Tactic.rf_get_x23]; exact h23

-- The symbolic run of `l7`'s body with the call's functional contract and the values' keeping beside it.
set_option maxHeartbeats 890000 in
set_option rv_sym.heap true in
/-- **The forms' loop with values**, from its head: one form's value stored, back to the head or on to instruction
    426. -/
theorem l7F (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 336 + needF ≤ need)
    (hfe : Layout.FormEvaluateWE.EvalF env p L.evaluate.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    {FP B : Word} {c : Nat}
    (hok : ∀ R M, S426F env a ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 852, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = c - j ∧ L7F env a ret top regs m W RP n Z t FP B c j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = c - j ∧ L7F env a ret top regs m W RP n Z t FP B c j R M)
    fun k R M ⟨j, hk, hI, g, s, M0, hck, hG, hVB, hPM0, hrs, hK, hnB, hFP, hcF, hpre, h25, h26, h18, h23⟩ ih => ?_
  obtain ⟨hR, h8, h22, h21, h20, h24, h27, hj, htZ, hZL, hZn, hZf, h60, h50, hFo, hBo, hP⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have hnm := hn0.trans hnM
  have hnx0 : (env.next M0).toNat ≤ env.heapEnd.toNat := hPM0.1.1.1.2.1
  have hRo := hP.2.2.2.1
  obtain ⟨-, hRw, hRa⟩ := hRo.win (j := t) (by omega)
  have hlR := hRw.lt
  obtain ⟨hFs, hFw⟩ := id hFo
  obtain h0 | ⟨hFw, hFa, hFn⟩ := hFw
  · omega
  have hlF := hFw.lt
  obtain h0 | ⟨hBw, hBa, hB1, hB2, hB3⟩ := id hBo
  · exact absurd h0.1 (by omega)
  have hlB := hBw.lt
  -- the form `j` and its value
  have hFl : t < a.forms.length := by
    obtain ⟨-, -, -, -, hFo, hFoL⟩ := hA.1.1
    unfold Env.Live at hFoL
    have := (env.next m).isLt
    simp only [Layouts.Vec.byteSize] at hFoL
    have e : (regs .x16).toNat = a.forms.length := by rw [hFo.1, BitVec.toNat_ofNat]; omega
    omega
  obtain ⟨hcl, hLF⟩ := forms_t hA hFl
  rw [← hFP] at hLF
  have hjl : j < (a.forms.getD t []).length := by omega
  have hbnd : ∀ tm ∈ ((a.forms.getD t [])[j]).terms, ∀ k ∈ tm.1, k < 2 ^ 64 := fun tm htm k hk =>
    hA.2.2 (a.forms.getD t []) (by rw [getD_of_lt [] hFl]; exact List.getElem_mem hFl) _
      (List.getElem_mem hjl) tm htm k hk
  have hval : (fvals a t g).getD j 0 = Model.formEvaluateRust ((a.forms.getD t [])[j]) (g.rs.getD t default).2 := by
    rw [getD_of_lt 0 (by simpa [fvals] using hjl)]
    simp only [fvals, List.getElem_map]
  have hfe' := fe_sealF hfe (termsW ((a.forms.getD t [])[j])) ((g.rs.getD t default).2.map Model.limbs)
  have ea : (R .x8 + 32#64).toNat = RP.toNat + (48 * t + 32) := by rw [toNat_add_ofNat (by omega), h8]; omega
  have eb : (R .x8 + 40#64).toNat = RP.toNat + (48 * t + 40) := by rw [toNat_add_ofNat (by omega), h8]; omega
  have ef8 : (R .x21 + 18446744073709551608#64).toNat = FP.toNat + (24 * j + 8) := by tn
  have ef16 : (R .x21).toNat = FP.toNat + (24 * j + 16) := by omega
  have eB : (R .x24 + 18446744073709551608#64).toNat = B.toNat + 16 * j := by tn
  have eB8 : (R .x24).toNat = B.toNat + (16 * j + 8) := by omega
  have hX := PLift.up (And.intro hP (And.intro hK hpre))
  clear hP hK hpre
  rv_introT hR
  rv_symT hp stop [830, 852] with [hL, hlim] using [hfe']
  all_goals
    have hP := hX.down.1
    have hK := hX.down.2.1
    have hpre := hX.down.2.2
  · have efj : (FP + BitVec.ofNat 64 (24 * j)).toNat = FP.toNat + 24 * j := toNat_add_ofNat (by omega)
    have a8 : R .x21 + 18446744073709551608#64 = FP + BitVec.ofNat 64 (24 * j) + 8#64 :=
      BitVec.eq_of_toNat_eq (by rw [ef8, toNat_add_ofNat (by omega), efj]; omega)
    have a16 : R .x21 = FP + BitVec.ofNat 64 (24 * j) + 16#64 :=
      BitVec.eq_of_toNat_eq (by rw [ef16, toNat_add_ofNat (by omega), efj]; omega)
    obtain ⟨-, -, -, hRows, -⟩ := vb_keep hVB hPM0 hrs hC hA hx2 hlim hK
    refine fepreF_at hC hx2 hP.1 hnm hlim (hLF j hjl) (hFs j hj) (by rw [efj]; omega) ?_ ?_ ?_ ?_ hRows
      (by omega) (by rw [ea]; omega) (by rw [eb]; omega) ?_
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, a8]
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, a16]
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      exact (row_slice (j := t) hRo (by omega) hnM (by rw [ea]; omega) (by rw [eb]; omega)).1
  all_goals
    obtain ⟨P1, rd1⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC hP hlim hret1_14 hret1_17 hret1_15
      (fun _ h => h.elim) (fun a h _ => keep1_1 a h) hx2
    have hn1 := hret1_14.1
    have hnx1 := P1.1.1.1.2.1
    obtain ⟨P2, n2⟩ := pm_buf (a := R .x24 + 18446744073709551608#64) (v := r1 .x10) hC P1 hlim (by omega)
      (by omega) (hB2.imp id fun h => by omega)
    obtain ⟨P3, n3⟩ := pm_buf (a := R .x24) (v := r1 .x11) hC P2 hlim (by omega) (by rw [n2]; omega)
      (hB2.imp id fun h => by omega)
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have fk : ∀ c : Word, top.toNat - 336 ≤ (top + c).toNat →
        ((m1.setMem (R .x24 + 18446744073709551608#64) (r1 .x10)).setMem (R .x24) (r1 .x11)).getMem (top + c) =
          M.getMem (top + c) := fun c h => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), keep1_1 _ (Tactic.le_of_toNat (by omega))]
    have hBo' : BufOk env m ((m1.setMem (R .x24 + 18446744073709551608#64) (r1 .x10)).setMem (R .x24) (r1 .x11))
        RP (regs .x12) B c := .inr ⟨hBw, hBa, hB1, hB2, by rw [n3, n2]; omega⟩
    have h60' := (fk _ (by tn)).trans h60
    have h50' : (((m1.setMem (R .x24 + 18446744073709551608#64) (r1 .x10)).setMem (R .x24) (r1 .x11)).getMem
        (top + 18446744073709551360#64)).toNat = Z := by rw [fk _ (by tn)]; exact h50
    have hK3 := vk_store (vk_store (vk_call hK hret1_14 hlim hnM (fun _ h => h.elim) rd1) n2 (by omega) (by omega)
      fun c hc e => by
        have := congrArg BitVec.toNat e
        rw [eB] at this
        simp only [vCs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> (revert this; tn)) n3 (by omega) (by omega)
      fun c hc e => by
        have := congrArg BitVec.toNat e
        rw [eB8] at this
        simp only [vCs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> (revert this; tn)
    unfold FePostF Layout.FormEvaluateW.PostF at hret1_16
    rw [Field.ESumFormModel.eSum_tval_eq _ _ hbnd, ← hval] at hret1_16
    have hpre' := pre_step (vs := fun k => Model.limbs ((fvals a t g).getD k 0)) hpre
      (v0 := r1 .x10) (v1 := r1 .x11) (fun b hb => hret1_14.getMem_below_next hnM (by omega) id) (by omega) eB eB8
      (by rw [hret1_16.1, hret1_16.2])
  · have hj1 : j + 1 < c := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega), h21, h20]; omega
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, hj1, htZ, hZL, hZn,
      hZf, h60', h50', ⟨hFs, .inr ⟨hFw, hFa, hFn⟩⟩, hBo', P3⟩, g, s, M0, hck, hG, hVB, hPM0, hrs, hK3, hnB, hFP,
      hcF, hpre', ?_, ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x8]; exact h8
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x21, toNat_add_ofNat (by omega), h21]; omega
    · rw [Tactic.rf_get_x20]; exact h20
    · rw [Tactic.rf_get_x24, toNat_add_ofNat (by omega), h24]; omega
    · rw [Tactic.rf_get_x27]; exact h27
    · rw [Tactic.rf_get_x25]; exact h25
    · rw [Tactic.rf_get_x26]; exact h26
    · rw [Tactic.rf_get_x18]; exact h18
    · rw [Tactic.rf_get_x23]; exact h23
  · have hj1 : j + 1 = c := by
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), h21, h20] at this; omega
    refine hok _ _ ⟨⟨⟨rfl, ?_, ?_⟩, h60', ?_, ?_, htZ, hZL, hZn, hZf, h50', hBo', P3⟩, g, s, M0, hck, hG, hVB, hPM0,
      hrs, hK3, by omega, by rw [← hj1]; exact hpre', ?_, ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x27]; exact h27
    · rw [Tactic.rf_get_x25]; exact h25
    · rw [Tactic.rf_get_x26]; exact h26
    · rw [Tactic.rf_get_x18]; exact h18
    · rw [Tactic.rf_get_x23]; exact h23

end Rv64mc.Proof.Bus.TableSumcheckW.Mid

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Mid.x426F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Mid.x426F

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Mid.l7F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Mid.l7F
