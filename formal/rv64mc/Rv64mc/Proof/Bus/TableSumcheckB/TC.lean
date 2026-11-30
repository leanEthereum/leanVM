/-
  Rv64mc.Proof.Bus.TableSumcheckB.TC

  A pass of `table_sumcheck`'s terminal loop with no abort, the forms' values' buffer (instructions 372 to 414):
  `TableSumcheckT.tc_ok` with `alloc`'s and `reserve`'s second contracts and no `handle_error`. The forms `t` are
  `bus_forms[t]`, `nF` of them (`forms_len`, from `Shape.forms`), so the capacity check of `16 nF` bytes passes,
  `alloc` returns a block (never null) within `16 nF + 7` bytes and `reserve(nF)` on the header `(nF, buffer, 0)`
  within `48 nF + 135`: the pass's budget `pT` after the constraints' `39`.

  ## Main definitions

  * `RsPreC`, `RsPostC`: `reserve`'s sealed contract with no abort
  * `L7B`: the forms' loop head with no abort

  ## Main results

  * `rsB_seal`, `rs_budget_of`, `rspreB_of`, `ovf_ok`, `forms_len`, `tc_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.TB

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Spec.Bus (FormsAt)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `PMB` back through a frame store. -/
local macro "pms" : tactic => `(tactic| refine (pmB_slot hC ?_ hlim (by decide) (by decide) (by tn) (by tn)).1)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-! ### `reserve` -/

/-- `Vec<E>::reserve`'s no-abort precondition, sealed. -/
@[irreducible] def RsPreC (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Runtime.ReserveB.ReservePreB env 8 16 regs m

/-- After `Vec<E>::reserve` with no abort, sealed: `RsPost` and its heap use. -/
@[irreducible] def RsPostC (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  RsPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + Runtime.ReserveB.reserveBudget 16 regs m

theorem rsB_seal {p : Lprog (Op Reg) Reg} {j k : Nat} (h : RsW env p j k) :
    HoldsT env p j k (RsPreC env) (RsPostC env) GrowOut := by
  unfold RsPreC RsPostC RsPost
  exact fun Q ret top rest regs m hpre hstop hk =>
    h Q ret top rest regs m hpre hstop fun r' m' ⟨⟨ha', hf, hs', ⟨⟨h1, h2, _⟩, hN⟩⟩, hc⟩ =>
      hk r' m' ⟨⟨ha', hf, hs', ⟨⟨h1, h2⟩, hN⟩⟩, hc⟩

/-- `reserve`'s heap use on a header `(c, ptr, 0)` of `c` more elements. -/
theorem rs_budget_of {X : MachineState} {a cap : Word} {r : Reg → Word} (h10 : r .x10 = a) (hc : X.getMem a = cap)
    (hl : X.getMem (a + 16#64) = 0#64) {c : Nat} (hcap : cap.toNat = c) (h11 : (r .x11).toNat = c) :
    Runtime.ReserveB.reserveBudget 16 r X = 48 * c + 135 := by
  unfold Runtime.ReserveB.reserveBudget
  rw [h10, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq, hc, hl, hcap, h11]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **`reserve`'s no-abort precondition** for a header `(c, ptr, 0)` in the frame below the slots, of `c` more
    elements, the heap holding `48 c + 135` bytes. -/
theorem rspreB_of {M : MachineState} {top a cap ptr : Word} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551280#64) (h10 : r .x10 = a)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (h1 : top.toNat - 336 ≤ a.toNat) (h3 : a.toNat + 136 ≤ top.toNat) (hal : a.toNat % 8 = 0)
    (hc : M.getMem a = cap) (hp : M.getMem (a + 8#64) = ptr) (hl : M.getMem (a + 16#64) = 0#64)
    (hb : BufT env M cap ptr 16) {c : Nat} (hcap : cap.toNat = c) (h11 : (r .x11).toNat = c)
    (hE : env.heapEnd.toNat ≤ 0x78000000) (hfit : (env.next M).toNat + (48 * c + 135) ≤ env.heapEnd.toNat) :
    RsPreC env r M := by
  have h := rspre_of h2 h10 hlim htop h1 h3 hal hc hp hl hb (by omega)
  unfold RsPre at h
  unfold RsPreC Runtime.ReserveB.ReservePreB
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [h10, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq, hc, hl, hcap, h11]
    simp only [BitVec.toNat_ofNat]
    omega
  · unfold Fits
    rw [rs_budget_of h10 hc hl hcap h11]
    exact hfit

/-- The capacity check of `16 x` bytes passes for `x` below `2^28`. -/
theorem ovf_ok {x : Word} (h : x.toNat < 2 ^ 28) :
    BinOp.ult.eval 0#64 (x >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (x <<< 4) = 0#64 := by
  have h1 : BitVec.ult 0#64 (x >>> 60) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.not_lt]
    simp
    omega
  have h2 : BitVec.ult 9223372036854775800#64 (x <<< 4) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.not_lt]
    simp
    omega
  simp only [BinOp.eval, h1, h2]
  rfl

/-- **The forms `t`'s count** is the form powers'. -/
theorem forms_len (hCB : CtxB env top regs m) {t : Nat} (ht : t < zN regs) :
    (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64)).toNat = nF regs := by
  obtain ⟨fs, hfs, hl, -⟩ := hCB.shape.forms t ht
  obtain ⟨ptr, cap, hv, -⟩ := hfs
  have e := hv.len_eq
  rw [Runtime.VecHdrT.vecLen_eq] at e
  rw [e, BitVec.toNat_ofNat, hl]
  exact Nat.mod_eq_of_lt (regs .x30).isLt

/-! ### The buffer -/

/-- The forms' loop head (instruction 415) with no abort: `L7`, `PMB`'s additions, `NEXT` within `cR + (t + 1) pT`,
    the zip's length, the next cursor (`x18`), the forms' count the form powers', the forms `bus_forms[t]`. -/
def L7B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (FP B : Word) (c j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  L7 env ret top regs m W RP n Z t FP B c j R M ∧ RowsX env regs m M RP n ∧ Ground M (tr m top) false ∧
    (env.next M).toNat ≤ (env.next m).toNat + (cR (eqN regs m) (nT regs) + t * pT (nF regs) + pT (nF regs)) ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x18).toNat = ncSum regs m (t + 1) ∧ c = nF regs ∧
    FP = m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64)

set_option rv_sym.heap true in
/-- **The forms' values' buffer with no abort** (instructions 372 to 414). -/
theorem tc_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR : Nat} (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hloop : ∀ FP B c R M, L7B env ret top regs m W RP n Z t FP B c 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩)
    (hnone : ∀ B R M, S427B env ret top regs m W RP n Z t B 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S372B env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 744, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h8, h24, h22, h27, htZ, hZL, hZn, hZf, hP⟩, hRX, hG, hNx, hn, hZ, h18⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hres' := rsB_seal hres
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have hnm := hn0.trans hnM
  obtain h0 | ⟨hFw, hFa, hFn⟩ := hC.forms.1
  · omega
  have hlF := hFw.lt
  have ef : (R .x24).toNat = (regs .x15 + BitVec.ofNat 64 (24 * t)).toNat := by
    rw [h24, toNat_add_ofNat (by omega)]
  have ef' : R .x24 = regs .x15 + BitVec.ofNat 64 (24 * t) := BitVec.eq_of_toNat_eq ef
  have hFo := forms_ok hC.forms (t := t) (by omega) hnm
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have e0 : (regs .x15 + BitVec.ofNat 64 (24 * t)).toNat = (regs .x15).toNat + 24 * t := toNat_add_ofNat (by omega)
  have e16 : (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64).toNat = (regs .x15).toNat + 24 * t + 16 := by
    rw [toNat_add_ofNat (by omega), e0]
  have hcm : M.getMem (R .x24 + 16#64) = m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64) := by
    rw [ef']; exact keep_low hC hx2 hP.1 hnm (by omega) (by rw [e16]; omega)
  have hcN : (M.getMem (R .x24 + 16#64)).toNat = nF regs := by rw [hcm]; exact forms_len hCB (by omega)
  have hr := room hCB hx2 (t := t) (by omega)
  have hpT : pT (nF regs) = 64 * nF regs + 181 := (ts_vals 0 0 (nF regs)).2.2.2.2.2.2.2
  have hcb : (M.getMem (R .x24 + 16#64)).toNat < 2 ^ 28 := by
    rw [hcm]
    have hE := hW.heapEnd_le
    rcases hFo.2 with h | ⟨h, -⟩
    · omega
    · unfold InWin at h; omega
  have hX := PLift.up (And.intro hP (And.intro hRX hG))
  clear hP hRX hG
  rv_introT hR
  rv_symT hp stop [830, 854] with [hL, hlim] using [hal, hres']
  · exact absurd (ovf_ok hcb) hc
  all_goals
    obtain ⟨hP, hRX, hG⟩ := hX.down
    have hRo := hP.2.2.2.1
    have hge := hW.next_ge
    have hE := hW.heapEnd_le
  all_goals obtain ⟨hs16, h16c⟩ := ovf16 hc_1
  · have e := congrArg BitVec.toNat hc
    rw [hs16] at e
    simp only [BitVec.toNat_ofNat] at e
    refine rspreB_of (cap := 0#64) (ptr := 8#64) (a := top + 18446744073709551424#64) (c := 0)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (.inl rfl) rfl ?_ hE ?_
    · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
        MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
        MachineState.getMem_setMem_eq]
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega
    · rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn),
        next_slot hlim (by tn)]
      omega
  · have e := congrArg BitVec.toNat hc_2
    rw [hs16] at e
    simp only [BitVec.toNat_ofNat] at e
    obtain ⟨P2, rd2⟩ := pmB_call (ret := ret) (W := W) (RP := RP) (n := n) hC
      (by pms; pms; pms; pms; pms; exact ⟨hP, hRX, hG⟩) hlim
      hret2_14 hret2_17 hret2_15
      (fun a ha => grow_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim
        hW.top_le ha) keep2_1 hx2
    unfold RsPostC at hret2_16
    obtain ⟨hrs, hnb⟩ := hret2_16
    rw [rs_budget_of (a := top + 18446744073709551424#64) (cap := 0#64) (c := 0)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
        MachineState.getMem_setMem_eq]) rfl
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega)] at hnb
    rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn),
      next_slot hlim (by tn)] at hnb
    have hk := rs_keep (a := top + 18446744073709551424#64) (k := M.getMem (R .x24 + 16#64)) hrs
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
          exact ‹M.getMem (R .x24 + 16#64) = 0#64›.symm)
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq])
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq] at hk
    refine hnone (m2.getMem (top + 18446744073709551432#64)) _ _ ⟨⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_, htZ, hZL, hZn, hZf,
      ?_, .inl ⟨rfl, hk.1⟩, P2.1⟩, ⟨P2.2.2, by omega⟩, P2.2.1, hn, hZ, ?_, by omega⟩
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
    · rw [Tactic.rf_get_x18]; exact h18
  · exfalso
    have e := congrArg BitVec.toNat ‹M.getMem (R .x24 + 16#64) <<< 4 = 0#64›
    rw [hs16] at e
    exact hc (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat] at e ⊢; omega))
  · rw [hs16]; exact h16c
  · simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hs16]
    omega
  · exfalso
    rw [hc] at hret3_16
    simp only [BitVec.toNat_ofNat] at hret3_16
    omega
  · rw [hs16] at hret3_18
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs16]
      at hret3_19
    refine rspreB_of (cap := M.getMem (R .x24 + 16#64)) (ptr := r3 .x10) (a := top + 18446744073709551424#64)
      (c := nF regs) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (.inr ⟨by omega, ?_, hret3_17⟩) hcN ?_ hE ?_
    · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
        MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
        MachineState.getMem_setMem_eq]
    · unfold Env.Live
      rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)]
      omega
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hcN
    · rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)]
      omega
  · exact absurd (by rw [‹M.getMem (R .x24 + 16#64) = 0#64›]; rfl) hc_2
  · rw [hs16] at hret3_18
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs16]
      at hret3_19
    obtain ⟨P3, rd3⟩ := pmB_call (ret := ret) (W := W) (RP := RP) (n := n) hC (by pms; exact ⟨hP, hRX, hG⟩) hlim
      hret3_14 hret3_20 hret3_15 (fun _ h => h.elim) (fun a h _ => keep3_1 a h) hx2
    obtain ⟨P5, rd5⟩ := pmB_call (ret := ret) (W := W) (RP := RP) (n := n) hC (by pms; pms; pms; pms; exact P3) hlim
      hret5_14 hret5_17 hret5_15 (fun a ha => grow_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte]) hlim hW.top_le ha) keep5_1 hx2
    unfold RsPostC at hret5_16
    obtain ⟨hrs, hnb⟩ := hret5_16
    rw [rs_budget_of (a := top + 18446744073709551424#64) (cap := M.getMem (R .x24 + 16#64)) (c := nF regs)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
        MachineState.getMem_setMem_eq]) hcN
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hcN)] at hnb
    rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)] at hnb
    have hk := rs_keep (a := top + 18446744073709551424#64) (k := M.getMem (R .x24 + 16#64)) hrs
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq])
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have e8 : (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64).toNat = (regs .x15).toNat + 24 * t + 8 := by
      rw [toNat_add_ofNat (by omega), e0]
    have hfm : M.getMem (R .x24 + 8#64) = m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64) := by
      rw [ef']; exact keep_low hC hx2 hP.1 hnm (by omega) (by rw [e8]; omega)
    have hcz : (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64)).toNat ≠ 0 := fun h =>
      hc (by rw [hcm]; exact BitVec.eq_of_toNat_eq h)
    obtain ⟨-, hFP⟩ := id hFo
    obtain h0 | ⟨-, -, hFPn⟩ := hFP
    · exact absurd h0 hcz
    have hcN' := hcN
    rw [hcm] at hs16 h16c hret3_18 hret3_19 hcN'
    have hn3 := hret3_14.1
    have hn5 := hret5_14.1
    rw [next_slot hlim (by tn)] at hn3
    rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)] at hn5
    have hnX := P5.1.1.1.1.2.1
    have hRL := hRo.1
    obtain ⟨P6, n6⟩ := pmB_slot (c := 18446744073709551376#64) (v := MachineState.getMem m5
      (top + 18446744073709551432#64)) hC P5 hlim (by decide) (by decide)
      (by tn) (by tn)
    refine hloop (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64)) (r3 .x10)
      ((m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64)).toNat) _ _ ⟨⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, by omega, htZ, hZL, hZn, hZf, ?_, ?_, hFo, ?_, P6.1⟩, P6.2.1, P6.2.2, by rw [n6]; omega, hn, hZ, ?_, hcN',
      rfl⟩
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
    · rw [Tactic.rf_get_x18]; exact h18

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.tc_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.tc_okB
