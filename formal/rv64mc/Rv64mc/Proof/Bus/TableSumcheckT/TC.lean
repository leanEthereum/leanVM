/-
  Rv64mc.Proof.Bus.TableSumcheckT.TC

  A pass of `table_sumcheck`'s terminal loop, the forms' values' buffer (instructions 372 to 414): the forms `t`'s
  length checked (`handle_error` past `isize`), `alloc(16 cnt)` or dangling, its header at `sp + 0x90`, `reserve`
  (which keeps it: the capacity is already `cnt`), to the forms' loop head (`L7`, instruction 415) or, with no forms,
  to instruction 427 (`S427`).

  ## Main definitions

  * `FormsOk`, `BufOk`, `L7`, `S427`

  ## Main results

  * `forms_ok`, `rs_keep`, `grow_out`, `grow_not`, `next_slot`, `tc_ok`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.TB
import Rv64mc.Proof.Bus.TableSumcheckT.Point

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Layout.FormReprT (FormsT)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`c` `Form`s at `FP`**, as of the entry's memory: each a `FormT`, the block none or a window, aligned, below
    `NEXT`. -/
def FormsOk (env : Env) (m : MachineState) (FP : Word) (c : Nat) : Prop :=
  FormsT env m FP c ∧
    (c = 0 ∨ InWin env FP (24 * c) ∧ FP.toNat % 8 = 0 ∧ FP.toNat + 24 * c ≤ (env.next m).toNat)

/-- **The forms' values' buffer** at `B` for `c` `E`s: none (the dangling `8`), or a window, aligned, allocated since
    the entry after the rows' buffer. -/
def BufOk (env : Env) (m M : MachineState) (RP L B : Word) (c : Nat) : Prop :=
  c = 0 ∧ B = 8#64 ∨ InWin env B (16 * c) ∧ B.toNat % 8 = 0 ∧ (env.next m).toNat ≤ B.toNat ∧
    (L.toNat = 0 ∨ RP.toNat + 48 * L.toNat ≤ B.toNat) ∧ B.toNat + 16 * c ≤ (env.next M).toNat

theorem BufOk.mono {env : Env} {m M X : MachineState} {RP L B : Word} {c : Nat} (h : BufOk env m M RP L B c)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : BufOk env m X RP L B c :=
  h.imp id fun ⟨a, b, d, e, f⟩ => ⟨a, b, d, e, by omega⟩

/-- **The forms `t`** (`t` below `bus_forms`' length), as the code reads its pointer and length. -/
theorem forms_ok {env : Env} {m : MachineState} {q : Word} {k t : Nat} (h : BusFormsT env m q k) (ht : t < k)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    FormsOk env m (m.getMem (q + BitVec.ofNat 64 (24 * t) + 8#64))
      (m.getMem (q + BitVec.ofNat 64 (24 * t) + 16#64)).toNat := by
  obtain ⟨hV, hF⟩ := h.2 t ht
  obtain ⟨hb, hlc, -⟩ := Layout.FormReprT.vecT_buf hV
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hb hF
  refine ⟨hF, ?_⟩
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · exact .inl h0
  · unfold Env.Live at h2
    exact .inr ⟨.inl ⟨h1, by omega⟩, h3, by omega⟩

/-- **After `reserve`** of `k` on a header at `a` of capacity `k` and length `0`: its pointer and length kept. -/
theorem rs_keep {env : Env} {M4 m5 : MachineState} {r r5 : Reg → Word} {a k : Word} (hpost : RsPost env r M4 r5 m5)
    (h10 : r .x10 = a) (h11 : r .x11 = k) (hc : M4.getMem a = k) (hl : M4.getMem (a + 16#64) = 0#64) :
    m5.getMem (a + 8#64) = M4.getMem (a + 8#64) ∧ m5.getMem (a + 16#64) = 0#64 := by
  unfold RsPost at hpost
  obtain ⟨⟨hlen, hkeep, -⟩, -⟩ := hpost
  rw [h10] at hlen hkeep
  rw [h11] at hkeep
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq, hl] at hlen
  rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq, hc, hl] at hkeep
  obtain ⟨-, hpk⟩ := hkeep (by simp)
  rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq] at hpk
  exact ⟨hpk, hlen⟩

/-- `reserve`'s writes on a header at `sp + 0x90`: its capacity and pointer words. -/
theorem grow_out {env : Env} {top : Word} {r : Reg → Word} {X : MachineState} {a : Word}
    (h10 : r .x10 = top + 18446744073709551424#64) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (ha : GrowOut r X a) :
    top.toNat - 192 ≤ a.toNat ∧ a.toNat < top.toNat - 168 := by
  have hl := env.layout
  have e90 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have e98 : (top + 18446744073709551424#64 + 8#64).toNat = top.toNat - 184 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; tn
  simp only [GrowOut, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, h10] at ha
  rcases ha with h | h <;> rw [h] <;> omega

/-- A frame word outside `reserve`'s writes on a header at `sp + 0x90`. -/
theorem grow_not {env : Env} {top c : Word} {r : Reg → Word} {X : MachineState}
    (h10 : r .x10 = top + 18446744073709551424#64) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000)
    (hc : (top + c).toNat + 8 ≤ top.toNat - 192 ∨ top.toNat - 168 ≤ (top + c).toNat) :
    ¬ GrowOut r X (top + c) := fun ha => by
  have := grow_out h10 hlim htop ha
  omega

/-- `NEXT` kept by a store into the frame. -/
theorem next_slot {env : Env} {top a v : Word} {X : MachineState} (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (ha : top.toNat - 336 ≤ a.toNat) : env.next (X.setMem a v) = env.next X := by
  have hl := env.layout
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

set_option hygiene false in
/-- `PM` back through a frame store. -/
local macro "pms" : tactic => `(tactic| refine (pm_slot hC ?_ hlim (by decide) (by decide) (by tn) (by tn)).1)

/-- The forms' loop head (instruction 415), at the form `j` of the `c` at `FP`, the buffer `B`: the rows' pointer
    `x9`, the bound `x19`, the row `x8`, `t` in `x22`, the form's cursor `x21` (its terms' pointer's word) and end
    `x20`, the buffer's cursor `x24`, `c` in `x27`; `B` at `sp + 0x60`, `Z` at `sp + 0x50`; `PM`. -/
def L7 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat) (FP B : Word)
    (c j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x9 = RP ∧ R .x19 = 9223372036854775800#64) ∧
    (R .x8).toNat = RP.toNat + 48 * t ∧ (R .x22).toNat = t ∧ (R .x21).toNat = FP.toNat + 16 + 24 * j ∧
    (R .x20).toNat = FP.toNat + 16 + 24 * c ∧ (R .x24).toNat = B.toNat + 8 + 16 * j ∧ (R .x27).toNat = c ∧
    j < c ∧ t < Z ∧ Z ≤ (regs .x12).toNat ∧ Z ≤ n ∧ Z ≤ (regs .x16).toNat ∧
    M.getMem (top + 18446744073709551376#64) = B ∧ (M.getMem (top + 18446744073709551360#64)).toNat = Z ∧
    FormsOk env m FP c ∧ BufOk env m M RP (regs .x12) B c ∧ PM env ret top regs m W RP n M

/-- Instruction 427 (the forms' values computed): the rows' pointer `x9`, the bound `x19`, the buffer `x12`, `t` in
    `x22`, `c` in `x27`; `Z` at `sp + 0x50`; `PM`. -/
def S427 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat) (B : Word)
    (c : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x9 = RP ∧ R .x19 = 9223372036854775800#64 ∧ R .x12 = B) ∧
    (R .x22).toNat = t ∧ (R .x27).toNat = c ∧ t < Z ∧ Z ≤ (regs .x12).toNat ∧ Z ≤ n ∧
    Z ≤ (regs .x16).toNat ∧
    (M.getMem (top + 18446744073709551360#64)).toNat = Z ∧ BufOk env m M RP (regs .x12) B c ∧
    PM env ret top regs m W RP n M

set_option rv_sym.heap true in
/-- **The forms' values' buffer** (instructions 372 to 414). -/
theorem tc_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needH : Nat} (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need)
    (hnH : 336 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hloop : ∀ FP B c R M, L7 env ret top regs m W RP n Z t FP B c 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩)
    (hnone : ∀ B R M, S427 env ret top regs m W RP n Z t B 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S372 env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 744, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h8, h24, h22, h27, htZ, hZL, hZn, hZf, hP⟩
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
  obtain h0 | ⟨hFw, hFa, -⟩ := hC.forms.1
  · omega
  have hlF := hFw.lt
  have ef : (R .x24).toNat = (regs .x15 + BitVec.ofNat 64 (24 * t)).toNat := by
    rw [h24, toNat_add_ofNat (by omega)]
  have ef' : R .x24 = regs .x15 + BitVec.ofNat 64 (24 * t) := BitVec.eq_of_toNat_eq ef
  have hFo := forms_ok hC.forms (t := t) (by omega) hnm
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have hX := PLift.up hP
  clear hP
  rv_introT hR
  rv_symT hp stop [830, 854] with [hL, hlim] using [hal', hres', hhe]
  all_goals
    have hP := hX.down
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
    refine hnone (m2.getMem (top + 18446744073709551432#64)) _ _ ⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_, htZ, hZL, hZn, hZf,
      ?_, .inl ⟨rfl, hk.1⟩, P2⟩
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
    refine hloop (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64)) (r3 .x10)
      ((m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64)).toNat) _ _ ⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, by omega, htZ, hZL, hZn, hZf, ?_, ?_, hFo, ?_, (pm_slot hC P5 hlim (by decide) (by decide) (by tn)
      (by tn)).1⟩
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
end Rv64mc.Proof.Bus.TableSumcheckT
