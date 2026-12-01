/-
  Rv64mc.Proof.Bus.TableSumcheckT.TD

  A pass of `table_sumcheck`'s terminal loop, the forms' values (instructions 415 to 426): per form `j`,
  `Form::evaluate` on the row's values and its two stores into the buffer (`l7`, by `Total.loop` with the forms left),
  to instruction 426 (`S426`), then 427 (`x426_ok`). `Form::evaluate`'s precondition (`fepre_of`) comes from the
  form's `FormT` on the entry's memory, which every later memory keeps below the entry's `NEXT` (`keep_low`).

  ## Main definitions

  * `FePre`, `S426`

  ## Main results

  * `fe_seal`, `fepre_of`, `x426_ok`, `l7`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.TC
import Rv64mc.Proof.Layout.FormEvaluateT

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `Form::evaluate`'s precondition, sealed. -/
@[irreducible] def FePre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Layout.FormEvaluateT.PreT env regs m

theorem fe_seal {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : Layout.FormEvaluateT.specT env p j n) :
    HoldsT env p j n (FePre env) (fun _ _ _ _ => True) (Stop := AbortStop) := by
  unfold FePre; exact h

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **`Form::evaluate`'s precondition** at the form `f` (a `FormT` of the entry's memory, below its `NEXT`), the
    column a table of `E`s. -/
theorem fepre_of (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hB : BaseM env ret top regs m M)
    (hnm : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) {f : Word}
    (hF : FormT env m f) (hfl : f.toNat + 24 ≤ (env.next m).toNat) {r : Reg → Word}
    (h10 : r .x10 = M.getMem (f + 8#64)) (h11 : r .x11 = M.getMem (f + 16#64))
    (hT : Rv64mc.Proof.Field.ESumWinT.TabW env (r .x12) (r .x13)) : FePre env r M := by
  have hl := env.layout
  have hnM := hB.1.1.1
  have kl : ∀ a : Word, a.toNat < (env.next m).toNat → M.getMem a = m.getMem a :=
    fun a ha => keep_low hC hx2 hB hnm hlim ha
  have e8 : (f + 8#64).toNat = f.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (f + 16#64).toNat = f.toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨hV, hTs⟩ := hF
  obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hV
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hb hTs
  have k10 : r .x10 = m.getMem (f + 8#64) := h10.trans (kl _ (by omega))
  have k11 : r .x11 = m.getMem (f + 16#64) := h11.trans (kl _ (by omega))
  unfold FePre Layout.FormEvaluateT.PreT
  rw [k10, k11]
  refine ⟨?_, fun j hj => ?_, hT⟩
  · rcases hb with h0 | ⟨h1, h2, h3⟩
    · exact .inl h0
    · unfold Env.Live at h2
      refine .inr ⟨.inl ⟨h1, by omega⟩, h3, .inl (by omega), by have := env.heapEnd.isLt; omega⟩
  · rcases hb with h0 | ⟨h1, h2, h3⟩
    · omega
    unfold Env.Live at h2
    have ej : (m.getMem (f + 8#64) + BitVec.ofNat 64 (40 * j)).toNat = (m.getMem (f + 8#64)).toNat + 40 * j :=
      toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
    have ej8 : (m.getMem (f + 8#64) + BitVec.ofNat 64 (40 * j) + 8#64).toNat =
        (m.getMem (f + 8#64)).toNat + 40 * j + 8 := by
      rw [toNat_add_ofNat (by have := env.heapEnd.isLt; omega), ej]
    have ej16 : (m.getMem (f + 8#64) + BitVec.ofNat 64 (40 * j) + 16#64).toNat =
        (m.getMem (f + 8#64)).toNat + 40 * j + 16 := by
      rw [toNat_add_ofNat (by have := env.heapEnd.isLt; omega), ej]
    rw [kl _ (by omega), kl _ (by omega)]
    obtain ⟨hb', -, -⟩ := Layout.FormReprT.vecT_buf (hTs j hj)
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hb'
    rcases hb' with h0 | ⟨g1, g2, g3⟩
    · exact .inl h0
    · unfold Env.Live at g2
      exact .inr ⟨.inl ⟨g1, by omega⟩, g3⟩

/-- Instruction 426 (after the last form): `S427` but the buffer `B` at `sp + 0x60` instead of in `x12`. -/
def S426 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat) (B : Word)
    (c : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x9 = RP ∧ R .x19 = 9223372036854775800#64) ∧
    M.getMem (top + 18446744073709551376#64) = B ∧ (R .x22).toNat = t ∧ (R .x27).toNat = c ∧ t < Z ∧
    Z ≤ (regs .x12).toNat ∧ Z ≤ n ∧ Z ≤ (regs .x16).toNat ∧
    (M.getMem (top + 18446744073709551360#64)).toNat = Z ∧ BufOk env m M RP (regs .x12) B c ∧
    PM env ret top regs m W RP n M

set_option rv_sym.heap true in
/-- **The buffer reloaded** (instruction 426). -/
theorem x426_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) {W RP : Word} {n Z t : Nat} {B : Word} {c : Nat}
    (hok : ∀ R M, S427 env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S426 env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 852, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h60, h22, h27, htZ, hZL, hZn, hZf, h50, hBo, hP⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hc0 := hP.1.1.2.1
  have hX := PLift.up (And.intro hBo hP)
  have htop := hW.top_le
  clear hBo hP
  rv_introT hR
  rv_symT hp stop [854] with [hlim]
  refine hok _ _ ⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, htZ, hZL, hZn, hZf, h50, hX.down.1, hX.down.2⟩
  · rw [Tactic.rf_get_x9]
  · rw [Tactic.rf_get_x19]
  · rw [Tactic.rf_get_x12]; exact h60
  · rw [Tactic.rf_get_x22]; exact h22
  · rw [Tactic.rf_get_x27]; exact h27

set_option rv_sym.heap true in
/-- **The forms' loop**, from its head: one form's value, back to the head or on to instruction 427. -/
theorem l7 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 336 + needF ≤ need)
    (hfe : Layout.FormEvaluateT.specT env p L.evaluate.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat} {FP B : Word} {c : Nat}
    (hok : ∀ R M, S426 env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 852, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = c - j ∧ L7 env ret top regs m W RP n Z t FP B c j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = c - j ∧ L7 env ret top regs m W RP n Z t FP B c j R M)
    fun k R M ⟨j, hk, hI⟩ ih => ?_
  obtain ⟨hR, h8, h22, h21, h20, h24, h27, hj, htZ, hZL, hZn, hZf, h60, h50, hFo, hBo, hP⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hfe' := fe_seal hfe
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have hnm := hn0.trans hnM
  have hRo := hP.2.2.2.1
  obtain ⟨-, hRw, hRa⟩ := hRo.win (j := t) (by omega)
  have hlR := hRw.lt
  obtain ⟨hFs, hFw⟩ := hFo
  obtain h0 | ⟨hFw, hFa, hFn⟩ := hFw
  · omega
  have hlF := hFw.lt
  obtain h0 | ⟨hBw, hBa, hB1, hB2, hB3⟩ := hBo
  · exact absurd h0.1 (by omega)
  have hlB := hBw.lt
  have ea : (R .x8 + 32#64).toNat = RP.toNat + (48 * t + 32) := by rw [toNat_add_ofNat (by omega), h8]; omega
  have eb : (R .x8 + 40#64).toNat = RP.toNat + (48 * t + 40) := by rw [toNat_add_ofNat (by omega), h8]; omega
  have ef8 : (R .x21 + 18446744073709551608#64).toNat = FP.toNat + (24 * j + 8) := by tn
  have ef16 : (R .x21).toNat = FP.toNat + (24 * j + 16) := by omega
  have eB : (R .x24 + 18446744073709551608#64).toNat = B.toNat + 16 * j := by tn
  have eB8 : (R .x24).toNat = B.toNat + (16 * j + 8) := by omega
  have hX := PLift.up hP
  clear hP
  rv_introT hR
  rv_symT hp stop [830, 852] with [hL, hlim] using [hfe']
  all_goals have hP := hX.down
  · have efj : (FP + BitVec.ofNat 64 (24 * j)).toNat = FP.toNat + 24 * j := toNat_add_ofNat (by omega)
    have a8 : R .x21 + 18446744073709551608#64 = FP + BitVec.ofNat 64 (24 * j) + 8#64 :=
      BitVec.eq_of_toNat_eq (by rw [ef8, toNat_add_ofNat (by omega), efj]; omega)
    have a16 : R .x21 = FP + BitVec.ofNat 64 (24 * j) + 16#64 :=
      BitVec.eq_of_toNat_eq (by rw [ef16, toNat_add_ofNat (by omega), efj]; omega)
    refine fepre_of hC hx2 hP.1 hnm (by omega) (hFs j hj) (by rw [efj]; omega) ?_ ?_ ?_
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, a8]
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, a16]
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      exact (row_slice (j := t) hRo (by omega) hnM (by rw [ea]; omega) (by rw [eb]; omega)).1
  all_goals
    obtain ⟨P1, -⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC hP hlim hret1_14 hret1_16 hret1_15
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
  · have hj1 : j + 1 < c := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega), h21, h20]; omega
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, hj1, htZ, hZL, hZn,
      hZf, h60', h50', ⟨hFs, .inr ⟨hFw, hFa, hFn⟩⟩, hBo', P3⟩
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x8]; exact h8
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x21, toNat_add_ofNat (by omega), h21]; omega
    · rw [Tactic.rf_get_x20]; exact h20
    · rw [Tactic.rf_get_x24, toNat_add_ofNat (by omega), h24]; omega
    · rw [Tactic.rf_get_x27]; exact h27
  · have hj1 : j + 1 = c := by
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), h21, h20] at this; omega
    refine hok _ _ ⟨⟨rfl, ?_, ?_⟩, h60', ?_, ?_, htZ, hZL, hZn, hZf, h50', hBo', P3⟩
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x27]; exact h27

end Rv64mc.Proof.Bus.TableSumcheckT
