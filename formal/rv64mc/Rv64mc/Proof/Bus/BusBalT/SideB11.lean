/-
  Rv64mc.Proof.Bus.BusBalT.SideB11

  The block's end (template labels 763 to 781, then 674 or 782 to 794): `Form::evaluate` of the constant form over
  the owner's table's padding (`FormEvaluateT`: the constant form's terms from its `FormT`, the padding from the
  `Layout` at the entry, `fe_pre`), `E::mul`, the accumulators; back to the block loop's head with `BLInv (j + 1)`,
  or, after the last block, the tail's join `TlInv`.

  ## Main definitions

  * `FEPre`

  ## Main results

  * `tb_at`, `fe_pre`, `b1_5b`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB10

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT TermsT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- `Form::evaluate`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def FEPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Layout.FormEvaluateT.PreT env regs m

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The owner's table** at the entry: in the heap, below `NEXT` at the entry, aligned, its padding a vector of
    `E`s read alike in `M`. -/
theorem tb_at {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : GMem env ret top regs m k M1 t1 t2 t3 cnt j M)
    (ho : (OWm top k M1 j m).toNat < (m.getMem (regs .x11 + 16#64)).toNat) :
    0x10000000 ≤ (TB top regs k M1 j m).toNat ∧ (TB top regs k M1 j m).toNat + 80 ≤ (env.next m).toNat ∧
      (TB top regs k M1 j m).toNat % 8 = 0 ∧ VecT env m (TB top regs k M1 j m) 16 ∧
      M.getMem (TB top regs k M1 j m + 8#64) = vecPtr m (TB top regs k M1 j m) ∧
      M.getMem (TB top regs k M1 j m + 16#64) = vecLen m (TB top regs k M1 j m) := by
  obtain ⟨-, -, -, ⟨hV, hT⟩, -⟩ := hC.lay
  rw [← Runtime.VecHdrT.vecLen_eq] at ho
  have hb := (Layout.FormReprT.vecT_buf hV).1
  have hnx := (env.next m).isLt
  rcases hb with h0 | ⟨b1, b2, b3⟩
  · omega
  unfold Env.Live at b2
  have hV' := hT _ ho
  rw [Runtime.VecHdrT.vecPtr_eq] at hV' b1 b2 b3
  have e : (TB top regs k M1 j m).toNat = (m.getMem (regs .x11 + 8#64)).toNat + 80 * (OWm top k M1 j m).toNat :=
    toNat_add_ofNat (by omega)
  have e8 : (TB top regs k M1 j m + 8#64).toNat = (TB top regs k M1 j m).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (TB top regs k M1 j m + 16#64).toNat = (TB top regs k M1 j m).toNat + 16 :=
    toNat_add_ofNat (by omega)
  refine ⟨by omega, by omega, by omega, hV', ?_, ?_⟩
  · rw [Runtime.VecHdrT.vecPtr_eq]; exact base_m hC hlim h.1.1.1 (by omega)
  · rw [Runtime.VecHdrT.vecLen_eq]; exact base_m hC hlim h.1.1.1 (by omega)

/-- **`Form::evaluate`'s precondition**: the constant form's terms, the owner's table's padding. -/
theorem fe_pre {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : GMem env ret top regs m k M1 t1 t2 t3 cnt j M)
    (ho : (OWm top k M1 j m).toNat < (m.getMem (regs .x11 + 16#64)).toNat) {R : Reg → Word}
    (h2 : R .x2 = top + 18446744073709550464#64) (h10 : R .x10 = vecPtr M (CC top))
    (h11 : R .x11 = vecLen M (CC top)) (h12 : R .x12 = M.getMem (TB top regs k M1 j m + 8#64))
    (h13 : R .x13 = M.getMem (TB top regs k M1 j m + 16#64)) : Layout.FormEvaluateT.PreT env R M := by
  obtain ⟨-, -, -, hV, e8, e16⟩ := tb_at hC hlim h ho
  have hFC := h.2
  have hnM := h.1.1.1.1.1.2.1
  have hnx := (env.next M).isLt
  unfold Layout.FormEvaluateT.PreT
  rw [h2, h10, h11, h12, h13, e8, e16]
  refine ⟨?_, fun t ht => ?_, ?_⟩
  · rcases (Layout.FormReprT.vecT_buf hFC.1).1 with h0 | ⟨b1, b2, b3⟩
    · exact .inl h0
    · unfold Env.Live at b2
      exact .inr ⟨.inl ⟨b1, by omega⟩, b3, .inl (by omega), by omega⟩
  · rcases (Layout.FormReprT.vecT_buf (hFC.2 t ht)).1 with h0 | ⟨b1, b2, b3⟩
    · left; rw [← Runtime.VecHdrT.vecLen_eq]; exact h0
    · unfold Env.Live at b2
      right
      rw [← Runtime.VecHdrT.vecLen_eq, ← Runtime.VecHdrT.vecPtr_eq]
      exact ⟨.inl ⟨b1, by have := (env.next M).isLt; omega⟩, b3⟩
  · rcases (Layout.FormReprT.vecT_buf hV).1 with h0 | ⟨b1, b2, b3⟩
    · exact .inl h0
    · unfold Env.Live at b2
      exact .inr ⟨.inl ⟨b1, by have := h.1.1.1.1.1.1; omega⟩, b3⟩

set_option rv_sym.heap true in
/-- **The block's end** (labels 763 to 781, then 674, or 782 to 794). -/
theorem b1_5b (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nM nF : Nat} (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx nM) (hev : Layout.FormEvaluateT.specT env p L.form_Evaluate.idx nF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hloop : ∀ R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩)
    (htail : ∀ R M, TlInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BHInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hk3, h24, h23, h20, h9, ho, h22, h21, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hev' : HoldsT env p L.form_Evaluate.idx nF (FEPre env) (fun _ _ _ _ => True) (Stop := AbortStop) := by
    unfold FEPre; exact hev
  obtain ⟨b1, b2, b3, -, -, -⟩ := tb_at hC hlim hG ho
  have hB := hG.1.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 (j + 1) ∧
      R .x23 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧ R .x9 = TB top regs k M1 j m ∧
      R .x22 = vecPtr M (CC top) ∧ R .x21 = vecLen M (CC top) := ⟨h2, h8, h24, h23, h20, h9, h22, h21⟩
  have hX := PLift.up (And.intro hG ho)
  clear hB h2 h8 h24 h23 h20 h9 h22 h21 hG ho
  generalize hTd : TB top regs k M1 j m = T at hR b1 b2 b3
  have htw : 0x10000000 ≤ T.toNat ∧ T.toNat + 80 ≤ 0x78000000 := ⟨b1, by have := hW.heapEnd_le; omega⟩
  clear b1 b2
  generalize hBd : BB top k M1 j = B at hR
  generalize hpd : vecPtr M (CC top) = cp at hR
  generalize hld : vecLen M (CC top) = cl at hR
  rv_introT hR
  rv_symT hp stop [1348, 1588] with [hL, hlim, hnM, hnF] using [hmul, hev']
  all_goals subst hTd hBd hpd hld
  · unfold FEPre
    refine fe_pre hC hlim hX.down.1 hX.down.2 ?_ ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, reduceCtorEq, ite_false]
  all_goals
    obtain ⟨g1, -, -⟩ := gmem_none hC hlim hX.down.1 hret1_14 hret1_16 hret1_15 keep1_1
    obtain ⟨⟨⟨hD2, hS2, hL2, -, -, -⟩, -⟩, -, -⟩ := gmem_none hC hlim g1 hret2_14 hret2_18 hret2_15 keep2_1
    obtain ⟨⟨⟨⟨-, -, hK, -⟩, hS, hL, hj, hc1, hc2⟩, -⟩, -⟩ := hX.down
  · refine hloop _ _ ⟨rfl, rfl, rfl, hk3, rfl, ?_, ?_, hc1, hc2, hD2, hS2, hL2⟩
    · simp only [Tactic.rf_get_x13]; exact hL.1
    · rw [hL.2.2.2.2.2.2] at hc
      by_contra hn
      exact hc (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; have := cnt.isLt; omega))
  · refine htail _ _ ⟨rfl, rfl, rfl, hk3, ?_, ?_, ?_, ?_, hD2, hS2⟩
    · simp only [Tactic.rf_get_x10]; exact hS.2.2.2.1
    · simp only [Tactic.rf_get_x11]; exact hS.2.1
    · simp only [Tactic.rf_get_x13]; exact hS.2.2.1
    · simp only [Tactic.rf_get_x9]; exact hK.1 _ (by tn) (by tn)

end Rv64mc.Proof.Bus.BusBalT
