/-
  Rv64mc.Proof.Bus.BusBalW.Block.P8

  The block's end with values (template labels 763 to 781, then 674, or 782 to 794): `BusBalT.b1_5b` again,
  `Form::evaluate` of the constant form over the owner's table's padding through `FormEvaluateWE.EvalF` (its terms
  as the code reads them, `ESumFormModel.termsW`, by `FormIdxGlue.termDataE_of_formIn`; its value
  `formEvaluateRust` by `ESumFormModel.eSum_tval_eq`), plus one (`x10 ^ 1`, `limbs_add_one`), times the block's
  weight (`E::mul`), added into the sum in `x19`, `x18` (`limbs_add_xor`); after the last block, `known` plus the
  sum in `x22`, `x21`, that block the last (`j + 1 = cnt`). The calls write nothing of the caller's (`KC`).

  ## Main results

  * `limbs_add_xor`, `limbs_add_one`, `fe_preF`, `b1_5bg`
-/

import Rv64mc.Proof.Bus.BusBalW.Block.P7
import Rv64mc.Proof.Bus.TableSumcheckW.Mid.TD

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Field.ESumFormModel (termsW)
open Rv64mc.Proof.Bus.TableSumcheckW.Mid (FePreF FePostF fe_sealF formIn_q termDataE_move)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open LeanVM.Parameters (E)
open LeanVM.Protocol.Verifier (Form BusBlock)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **A sum's limbs** are the xor of the limbs. -/
theorem limbs_add_xor (b f : E) :
    Model.limbs (b + f) = ((Model.limbs b).1 ^^^ (Model.limbs f).1, (Model.limbs b).2 ^^^ (Model.limbs f).2) := by
  rw [← Model.eAdd_eq]; rfl

/-- **Plus one**: the low limb's low bit flipped. -/
theorem limbs_add_one (e : E) : Model.limbs (e + 1) = ((Model.limbs e).1 ^^^ 1#64, (Model.limbs e).2) := by
  rw [limbs_add_xor, Model.limbs_one]
  simp [Model.eOne]

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`Form::evaluate`'s functional precondition at label 770**: the constant form's terms (a `self` value), the
    owner's table's padding (at the entry, kept). -/
theorem fe_preF {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt lo : Word} {ts : List (List Nat × E)}
    {tb : Model.TableRust} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h : GMem env ret top regs m k M1 t1 t2 t3 cnt j M)
    (ho : (OWm top k M1 j m).toNat < (m.getMem (regs .x11 + 16#64)).toNat) (hSV : SelfV env lo (CC top) M ts)
    (htb : Spec.Bus.TableAt env m (TB top regs k M1 j m) tb) {R : Reg → Word}
    (h2 : R .x2 = top + 18446744073709550464#64) (h10 : R .x10 = vecPtr M (CC top))
    (h11 : R .x11 = vecLen M (CC top)) (h12 : R .x12 = M.getMem (TB top regs k M1 j m + 8#64))
    (h13 : R .x13 = M.getMem (TB top regs k M1 j m + 16#64)) :
    FePreF env (termsW ⟨ts⟩) (tb.padding.map Model.limbs) R M := by
  have hpre := fe_pre hC hlim h ho h2 h10 h11 h12 h13
  obtain ⟨-, -, -, -, e8, e16⟩ := tb_at hC hlim h ho
  obtain ⟨htd, hlen⟩ := Layout.FormIdxGlue.termDataE_of_formIn (top := BitVec.allOnes 64) hSV.1 (le_refl _)
  have htdM := termDataE_move (top' := R .x2) htd (formIn_q hSV.1) ⟨le_refl _, fun _ _ => rfl⟩
  obtain ⟨-, -, ptr, cap, hv, hl⟩ := htb
  simp only [Layouts.Table.padding, BitVec.add_zero] at hv
  have ep : vecPtr m (TB top regs k M1 j m) = ptr := hv.ptr_eq
  have el : vecLen m (TB top regs k M1 j m) = BitVec.ofNat 64 (tb.padding.map Model.limbs).length := hv.len_eq
  have hl' : ptr.toNat + Layouts.E.byteSize * (tb.padding.map Model.limbs).length ≤ (env.next m).toNat := hl
  have hnm := h.1.1.1.1.1.1
  have hnx := (env.next m).isLt
  unfold FePreF Layout.FormEvaluateWE.PreF
  rw [h12, e8, ep, h13, e16, el]
  refine ⟨hpre, by rw [h11, hlen], by rw [h10]; exact htdM, ?_, rfl, ?_⟩
  · refine hv.elems.keep fun b hb => base_m hC hlim h.1.1.1 ?_
    unfold InRange at hb
    simp only [Layouts.E.byteSize, List.length_map] at hb hl'
    omega
  · simp only [Layouts.E.byteSize, List.length_map] at hl' ⊢
    exact ⟨.inl (by omega), by omega⟩

set_option rv_sym.heap true in
/-- **The block's end with values** (labels 763 to 781, then 674, or 782 to 794). -/
theorem b1_5bg (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nM nF : Nat} (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx nM)
    (hev : Layout.FormEvaluateWE.EvalF env p L.form_Evaluate.idx nF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat) (lo : Word)
    (bf : Form) (tb : Model.TableRust) (c s known : E) (M : MachineState) (hSV : SelfV env lo (CC top) M bf.terms)
    (hbf : ∀ t ∈ bf.terms, ∀ i ∈ t.1, i < 2 ^ 64) (htb : Spec.Bus.TableAt env m (TB top regs k M1 j m) tb)
    (hk0 : M.getMem (top + 18446744073709550480#64) = (Model.limbs known).1)
    (hk1 : M.getMem (top + 18446744073709550488#64) = (Model.limbs known).2)
    (hloop : ∀ R X, BLInv env ret top regs m k M1 t1 t2 t3 cnt (j + 1) R X → KC env top M X →
      R .x19 = (Model.limbs (s + c * (Model.formEvaluateRust bf tb.padding + 1))).1 →
      R .x18 = (Model.limbs (s + c * (Model.formEvaluateRust bf tb.padding + 1))).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, X⟩)
    (htail : ∀ R X, TlInv env ret top regs m k M1 t1 t2 t3 R X → KC env top M X → j + 1 = cnt.toNat →
      R .x22 = (Model.limbs (known + (s + c * (Model.formEvaluateRust bf tb.padding + 1)))).1 →
      R .x21 = (Model.limbs (known + (s + c * (Model.formEvaluateRust bf tb.padding + 1)))).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, X⟩) :
    ∀ R, BHInv env ret top regs m k M1 t1 t2 t3 cnt j R M → R .x19 = (Model.limbs s).1 →
      R .x18 = (Model.limbs s).2 → R .x10 = (Model.limbs c).1 → R .x11 = (Model.limbs c).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, M⟩ := by
  intro R ⟨h2, h8, hk3, h24, h23, h20, h9, ho, h22, h21, hG⟩ h19 h18 h10 h11
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hev' := fe_sealF hev (termsW ⟨bf.terms⟩) (tb.padding.map Model.limbs)
  obtain ⟨b1, b2, b3, -, -, -⟩ := tb_at hC hlim hG ho
  have hB := hG.1.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 (j + 1) ∧
      R .x23 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧ R .x9 = TB top regs k M1 j m ∧
      R .x22 = vecPtr M (CC top) ∧ R .x21 = vecLen M (CC top) ∧ R .x19 = (Model.limbs s).1 ∧
      R .x18 = (Model.limbs s).2 ∧ R .x10 = (Model.limbs c).1 ∧ R .x11 = (Model.limbs c).2 :=
    ⟨h2, h8, h24, h23, h20, h9, h22, h21, h19, h18, h10, h11⟩
  have hX := PLift.up (And.intro hG (And.intro ho (And.intro hSV (And.intro htb (And.intro hk0 hk1)))))
  clear hB h2 h8 h24 h23 h20 h9 h22 h21 hG ho hSV htb hk0 hk1 h19 h18 h10 h11
  generalize hTd : TB top regs k M1 j m = T at hR b1 b2 b3
  have htw : 0x10000000 ≤ T.toNat ∧ T.toNat + 80 ≤ 0x78000000 := ⟨b1, by have := hW.heapEnd_le; omega⟩
  clear b1 b2
  generalize hBd : BB top k M1 j = B at hR
  generalize hpd : vecPtr M (CC top) = cp at hR
  generalize hld : vecLen M (CC top) = cl at hR
  rv_introT hR
  rv_symT hp stop [1348, 1588] with [hL, hlim, hnM, hnF] using [hmul, hev']
  all_goals subst hTd hBd hpd hld
  · refine fe_preF hC hlim hX.down.1 hX.down.2.1 hX.down.2.2.1 hX.down.2.2.2.1 ?_ ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, reduceCtorEq, ite_false]
  all_goals
    obtain ⟨g1, -, -⟩ := gmem_none hC hlim hX.down.1 hret1_14 hret1_17 hret1_15 keep1_1
    obtain ⟨⟨⟨hD2, hS2, hL2, -, -, -⟩, -⟩, -, -⟩ := gmem_none hC hlim g1 hret2_14 hret2_18 hret2_15 keep2_1
    have k1 := (dmem_none hC.tO hlim hX.down.1.1.1 hret1_14 hret1_17 hret1_15 keep1_1).2
    have k2 := (dmem_none hC.tO hlim g1.1.1 hret2_14 hret2_18 hret2_15 keep2_1).2
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have hKC := (kc_call hret1_14 k1).trans (kc_call hret2_14 k2)
    obtain ⟨⟨⟨-, -, hK, -⟩, hS, hL, hj, hc1, hc2⟩, -⟩ := hX.down.1
    have hv : r1 .x10 = (Model.limbs (Model.formEvaluateRust bf tb.padding)).1 ∧
        r1 .x11 = (Model.limbs (Model.formEvaluateRust bf tb.padding)).2 := by
      unfold FePostF Layout.FormEvaluateW.PostF at hret1_16
      rw [Field.ESumFormModel.eSum_tval_eq _ _ hbf] at hret1_16
      exact hret1_16
    have hm : Model.eMul ((Model.limbs c).1, (Model.limbs c).2) (r1 .x10 ^^^ 1#64, r1 .x11) =
        Model.limbs (c * (Model.formEvaluateRust bf tb.padding + 1)) := by
      rw [hv.1, hv.2, ← limbs_add_one, Prod.mk.eta, Model.eMul_eq]
  · refine hloop _ _ ⟨rfl, rfl, rfl, hk3, rfl, ?_, ?_, hc1, hc2, hD2, hS2, hL2⟩ hKC ?_ ?_
    · simp only [Tactic.rf_get_x13]; exact hL.1
    · rw [hL.2.2.2.2.2.2] at hc
      by_contra hn
      exact hc (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; have := cnt.isLt; omega))
    · simp only [Tactic.rf_get_x19]
      rw [hm, limbs_add_xor]
      exact BitVec.xor_comm _ _
    · simp only [Tactic.rf_get_x18]
      rw [hm, limbs_add_xor]
      exact BitVec.xor_comm _ _
  · refine htail _ _ ⟨rfl, rfl, rfl, hk3, ?_, ?_, ?_, ?_, hD2, hS2⟩ hKC ?_ ?_ ?_
    · simp only [Tactic.rf_get_x10]; exact hS.2.2.2.1
    · simp only [Tactic.rf_get_x11]; exact hS.2.1
    · simp only [Tactic.rf_get_x13]; exact hS.2.2.1
    · simp only [Tactic.rf_get_x9]; exact hK.1 _ (by tn) (by tn)
    · rw [hL.2.2.2.2.2.2] at hc
      have e := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at e
      have := cnt.isLt
      omega
    · simp only [Tactic.rf_get_x22]
      rw [hX.down.2.2.2.2.1, hm, limbs_add_xor known, limbs_add_xor s]
      dsimp only
      ac_rfl
    · simp only [Tactic.rf_get_x21]
      rw [hX.down.2.2.2.2.2, hm, limbs_add_xor known, limbs_add_xor s]
      dsimp only
      ac_rfl

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.b1_5bg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.b1_5bg
