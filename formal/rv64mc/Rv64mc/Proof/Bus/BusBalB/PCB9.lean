/-
  Rv64mc.Proof.Bus.BusBalB.PCB9

  The block's end with no abort (template labels 763 to 781, then 674 or 782 to 794): `BusBalT.SideB11`'s `b1_5b`
  through `Form::evaluate`'s no-abort contract (`FormEvaluateBG.PreG`, from the block form's Model value reading
  only the owner's `TABLE_WIDTHS` columns and the owner's table's padding, `TABLE_WIDTHS[owner]` long, `pad_at`,
  `FormIdxGlue.preG_of_formIn`) and `E::mul`'s, neither writing nor allocating (`BX9` kept). Back to the block
  loop's head with `BLInvB (j + 1)`, or to the tail's join with `TlInvB`: `TlInv` and `BXJ` after some `j' ≤`
  the side's blocks.

  ## Main definitions

  * `FvW`, `FEPreB`, `TlInvB`

  ## Main results

  * `pad_at`, `b1_5bB`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB8

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BMem BB RW BKeep FR CC OWm GMem BHInv BLInv TlInv TB blk_at ow_m gmem_none
  tb_at fe_pre base_m)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- `Form::evaluate` with no abort (`BoolB2c2F.formEvaluateGW`). -/
def FvW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Layout.FormEvaluateBG.PreG env)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `Form::evaluate`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def FEPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Layout.FormEvaluateBG.PreG env regs m

/-- **At the tail's join** (label 794): `TlInv` and `BXJ` after `j` of the side's blocks. -/
def TlInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  TlInv env ret top regs m k M1 t1 t2 t3 R M ∧ ∃ j, j ≤ (shp k).length ∧ BXJ env top regs m (bud k j) k j M

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The owner's table's padding** at the entry: `TABLE_WIDTHS[o]` `E`s at least, below `NEXT`. -/
theorem pad_at {l : Model.LayoutRust} {bc : Model.BytecodeRust} {o : Nat}
    (hL : Spec.Bus.LayoutAt env m (regs .x11) l bc) (hOk : Layout.LayoutOkB.LayoutOkI l) (ho : o < 6) :
    ∃ cs : List Model.Limbs,
      EListAt m (vecPtr m (m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (80 * o))) cs ∧
      vecLen m (m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (80 * o)) = BitVec.ofNat 64 cs.length ∧
      wOf o ≤ cs.length ∧
      (vecPtr m (m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (80 * o))).toNat + 16 * cs.length ≤
        (env.next m).toNat := by
  obtain ⟨ptr, cap, hv, -⟩ := hL.tables
  simp only [Layouts.Layout.tables, BitVec.add_zero] at hv
  have hp : m.getMem (regs .x11 + 8#64) = ptr := hv.ptr_eq
  have hlen : l.tables.length = 6 := by rw [hOk.ok.tables]; decide +kernel
  have hol : o < l.tables.length := by omega
  have hT := hv.elems o hol
  obtain ⟨-, -, ⟨p2, c2, hv2, hl2⟩⟩ := hT
  simp only [Layouts.Table.byteSize, Layouts.Table.padding, BitVec.add_zero] at hv2 hl2
  rw [hp]
  refine ⟨_, by rw [hv2.ptr_eq]; exact hv2.elems, hv2.len_eq, ?_, by rw [hv2.ptr_eq]; unfold Env.Live at hl2; omega⟩
  have key : ∀ (ts : List Model.TableRust) (h : o < ts.length), ts = Model.tablesRust →
      ts[o] ∈ Model.tablesRust ∧ Model.tablesRust.getD o default = ts[o] := by
    intro ts h e; subst e; exact ⟨List.getElem_mem h, List.getD_eq_getElem _ _ h⟩
  obtain ⟨hmem, hget⟩ := key l.tables hol hOk.ok.tables
  have hw := Layout.LayoutOkB.tablesRust_width o ho
  rw [hget] at hw
  rw [List.length_map, Layout.LayoutOkB.tablesRust_padding _ hmem, hw]

/-- **`Form::evaluate`'s precondition with no abort** (label 763): the block form's Model value reads only the
    owner's `TABLE_WIDTHS` columns, the owner's table's padding has that many entries. -/
theorem fepreB {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hG : GMem env ret top regs m k M1 t1 t2 t3 cnt j M)
    (ho : (OWm top k M1 j m).toNat < (m.getMem (regs .x11 + 16#64)).toNat) (h9 : BX9 env top regs m k M1 j M)
    {R : Reg → Word} (h2 : R .x2 = top + 18446744073709550464#64) (h10 : R .x10 = vecPtr M (CC top))
    (h11 : R .x11 = vecLen M (CC top)) (h12 : R .x12 = M.getMem (TB top regs k M1 j m + 8#64))
    (h13 : R .x13 = M.getMem (TB top regs k M1 j m + 16#64)) : FEPreB env R M := by
  have hT := fe_pre hC hlim hG ho h2 h10 h11 h12 h13
  obtain ⟨-, -, -, -, e8, e16⟩ := tb_at hC hlim hG ho
  obtain ⟨l, N, Nc, bf, hj, hXC, hN, hbb, hF, hx, -⟩ := h9
  obtain ⟨bc, -, hLa, hOk, -⟩ := hXC.2.2.2.2.1
  have hown := (blk_bounds hOk hj).1
  have eo : (OWm top k M1 j m).toNat = (sideBl l k)[j].owner := by
    have e := hbb.2.2.2.2.2.1
    simp only [Layouts.BusBlock.owner] at e
    show (m.getMem (BB top k M1 j + 40#64)).toNat = _
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨cs, hcs, hlen, hw, hbd⟩ := pad_at (o := (sideBl l k)[j].owner) hLa hOk hown
  have eT : TB top regs k M1 j m = m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (80 * (sideBl l k)[j].owner) := by
    unfold TB; rw [eo]
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hG.1.1.1.1.1.1
  unfold FEPreB
  refine Layout.FormIdxGlue.preG_of_formIn hT h10 h11 hF hN hx (cs := cs) ?_ ?_ hw ?_
  · rw [h12, e8, eT]
    refine EListAt.keep hcs fun b hb => base_m hC hlim hG.1.1.1 ?_
    unfold InRange at hb; simp only [Layouts.E.byteSize] at hb; omega
  · rw [h13, e16, eT, hlen]
  · rw [h2, h12, e8, eT]
    have := (env.next m).isLt
    exact ⟨.inl (by omega), by omega⟩

set_option rv_sym.heap true in
/-- **The block's end** (labels 763 to 781, then 674, or 782 to 794), `BX9` kept: `BLInvB (j + 1)` or `TlInvB`. -/
theorem b1_5bB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nM nF : Nat} (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need)
    (hmul : MulW env p L.mul.idx nM) (hev : FvW env p L.form_Evaluate.idx nF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hloop : ∀ R M, BLInvB env ret top regs m k M1 t1 t2 t3 cnt (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩)
    (htail : ∀ R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BHInvB env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hk3, h24, h23, h20, h9, ho, h22, h21, hG⟩, h9B⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hev' : HoldsT env p L.form_Evaluate.idx nF (FEPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) := by unfold FEPreB; exact hev
  obtain ⟨b1, b2, b3, -, -, -⟩ := tb_at hC hlim hG ho
  have hB := hG.1.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 (j + 1) ∧
      R .x23 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧ R .x9 = TB top regs k M1 j m ∧
      R .x22 = vecPtr M (CC top) ∧ R .x21 = vecLen M (CC top) := ⟨h2, h8, h24, h23, h20, h9, h22, h21⟩
  have hX := PLift.up (And.intro hG (And.intro ho h9B))
  clear hB h2 h8 h24 h23 h20 h9 h22 h21 hG ho h9B
  generalize hTd : TB top regs k M1 j m = T at hR b1 b2 b3
  have htw : 0x10000000 ≤ T.toNat ∧ T.toNat + 80 ≤ 0x78000000 := ⟨b1, by have := hW.heapEnd_le; omega⟩
  clear b1 b2
  generalize hBd : BB top k M1 j = B at hR
  generalize hpd : vecPtr M (CC top) = cp at hR
  generalize hld : vecLen M (CC top) = cl at hR
  rv_introT hR
  rv_symT hp stop [1348, 1588] with [hL, hlim, hnM, hnF] using [hmul, hev']
  all_goals subst hTd hBd hpd hld
  · refine fepreB hC hlim hX.down.1 hX.down.2.1 hX.down.2.2 ?_ ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, reduceCtorEq, ite_false]
  all_goals
    obtain ⟨g1, -, -⟩ := gmem_none hC hlim hX.down.1 hret1_14 hret1_17 hret1_15 keep1_1
    have x1 := bx9_none hC hlim hX.down.2.2 hret1_14 keep1_2 hret1_16
    obtain ⟨⟨⟨hD2, hS2, hL2, -, -, -⟩, -⟩, -, -⟩ := gmem_none hC hlim g1 hret2_14 hret2_19 hret2_15 keep2_1
    have x2 := bx9_none hC hlim x1 hret2_14 keep2_2 hret2_18
    obtain ⟨⟨⟨⟨-, -, hK, -⟩, hS, hL, hj, hc1, hc2⟩, -⟩, -⟩ := hX.down
    obtain ⟨l, N, -, -, hjl, hXC, hN, -⟩ := x2
  · refine hloop _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, ?_, ?_, hc1, hc2, hD2, hS2, hL2⟩, bxj_of hXC hN⟩
    · simp only [Tactic.rf_get_x13]; exact hL.1
    · rw [hL.2.2.2.2.2.2] at hc
      by_contra hn
      exact hc (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; have := cnt.isLt; omega))
  · have hOk := hXC.2.2.2.2.1.choose_spec.choose_spec.2.1
    refine htail _ _ ⟨⟨rfl, rfl, rfl, hk3, ?_, ?_, ?_, ?_, hD2, hS2⟩, j + 1,
      by rw [← sideBl_length hOk]; exact hjl, bxj_of hXC hN⟩
    · simp only [Tactic.rf_get_x10]; exact hS.2.2.2.1
    · simp only [Tactic.rf_get_x11]; exact hS.2.1
    · simp only [Tactic.rf_get_x13]; exact hS.2.2.1
    · simp only [Tactic.rf_get_x9]; exact hK.1 _ (by tn) (by tn)

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.b1_5bB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.b1_5bB
