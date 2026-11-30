/-
  Rv64mc.Proof.Bus.TableSumcheckW.Mid.TB

  A terminal pass's constraints with values (instructions 349 to 371): `TableSumcheckT.tb_ok` with
  `Table::constraints`' functional contract (`ConstraintsW.ConstraintsF`, its value `Table::constraints` on the row
  `t`'s values) combined with `ConstraintsOwnT.SpecT` (the empty result's pointer), and `dot`'s third contract
  (`DotLenT.specT`) on the constraint powers' range `[acc.2, acc.2 + n_constraints)` and the constraints. `dot`
  returns only on slices of one length, where the mirror's `dot` is `some s` (`DotLenT.dotRust_some`), so the run
  from there is the pass's tail at `s` (`termRest_eq`). The values in memory are those of the pass's start, kept
  (`VK`).

  ## Main definitions

  * `CsPreF`, `CsPostF`, `DtPreF`, `DtPostF`, `S372F`

  ## Main results

  * `cs_sealF`, `dt_sealF`, `cspreF_of`, `dtpreF_of`, `dtpre_at`, `tb_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Mid.Vals

namespace Rv64mc.Proof.Bus.TableSumcheckW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Keccak.TryFromFnT (SliceT)
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM PM S349 S372 CsPre cspre_of row_slice cp_slice pm_call shl_toNat
  RowsOk.win)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `Table::constraints`' two preconditions at the columns `cs`, sealed. -/
@[irreducible] def CsPreF (env : Env) (cs : List Model.Limbs) (regs : Reg → Word) (m : MachineState) : Prop :=
  Layout.ConstraintsW.PreF env cs regs m ∧ Layout.ConstraintsT.PreT env regs m

/-- `Table::constraints`' two postconditions, sealed. -/
@[irreducible] def CsPostF (env : Env) (cs : List Model.Limbs) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  Layout.ConstraintsW.PostF env cs regs m r' m' ∧ Layout.ConstraintsOwnT.PostT env regs m r' m'

/-- **`Table::constraints`' contracts combined**, sealed. -/
theorem cs_sealF {env : Env} {p : Lprog (Op Reg) Reg} {j k : Nat} (hcf : Layout.ConstraintsW.ConstraintsF env p j k)
    (hco : Layout.ConstraintsOwnT.SpecT env p j k) (cs : List Model.Limbs) :
    HoldsT env p j k (CsPreF env cs) (CsPostF env cs) SretVecOut (Stop := AbortStop) := by
  unfold CsPreF CsPostF; exact (hcf cs).and_both hco

/-- `dot`'s precondition on `xs`, `ys`, sealed. -/
@[irreducible] def DtPreF (env : Env) (xs ys : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Multilinear.DotOwnT.PreT env xs ys regs m

/-- `dot`'s postcondition, sealed. -/
@[irreducible] def DtPostF (xs ys : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Multilinear.DotLenT.PostL xs ys regs m r' m'

theorem dt_sealF {env : Env} {p : Lprog (Op Reg) Reg} {j k : Nat} (h : Multilinear.DotLenT.specT env p j k)
    (xs ys : List E) : HoldsT env p j k (DtPreF env xs ys) (DtPostF xs ys) (Stop := AbortStop) := by
  unfold DtPreF DtPostF; exact h xs ys

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {W RP : Word} {n : Nat}

/-- **`Table::constraints`' preconditions** at the call, the columns `cs` at `(a2, a3)`. -/
theorem cspreF_of {r : Reg → Word} {cs : List Model.Limbs} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h2 : r .x2 = top + 18446744073709551280#64) (h10 : r .x10 = top + 18446744073709551424#64)
    (hS : SliceT env (r .x12) (r .x13).toNat) (hcs : EListAt M (r .x12) cs) (hlen : r .x13 = BitVec.ofNat 64 cs.length)
    (hl : cs.length < 2 ^ 64) (ho : env.Owned M (r .x2) (r .x12) (16 * cs.length)) : CsPreF env cs r M := by
  have h := cspre_of (M := M) hW hlim h16 h2 h10 hS
  unfold CsPre at h
  unfold CsPreF
  have e : (r .x13).toNat = cs.length := by rw [hlen, BitVec.toNat_ofNat]; omega
  exact ⟨⟨h, fun _ => ⟨hcs, e, ho⟩⟩, h⟩

/-- **`dot`'s precondition** from its safety precondition and the slices' elements. -/
theorem dtpreF_of {r : Reg → Word} {X : MachineState} {xs ys : List E}
    (hS : Multilinear.DotSafe2T.PreS2 env r X) (hx : SliceArgs EListAt X (r .x10) (r .x11) (xs.map Model.limbs))
    (hy : SliceArgs EListAt X (r .x12) (r .x13) (ys.map Model.limbs)) : DtPreF env xs ys r X := by
  obtain ⟨ox, oy, wx, wy⟩ := hS
  have lx : (r .x11).toNat = xs.length := by
    have := hx.2.1
    rw [hx.1, BitVec.toNat_ofNat, List.length_map]
    simp only [Layouts.E.byteSize, List.length_map] at this
    omega
  have ly : (r .x13).toNat = ys.length := by
    have := hy.2.1
    rw [hy.1, BitVec.toNat_ofNat, List.length_map]
    simp only [Layouts.E.byteSize, List.length_map] at this
    omega
  unfold DtPreF
  rw [lx] at ox wx
  rw [ly] at oy wy
  exact ⟨hx, hy, ox, oy, wx, wy⟩

/-- **`dot`'s precondition at the call**: the constraint powers' range `[o, o + k)` from `cp + x20 << 4`, `k` in
    `x21`, and the constraints' vector at `sp + 0x90`. -/
theorem dtpre_at {a : Arg} {r : Reg → Word} {m1 : MachineState} {x20 x21 q : Word} {cap o k : Nat} {ys : List E}
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hcp : TableSumcheck.ESlice env m (regs .x17) (regs .x28) a.cps) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hh1 : HeapKept env m m1) (hn1 : (env.next m).toNat ≤ (env.next m1).toNat)
    (hnE : (env.next m1).toNat ≤ env.heapEnd.toNat) (h2 : r .x2 = top + 18446744073709551280#64)
    (h10 : r .x10 = regs .x17 + x20 <<< 4) (h11 : r .x11 = x21)
    (h12 : r .x12 = m1.getMem (top + 18446744073709551432#64))
    (h13 : r .x13 = m1.getMem (top + 18446744073709551440#64)) (h20 : x20.toNat = o) (h21 : x21.toNat = k)
    (hok : o + k ≤ a.cps.length)
    (hv : VecAt EListAt m1 (top + 18446744073709551424#64) q cap (ys.map Model.limbs))
    (hV : Runtime.VecReprT.VecT env m1 (top + 18446744073709551424#64) 16)
    (h8 : (vecLen m1 (top + 18446744073709551424#64)).toNat = 0 → vecPtr m1 (top + 18446744073709551424#64) = 8#64) :
    DtPreF env ((a.cps.drop o).take k) ys r m1 := by
  have hl := env.layout
  have hvp := hv.ptr_eq
  have hvn := hv.len_eq
  have hve := hv.elems
  rw [Runtime.VecHdrT.vecPtr_eq] at hvp
  rw [Runtime.VecHdrT.vecLen_eq] at hvn
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvp hvn
  have hcl : (regs .x28).toNat = a.cps.length := by
    have := hcp.1.2.1
    rw [hcp.1.1, BitVec.toNat_ofNat, List.length_map]
    simp only [Layouts.E.byteSize, List.length_map] at this
    omega
  obtain ⟨⟨o1, o2⟩, w1⟩ := cp_slice (X := m1) (sp := top + 18446744073709551280#64) (o := x20)
    (k := x21.toNat) hC.cp (by omega) hn1 (by tn)
  obtain ⟨hbuf, -, -⟩ := Layout.FormReprT.vecT_buf hV
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hbuf h8
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbuf h8
  have hge := hW.next_ge
  have hE := env.heapEnd.isLt
  have hcb := hcp.1.2.1
  simp only [Layouts.E.byteSize, List.length_map] at hcb
  have e20 : x20 <<< 4 = BitVec.ofNat 64 (16 * o) :=
    BitVec.eq_of_toNat_eq (by rw [shl_toNat (by omega), h20, BitVec.toNat_ofNat]; omega)
  refine dtpreF_of ?_ ?_ ?_
  · unfold Multilinear.DotSafe2T.PreS2
    rw [h2, h10, h11, h12, h13]
    refine ⟨⟨o1, o2⟩, ?_, w1, ?_⟩
    · rcases hbuf with h0 | ⟨-, hlv, -⟩
      · rw [h0, h8 h0]; refine ⟨.inl ?_, ?_⟩ <;> simp only [BitVec.toNat_ofNat] <;> omega
      · unfold Env.Live at hlv; exact ⟨.inl (by omega), by omega⟩
    · rcases hbuf with h0 | ⟨h1, hlv, h3⟩
      · exact .inl h0
      · unfold Env.Live at hlv; exact .inr ⟨.inl ⟨h1, by omega⟩, h3⟩
  · rw [h10, h11, e20]
    refine ⟨BitVec.eq_of_toNat_eq ?_, keepEList hh1 (elist_slice hcp.1.2 hok) ?_⟩
    · rw [h21, BitVec.toNat_ofNat]; simp only [List.length_map, List.length_take, List.length_drop]; omega
    · have hlv := hcp.2
      unfold Env.Live at hlv ⊢
      simp only [Layouts.E.byteSize, List.length_map, List.length_take, List.length_drop] at hlv ⊢
      rw [toNat_add_ofNat (by omega)]
      omega
  · rw [h12, h13, hvp, hvn]
    exact ⟨rfl, hve⟩

/-- Instruction 372 with values, after the constraints' `dot` `s` (in `a0`, `a1`): `S372`; checked, the run from
    there the pass's tail at `s`; the values of the pass's start `M0` (`VB`, `PM`), kept (`VK`); the next cursor in
    `x18`, the weight's second limb in `x23`. -/
def S372F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S372 env ret top regs m W RP n Z t R M ∧ ∃ (g : Gh) (s : E) (M0 : MachineState),
    g.tc.checked = true ∧ a.G = termTail a g.ws g.claim g.rs g.tc t g.acc s ∧
    VB env a top regs m W RP t g M0 ∧ PM env ret top regs m W RP n M0 ∧ g.rs.length = n ∧ VK env top M0 M ∧
    R .x10 = (Model.limbs s).1 ∧ R .x11 = (Model.limbs s).2 ∧
    (R .x18).toNat = g.acc.2 + (a.tables.getD t default).nConstraints ∧
    R .x23 = (Model.limbs (g.ws.getD t 0)).2

set_option rv_sym.heap true in
/-- **The constraints and their `dot` with values** (instructions 349 to 371). -/
theorem tb_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD : Nat} (hnC : 336 + needC ≤ need) (hnD : 336 + needD ≤ need)
    (hcf : Layout.ConstraintsW.ConstraintsF env p L.constraints.idx needC)
    (hco : Layout.ConstraintsOwnT.SpecT env p L.constraints.idx needC)
    (hdot : Multilinear.DotLenT.specT env p L.dot.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hok : ∀ R M, S372F env a ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 744, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S349F env a ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h22, h24, h27, h2021, h18, htZ, hZL, hZn, hZf, hP⟩, ws, claim, tc, rs, acc, hck, hG, hTr, hCl,
    hWs, hrs, hRows, h20, hA1, hA2, hw1, h23, h21, h25⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have hRo := hP.2.2.2.1
  obtain ⟨-, hRw, hRa⟩ := hRo.win (j := t) (by omega)
  have hlR := hRw.lt
  have h28 : M.getMem (top + 18446744073709551320#64) = regs .x17 := hP.2.1.2.2.2.1
  have h20' : M.getMem (top + 18446744073709551312#64) = regs .x15 := hP.2.1.2.2.2.2.1
  -- the mirror's facts at the table `t`
  obtain ⟨hTab, hTabL, -, -, hFo, hFoL, hCp, -⟩ := id hA.1.1
  simp only [Layouts.Table.byteSize, Layouts.Vec.byteSize] at hTabL hFoL
  have hTl : (regs .x12).toNat = a.tables.length := by
    rw [hTab.1, BitVec.toNat_ofNat]; unfold Env.Live at hTabL; have := (env.next m).isLt; omega
  have hFl : (regs .x16).toNat = a.forms.length := by
    rw [hFo.1, BitVec.toNat_ofNat]; unfold Env.Live at hFoL; have := (env.next m).isLt; omega
  have hWl : (regs .x12).toNat = ws.length := by
    have := hWs.2.1
    rw [hWs.1, BitVec.toNat_ofNat, List.length_map]
    simp only [Layouts.E.byteSize, List.length_map] at this
    omega
  have hCl' : (regs .x28).toNat = a.cps.length := by
    have := hCp.1.2.1
    rw [hCp.1.1, BitVec.toNat_ofNat, List.length_map]
    simp only [Layouts.E.byteSize, List.length_map] at this
    omega
  have ht : t < (zip4 a.tables rs a.forms ws).length := by simp only [zip4_length]; omega
  have hop : (a.tables.getD t default).opcode < 2 ^ 64 := by
    rw [getD_of_lt _ (by omega : t < a.tables.length)]
    exact (hTab.2 t (by omega)).2.1
  have hcur : acc.2 + (a.tables.getD t default).nConstraints ≤ a.cps.length := by omega
  -- the callees' arguments
  have hcs' := cs_sealF hcf hco ((rs.getD t default).2.map Model.limbs)
  have hdot' := dt_sealF hdot ((a.cps.drop acc.2).take (a.tables.getD t default).nConstraints)
    ((a.tables.getD t default).constraints (rs.getD t default).2)
  have hX := PLift.up (And.intro hP (And.intro hTr (And.intro hCl (And.intro hWs hRows))))
  clear hP hTr hCl hWs hRows
  have e48 : (R .x22 <<< 5 + R .x24).toNat = 48 * t := by
    rw [BitVec.toNat_add, shl_toNat (by omega), h22, h24]; omega
  have ea : (RP + (R .x22 <<< 5 + R .x24) + 32#64).toNat = RP.toNat + (48 * t + 32) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, e48, BitVec.toNat_ofNat]; omega
  have eb : (RP + (R .x22 <<< 5 + R .x24) + 40#64).toNat = RP.toNat + (48 * t + 40) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, e48, BitVec.toNat_ofNat]; omega
  have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  rv_introT hR
  rv_symT hp stop [744] with [hL, hlim] using [hcs', hdot']
  · obtain ⟨hP, -, -, -, hRows⟩ := hX.down
    obtain ⟨hv1, hv2, hv3⟩ := row_vals (sp := top + 18446744073709551280#64) hRows (t := t) (by omega)
      (by rw [ea]; omega)
      (by rw [eb]; omega)
    refine cspreF_of hW hlim h16 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · exact (row_slice (j := t) hRo (by omega) hnM (by rw [ea]; omega) (by rw [eb]; omega)).1
    · exact hv1
    · exact hv2
    · have := hv1.1; simp only [Layouts.E.byteSize] at this; omega
    · exact hv3
  · obtain ⟨hP, -, -, -, -⟩ := hX.down
    obtain ⟨P1, -⟩ := pm_call hC hP hlim hret1_14 hret1_17 hret1_15 (sret_out
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (by omega)) keep1_1 hx2
    unfold CsPostF Layout.ConstraintsW.PostF Layout.ConstraintsOwnT.PostT Layout.ConstraintsT.PostT at hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_16
    obtain ⟨⟨q, hv, -⟩, ⟨hV, -⟩, h8⟩ := hret1_16
    have eop : (R .x25).toNat = (a.tables.getD t default).opcode := by rw [h25, BitVec.toNat_ofNat]; omega
    rw [eop, Layout.ConstraintsW.constraintsLimbs_eq] at hv
    exact dtpre_at hW hC hCp hlim (anchor hC hx2 (by omega) P1.1)
      (by have := hret1_14.1; omega) hret1_14.2.1
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [h28])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h20 h21 hcur hv hV h8
  · obtain ⟨hP, hTr, hCl, hWs, hRows⟩ := hX.down
    obtain ⟨P1, rd1⟩ := pm_call hC hP hlim hret1_14 hret1_17 hret1_15 (sret_out
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (by omega)) keep1_1 hx2
    obtain ⟨P2, rd2⟩ := pm_call hC P1 hlim hret2_14 hret2_17 hret2_15 (fun _ h => h.elim)
      (fun a h _ => keep2_1 a h) hx2
    have hK1 := vk_call vk_refl hret1_14 hlim hnM (sret_out
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (by omega)) rd1
    have hK2 := vk_call hK1 hret2_14 hlim P1.1.1.1.2.1 (fun _ h => h.elim) rd2
    unfold DtPostF at hret2_16
    obtain ⟨s, hds, hs10, hs11⟩ := Multilinear.DotLenT.dotRust_some hret2_16
    obtain h0 | ⟨hFw, -⟩ := hC.forms.1
    · omega
    have hlF := hFw.lt
    refine hok _ _ ⟨⟨⟨rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_, htZ, hZL, hZn, hZf, P2⟩, ⟨ws, claim, tc, rs, acc⟩, s, M, hck,
      hG.trans (termRest_eq a ws claim rs tc acc ht hds), ⟨hTr, hCl, hWs, hRows, hA1, hA2, hw1⟩, hP, hrs, hK2,
      ?_, ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x8, BitVec.toNat_add, e48]; omega
    · rw [Tactic.rf_get_x24, h20', BitVec.toNat_add, BitVec.toNat_add, shl_toNat (by omega), h22, h24]; omega
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x27]; exact h27
    · rw [Tactic.rf_get_x10]; exact hs10
    · rw [Tactic.rf_get_x11]; exact hs11
    · rw [Tactic.rf_get_x18]; show (R .x18).toNat = acc.2 + _; omega
    · rw [Tactic.rf_get_x23]; exact h23

end Rv64mc.Proof.Bus.TableSumcheckW.Mid

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Mid.tb_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Mid.tb_okF
