/-
  Rv64mc.Proof.Layout.FlushesArithB

  `flushes_arith(opcode, multiply)` (188) never aborts where the heap at entry holds `arT (bcA opcode)`: its
  functional contract (`FlushesArithF.SpecF`) with no stopping set, under `Fits`. The budget is a function of
  `opcode` only through `bytecode`'s (`bcA`, the operands' `constant(g^opcode)` and its slices' values): `state_step`'s
  (`946`, `self` empty), `alloc`'s (`127`), three `col`s' and two `constant`s' (`280`), then `bytecode`, two
  `memory_cols` with a `prod` before each, both branches' calls (`brT`: the two sums, or four `col`s and two `add`s),
  the join's `prod` and `memory` at either branch's values (`mmT`), each `pair` budget bounded by the heap used so
  far through `Base` (`FlushesArithJoinB.pair_le_base`).

  The proof is `FlushesArithF`'s parts (`cols1B`, `cols2B`, `bcB`, `totalB`) and `FlushesArithJoinB`'s, over the
  callees' no-abort contracts. The parts are stated over the budgets as variables (`b`, `m1`, `c2`, `br`, `mm`),
  each tied to its closed value by an equation the entry proves by `rfl`, so that no proof compares closed sums.

  ## Main definitions

  * `bcRestA`, `bcA`, `mcA1`, `mcA2`, `sb0`, `sb1`, `aA1`, `aA2`, `brT`, `mmS`, `mmA`, `mmT`, `arT`, `PreB`,
    `SpecB`, `PreBS`

  ## Main results

  * `bc_eqA`, `fitX'`, `nextX'`, `bnd2`, `prodN`, `bcPreB_ofA`, `bcPostB_nextA`, `le_cpB`, `t0` to `t00`,
    `brS_le`, `brA_le`, `mmS_le`, `mmA_le`, `cols1B`, `cols2B`, `bcB`, `ss_preA`, `ss_le`, `st0_next`,
    `preBS_eq`, `totalB`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.FlushesArithJoinB
import Rv64mc.Proof.Layout.FlushesDerefB

namespace Rv64mc.Proof.Layout.FlushesArithB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV formIn_mono)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF ConstBF)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call)
open Rv64mc.Proof.Layout.FlushesBuildF (mc_preF)
open Rv64mc.Proof.Layout.FlushesDerefVals (tout)
open Rv64mc.Proof.Layout.FlushesArithBaseT (Base self cs)
open Rv64mc.Proof.Layout.FlushesArithT (cpB)
open Rv64mc.Proof.Layout.FlushesArithPartsT (PreT PostT OutT BRegs)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40)
open Rv64mc.Proof.Layout.FlushesArithVals (fl0 fl1 fl2 fl3 ops lane0 lane1 fl_out fv_call cpB_vals)
open Rv64mc.Proof.Layout.FlushesArithF (PostF fl_keepB ss0F)
open Rv64mc.Proof.Layout.FlushesSetB (pb ProdAB BCPreB BCPostB MCPreB MCPostB mcPostB_elim mcPreB_of le_s5 SSPreB
  SSPostB)
open Rv64mc.Proof.Layout.FlushesJumpTailB (mcRest mc_eq' le_of_step)
open Rv64mc.Proof.Layout.FlushesDerefTailB (memRest MPreB MPostB)
open Rv64mc.Proof.Layout.FlushesArithJoinB (aT pair_le_base At432B At264B At370B)
open Rv64mc.Proof.Layout.BytecodeB (ColAB)
open Rv64mc.Proof.Layout.ConcatFormB (ccBudget rsvC)
open Rv64mc.Proof.Layout.SpecExtendFormB (formsB)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget)
open Rv64mc.Gen.Verifier.Layout.FlushesArith (Link tmpl d_c48_d54022a9_words d_c72_414ecd3a_words
  d_c16_493630ab_words d_c16_1f281a4e_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The budget -/

/-- `bytecode`'s budget over `flushes_arith`'s five operands but for `pair`'s, `count` and `opcode` the words `c`,
    `o`. -/
def bcRestA (c o : Word) : Nat :=
  31 + 47 + (24 * (ops.length + 1) + 7) + 2 * rsvC (ops.length + 1) +
    formsB [Model.constantRust (Model.gpowRust o)] + formsB ops +
    (47 + 62 + 62 + ccBudget BytecodeB.pre0 [Model.colRust c.toNat 1] (BytecodeF.sfx o ops) + 62 +
      ccBudget BytecodeB.pre0 [Model.colRust c.toNat 0] (BytecodeF.sfx o ops))

theorem bc_eqA {R : Reg → Word} {M : MachineState} :
    BytecodeB.bcBudget ops R M = bcRestA (R .x11) (R .x12) + PairB.pairBudget R M := by
  unfold BytecodeB.bcBudget BytecodeB.tailB bcRestA
  omega

/-- `bytecode`'s budget at its call (`count = 12`) but for `pair`'s, at the opcode `o`. -/
def bcA (o : Word) : Nat := bcRestA 12#64 o

/-- The first `memory_cols`' budget but for `pair`'s. -/
def mcA1 : Nat := mcRest (Model.prodRust 1 2 0) 9 d_c16_493630ab_words

/-- The second `memory_cols`' budget but for `pair`'s. -/
def mcA2 : Nat := mcRest (Model.prodRust 1 3 0) 10 d_c16_1f281a4e_words

/-- The first sum's budget. -/
def sb0 : Nat := SumMapB.mapBudget (SumMapF.mapF lane0) lane0.length

/-- The second sum's budget. -/
def sb1 : Nat := SumMapB.mapBudget (SumMapF.mapF lane1) lane1.length

/-- The first `add`'s budget. -/
def aA1 : Nat := asBudget (Model.colRust 5 0) (Model.colRust 7 0).terms

/-- The second `add`'s budget. -/
def aA2 : Nat := asBudget (Model.colRust 6 0) (Model.colRust 8 0).terms

/-- **Both branches' calls**: the two sums, or four `col`s and two `add`s. -/
def brT (s0 s1 a1 a2 : Nat) : Nat := s0 + s1 + (124 + a1 + 124 + a2)

/-- `memory`'s budget but for `pair`'s at the multiplying branch's values. -/
def mmS : Nat := memRest (Model.prodRust 1 4 0) 11 [Model.formSumRust (SumMapF.mapF lane0),
  Model.formSumRust (SumMapF.mapF lane1)]

/-- `memory`'s budget but for `pair`'s at the adding branch's values. -/
def mmA : Nat := memRest (Model.prodRust 1 4 0) 11 [Model.addRust (Model.colRust 5 0) (Model.colRust 7 0),
  Model.addRust (Model.colRust 6 0) (Model.colRust 8 0)]

/-- `memory`'s budget at either branch's values. -/
def mmT (s a : Nat) : Nat := s + a

/-- **The heap `flushes_arith` may use**, `b` `bytecode`'s at its call but for `pair`'s. -/
def arT (b : Nat) : Nat :=
  aT (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) mcA1) mcA2 (brT sb0 sb1 aA1 aA2) (mmT mmS mmA)

/-- **The precondition with no abort**: `PreT`, and the heap at entry holding `arT (bcA opcode)`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env (fun regs _ => arT (bcA (regs .x11))) regs m

/-- **`flushes_arith` with no abort**, returning `Model.flushesArithRust opcode multiply`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostF env) OutT

/-- **A call's `Fits`**, its budget `X` the variable `Y`. -/
theorem fitX' {n0 n p E X Y D T : Nat} (hp : p + 6 * n0 ≤ 6 * n + 446) (hn : n ≤ n0 + D) (hX : X = Y)
    (hT : D + Y + pb D ≤ T) (hE : n0 + T ≤ E) : n + (X + p) ≤ E := by
  unfold pb at hT; omega

/-- **`NEXT` after a call** and the `prod` after it. -/
theorem nextX' {n0 n p n' X Y D : Nat} (hp : p + 6 * n0 ≤ 6 * n + 446) (hn : n ≤ n0 + D) (hX : X = Y)
    (h' : n' ≤ n + (X + p)) : n' + 70 ≤ n0 + FlushesJumpTailB.step D Y := by
  unfold FlushesJumpTailB.step pb; omega

/-- **`NEXT` after the second `memory_cols`**, at the branch. -/
theorem bnd2 {n0 n p n' X Y D : Nat} (hp : p + 6 * n0 ≤ 6 * n + 446) (hn : n ≤ n0 + D) (hX : X = Y)
    (h' : n' ≤ n + (X + p)) : n' ≤ n0 + (D + Y + pb D) := by
  unfold pb; omega

theorem prodN {n0 n n' D : Nat} (hn : n + 70 ≤ n0 + D) (h' : n' ≤ n + 70) : n' ≤ n0 + D := by omega

theorem bcPreB_ofA {fl : Flushes} {R : Reg → Word} {M : MachineState} (h : FlushesBuildF.BCPreF env fl ops R M)
    (hf : Fits env (BytecodeB.bcBudget ops) R M) : BCPreB env fl ops R M := by
  unfold FlushesBuildF.BCPreF at h; unfold BCPreB BytecodeB.PreB; exact ⟨h, hf⟩

theorem bcPostB_nextA {fl : Flushes} {R r' : Reg → Word} {M M' : MachineState} (h : BCPostB env fl ops R M r' M') :
    (env.next M').toNat ≤ (env.next M).toNat + (bcRestA (R .x11) (R .x12) + PairB.pairBudget R M) := by
  unfold BCPostB at h; rw [← bc_eqA]; exact h.2

/-- The copy into the block keeps `NEXT`, which lies above the heap and below the stack. -/
theorem le_cpB {M : MachineState} {top B : Word} {n : Nat} (hB : B.toNat + 120 ≤ 0x78000000)
    (ht : env.stackLimit.toNat + 384 ≤ top.toNat) (hna : 0xa0000000 ≤ env.nextAddr.toNat)
    (h : (env.next M).toNat ≤ n) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Word) :
    (env.next (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11)).toNat ≤ n := by
  have hlay := env.layout
  have e : env.next (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) = env.next M :=
    FlushesArithVals.cpB_keep (by omega) (by omega) (by omega)
  rw [e]; exact h

section Bounds

variable {b m1 c2 br mm : Nat}

theorem t0 : 1353 + b + pb 1353 ≤
    aT (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1) c2 br mm := by
  unfold aT FlushesJumpTailB.step pb; omega

theorem t1 : FlushesJumpTailB.step 1353 b + m1 + pb (FlushesJumpTailB.step 1353 b) ≤
    aT (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1) c2 br mm := by
  unfold aT FlushesJumpTailB.step pb; omega

theorem t2 {D3 : Nat} : D3 + c2 + pb D3 ≤ aT D3 c2 br mm := by
  unfold aT FlushesJumpTailB.step pb; omega

theorem ts1 : FlushesJumpTailB.step 1353 b ≤
    aT (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1) c2 br mm := by
  unfold aT FlushesJumpTailB.step pb; omega

theorem ts2 {D3 : Nat} : D3 ≤ aT D3 c2 br mm := by
  unfold aT FlushesJumpTailB.step pb; omega

theorem t00 : 1353 ≤ aT (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1) c2 br mm := by
  unfold aT FlushesJumpTailB.step pb; omega

theorem brS_le {s0 s1 a1 a2 : Nat} : s0 + s1 ≤ brT s0 s1 a1 a2 := by unfold brT; omega

theorem brA_le {s0 s1 a1 a2 : Nat} : 124 + a1 + 124 + a2 ≤ brT s0 s1 a1 a2 := by unfold brT; omega

theorem mmS_le {s a : Nat} : s ≤ mmT s a := by unfold mmT; omega

theorem mmA_le {s a : Nat} : a ≤ mmT s a := by unfold mmT; omega

end Bounds

/-! ## The two column pairs -/

section Mid

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {b m1 c2 br mm : Nat} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + aT (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1) c2 br mm ≤
      env.heapEnd.toNat)
include hp hL hneed hW h16 hfit

set_option rv_sym.heap true in
/-- **The first column pair** (instruction 82): `FlushesArithF.cols1F` with no abort. -/
theorem cols1B {needP needM : Nat} (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need)
    (hprod : ProdAB env p L.prod.idx needP)
    (hmc : ∀ fl addr c cols, HoldsT env p L.memoryCols.idx needM (MCPreB env fl addr c cols)
      (MCPostB env fl addr c cols) PairT.OutT)
    (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hck : env.heapEnd.toNat ≤ (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo).toNat ∧
      (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo).toNat + 16 ≤ env.nextAddr.toNat)
    (hm1 : mcRest (Model.prodRust 1 2 0) 9 d_c16_493630ab_words = m1)
    (h192 : ∀ R M, BRegs top regs R → R .x9 = regs .x12 → Base env ret top regs m M →
      FlushesIn env M (self top) (fl2 (regs .x11).toNat) →
      (env.next M).toNat + 70 ≤ (env.next m).toNat +
        FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BRegs top regs R → R .x9 = regs .x12 → Base env ret top regs m M →
      FlushesIn env M (self top) (fl1 (regs .x11).toNat) →
      (env.next M).toNat + 70 ≤ (env.next m).toNat + FlushesJumpTailB.step 1353 b →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  have hmc' := hmc (fl1 (regs .x11).toNat) (Model.prodRust 1 2 0) 9 d_c16_493630ab_words
  have hdw := hd0.words (List.mem_singleton_self _)
  intro R M hR h9 hB hv hX
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  obtain ⟨hw, -⟩ := FlushesArithBaseT.tbl_win hd0 hW (by decide) (by decide)
  have hw' := inWindow_iff.1 hw
  have hY := PLift.up (And.intro hB (And.intro hv hX))
  clear hB hv hX
  rv_introT hR
  rv_symT hp stop [192] with [hL, hlim] using [hprod, hmc']
  all_goals obtain ⟨hB, hv, hX⟩ := hY.down
  · exact hB.1.1.2.1
  · unfold ProdB.prodBudget; exact le_of_step hX (Nat.le_trans (Nat.add_le_add_left ts1 _) hfit)
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    obtain ⟨hB1, P1, -, -, -⟩ := FlushesArithPartsT.col_ok (k := 304) hB hW hlim h16 (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) hret1_14 hret1_20 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
    have hv1 := fl_keepB (d := top + 18446744073709551312#64) hlim hret1_14 rfl (by omega) hB.2.1 hv
    have hN1 := prodN hX hret1_19
  · refine mcPreB_of ?_ ?_
    · refine mc_preF ?_ hdw (by simp only [d_c16_493630ab_words, List.length_cons, List.length_nil]; omega)
        (by simp only [d_c16_493630ab_words, List.length_cons, List.length_nil]; omega) hret1_15 hv1
        (formIn_lo hret1_16 (by simp)) rfl rfl rfl rfl rfl
      rw [show MemoryColsT.PreT env = FlushesArithT.MCPre env from by unfold FlushesArithT.MCPre; rfl]
      exact FlushesArithT.mc_pre hB1 hW hlim h16 P1 hd0 rfl rfl rfl rfl rfl rfl
    unfold Fits; rw [mc_eq']
    exact fitX' (pair_le_base hB1.2.1 hB1.2.2 hB1.1.1.1 rfl) hN1 hm1 t1 hfit
  · have hb := nextX' (pair_le_base hB1.2.1 hB1.2.2 hB1.1.1.1 rfl) hN1 hm1
      (FlushesJumpTailB.mcPostB_next hret2_16)
    obtain ⟨hv2, hP2, hg2⟩ := mcPostB_elim hret2_16
    have hB2 := FlushesArithBaseT.base_flush hB1 hW hlim hret2_14 hret2_17 hret2_15 rfl hP2 hg2
    exact h192 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h9 hB2 hv2 hb

set_option rv_sym.heap true in
/-- **The second column pair** (instruction 96): `FlushesArithF.cols2F` with no abort, `NEXT` at the branch at most
    `D3 + c2 + pb D3` above entry. -/
theorem cols2B {needP needM : Nat} (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need)
    (hprod : ProdAB env p L.prod.idx needP)
    (hmc : ∀ fl addr c cols, HoldsT env p L.memoryCols.idx needM (MCPreB env fl addr c cols)
      (MCPostB env fl addr c cols) PairT.OutT)
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    (hck : env.heapEnd.toNat ≤ (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo).toNat ∧
      (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo).toNat + 16 ≤ env.nextAddr.toNat)
    (hc2 : mcRest (Model.prodRust 1 3 0) 10 d_c16_1f281a4e_words = c2)
    (hA : ∀ R M N, BRegs top regs R → Base env ret top regs m M → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
      N ≤ (env.next M).toNat → (regs .x12 != 0#64) = true →
      (env.next M).toNat ≤ (env.next m).toNat + (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1 + c2 +
        pb (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩)
    (hB' : ∀ R M N, BRegs top regs R → Base env ret top regs m M → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
      N ≤ (env.next M).toNat → (regs .x12 != 0#64) = false →
      (env.next M).toNat ≤ (env.next m).toNat + (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1 + c2 +
        pb (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 310, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BRegs top regs R → R .x9 = regs .x12 → Base env ret top regs m M →
      FlushesIn env M (self top) (fl2 (regs .x11).toNat) →
      (env.next M).toNat + 70 ≤ (env.next m).toNat + FlushesJumpTailB.step (FlushesJumpTailB.step 1353 b) m1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩ := by
  have hmc' := hmc (fl2 (regs .x11).toNat) (Model.prodRust 1 3 0) 10 d_c16_1f281a4e_words
  have hdw := hd1.words (List.mem_singleton_self _)
  intro R M hR h9 hB hv hX
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  obtain ⟨hw, -⟩ := FlushesArithBaseT.tbl_win hd1 hW (by decide) (by decide)
  have hw' := inWindow_iff.1 hw
  have hY := PLift.up (And.intro hB (And.intro hv hX))
  clear hB hv hX
  rv_introT hR
  rv_symT hp stop [222, 310] with [hL, hlim] using [hprod, hmc']
  all_goals obtain ⟨hB, hv, hX⟩ := hY.down
  · exact hB.1.1.2.1
  · unfold ProdB.prodBudget; exact le_of_step hX (Nat.le_trans (Nat.add_le_add_left ts2 _) hfit)
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    obtain ⟨hB1, P1, -, -, -⟩ := FlushesArithPartsT.col_ok (k := 304) hB hW hlim h16 (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) hret1_14 hret1_20 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
    have hv1 := fl_keepB (d := top + 18446744073709551312#64) hlim hret1_14 rfl (by omega) hB.2.1 hv
    have hN1 := prodN hX hret1_19
  · refine mcPreB_of ?_ ?_
    · refine mc_preF ?_ hdw (by simp only [d_c16_1f281a4e_words, List.length_cons, List.length_nil]; omega)
        (by simp only [d_c16_1f281a4e_words, List.length_cons, List.length_nil]; omega) hret1_15 hv1
        (formIn_lo hret1_16 (by simp)) rfl rfl rfl rfl rfl
      rw [show MemoryColsT.PreT env = FlushesArithT.MCPre env from by unfold FlushesArithT.MCPre; rfl]
      exact FlushesArithT.mc_pre hB1 hW hlim h16 P1 hd1 rfl rfl rfl rfl rfl rfl
    unfold Fits; rw [mc_eq']
    exact fitX' (pair_le_base hB1.2.1 hB1.2.2 hB1.1.1.1 rfl) hN1 hc2 t2 hfit
  all_goals
    have hb := bnd2 (pair_le_base hB1.2.1 hB1.2.2 hB1.1.1.1 rfl) hN1 hc2
      (FlushesJumpTailB.mcPostB_next hret2_16)
    obtain ⟨hv2, hP2, hg2⟩ := mcPostB_elim hret2_16
    have hB2 := FlushesArithBaseT.base_flush hB1 hW hlim hret2_14 hret2_17 hret2_15 rfl hP2 hg2
    have hfl := FlushesInBuild.FlIn.of (env := env) (a := self top) hv2 hP2.1 hP2.2.1
  · exact hB' _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hB2 hfl le_rfl
      (by rw [← h9, hc]; rfl) hb
  · exact hA _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hB2 hfl le_rfl
      (by rw [← h9]; simpa using hc) hb

set_option rv_sym.heap true in
/-- **The operands and `bytecode`** (instruction 38): `FlushesArithF.bcF` with no abort, `bytecode`'s budget `b`. -/
theorem bcB {needB : Nat} (hnK : 384 + Constant.need ≤ need) (hnB : 384 + needB ≤ need)
    (hconst : ConstBF env p L.constant.idx)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPreB env fl0 ops) (BCPostB env fl0 ops) PairT.OutT)
    (hb : bcA (regs .x11) = b)
    (hnext : ∀ R M, BRegs top regs R → R .x9 = regs .x12 → Base env ret top regs m M →
      FlushesIn env M (self top) (fl1 (regs .x11).toNat) →
      (env.next M).toNat + 70 ≤ (env.next m).toNat + FlushesJumpTailB.step 1353 b →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M (B : Word) N lo, BRegs top regs R → R .x9 = regs .x12 → R .x18 = regs .x11 → R .x19 = B →
      Base env ret top regs m M → B.toNat % 8 = 0 → (env.next m).toNat ≤ B.toNat →
      B.toNat + 120 ≤ (env.next M).toNat → (∀ x, FlushesMoveT.FFoot M (self top) x → x.toNat < B.toNat) →
      FormT env M B → Fresh40 M B (B.toNat + 120) (env.next M).toNat →
      FormT env M (top + 18446744073709551504#64) →
      Fresh40 M (top + 18446744073709551504#64) (B.toNat + 120) (env.next M).toNat →
      FormT env M (top + 18446744073709551528#64) →
      Fresh40 M (top + 18446744073709551528#64) (B.toNat + 120) (env.next M).toNat →
      FlIn env N M (self top) fl0 → N ≤ B.toNat → B.toNat + 120 ≤ lo.toNat → lo.toNat ≤ (env.next M).toNat →
      FormIn lo (env.next M) M B (Model.colRust 2 0) →
      FormIn lo (env.next M) M (top + 18446744073709551504#64) (Model.colRust 3 0) →
      FormIn lo (env.next M) M (top + 18446744073709551528#64) (Model.colRust 4 0) →
      (env.next M).toNat ≤ (env.next m).toNat + 1259 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B N lo hR h9 h18 h19 hB hB8 hBlo hBhi hFB G2 F2 G3 F3 G4 F4 hfl hNB hlo1 hlo2 V0 V1 V2 hX
  subst h19
  have hb' : bcRestA 12#64 (R .x18) = b := by rw [h18]; exact hb
  have hE : (env.next m).toNat + 1353 ≤ env.heapEnd.toNat := Nat.le_trans (Nat.add_le_add_left t00 _) hfit
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hna := hW.nextAddr_ge
  have hhe := hW.heapEnd_le
  have hB120 : (R .x19).toNat + 120 ≤ 0x78000000 := by omega
  have hY := PLift.up (And.intro hB (And.intro hFB (And.intro G2 (And.intro F2 (And.intro G3 (And.intro F3
    (And.intro G4 (And.intro F4 (And.intro hfl (And.intro V0 (And.intro V1 V2)))))))))))
  clear hB hFB G2 F2 G3 F3 G4 F4 hfl V0 V1 V2
  rv_introT hR
  rv_symT hp stop [164] with [hL, hlim] using [hconst (Model.ofLimbsW (0#64, 0#64)), hbc]
  all_goals try (simp only [TermB.termBudget]; omega)
  all_goals
    obtain ⟨hB, hFB, G2, F2, G3, F3, G4, F4, hfl, V0, V1, V2⟩ := hY.down
    have CB := FlushesArithT.bc_fin hB hW hlim h16 hB8 hBlo hBhi hFB G2 F2 G3 F3 G4 F4 hret1_14 hret1_20 hret1_15
      hret1_16 ⟨hret1_17, hret1_18⟩ rfl hret2_14 hret2_20 hret2_15 hret2_16 ⟨hret2_17, hret2_18⟩ rfl
    have hlay := env.layout
    have htl := hW.top_le
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have x2 := hret2_14.2.1
    have hN2 : (env.next m2).toNat ≤ (env.next m).toNat + 1353 := by omega
  · refine bcPreB_ofA ?_ ?_
    · have hfl2 := fl_out hlim hret2_14 (by omega) (fun x hx => by
        have := tout (d := top + 18446744073709551312#64) rfl x hx; exact .inl (by omega))
        (fl_out hlim hret1_14 (by omega) (fun x hx => by
          have := tout (d := top + 18446744073709551552#64) rfl x hx; exact .inl (by omega)) hfl)
      have v0 := fv_call (d := top + 18446744073709551312#64) hlim htl hret2_14 (tout rfl) (by omega)
        (.inr (by omega)) (fv_call (d := top + 18446744073709551552#64) hlim htl hret1_14 (tout rfl) (by omega)
        (.inr (by omega)) V0)
      have kM : ∀ x : Word, x.toNat < (env.next M).toNat → m2.getMem x = M.getMem x := fun x hx =>
        (keep_call hret2_14 (by omega) (.inr (by omega)) fun h => by
          have := tout (d := top + 18446744073709551312#64) rfl x h; omega).trans
        (keep_call hret1_14 (by omega) (.inr hx) fun h => by
          have := tout (d := top + 18446744073709551552#64) rfl x h; omega)
      have k1 : ∀ x : Word, x.toNat < (env.next m1).toNat → m2.getMem x = m1.getMem x := fun x hx =>
        keep_call hret2_14 (by omega) (.inr hx) fun h => by
          have := tout (d := top + 18446744073709551312#64) rfl x h; omega
      exact cpB_vals hlim htl (by omega) hNB hlo1 (by omega) n1 n2 x2 hfl2 v0 V1 V2
        (formIn_lo hret1_16 hlo2) (formIn_lo hret2_16 (by omega)) kM k1 CB.2 _ rfl rfl rfl
    unfold Fits; rw [bc_eqA]
    exact fitX' (pair_le_base CB.1.2.1 CB.1.2.2 CB.1.1.1.1 rfl)
      (le_cpB hB120 hlim hna hN2 _ _ _ _ _ _ _ _ _ _ _ _) hb' t0 hfit
  · have hbn := nextX' (pair_le_base CB.1.2.1 CB.1.2.2 CB.1.1.1.1 rfl)
      (le_cpB hB120 hlim hna hN2 _ _ _ _ _ _ _ _ _ _ _ _) hb' (bcPostB_nextA hret3_16)
    unfold BCPostB BytecodeF.PostF at hret3_16
    obtain ⟨⟨hPT, hv3⟩, -⟩ := hret3_16
    have hv3' : FlushesIn env m3 (self top) (Model.FlushesRust.bytecode fl0 0 12 (R .x18).toNat ops) := hv3
    rw [h18] at hv3'
    exact hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h9
      (FlushesArithT.b_post CB.1 hW hlim hret3_14 hret3_17 hret3_15 (by unfold FlushesArithT.BPost; exact hPT) rfl)
      hv3' hbn

end Mid

/-- `state_step`'s no-abort precondition after the prologue: `self` empty, so `pair`'s budget at most `446`. -/
theorem ss_preA {m M : MachineState} {R : Reg → Word} (h : FlushesSetF.SSPreF env R M)
    (hF : FlushesFormT env M (R .x10)) (hlo : ∀ x, FlushesMoveT.FFoot M (R .x10) x → (env.next m).toNat ≤ x.toNat)
    (hmM : (env.next m).toNat = (env.next M).toNat) (hfit : (env.next m).toNat + 946 ≤ env.heapEnd.toNat) :
    SSPreB env R M := by
  unfold FlushesSetF.SSPreF StateStepF.PreF at h
  unfold SSPreB StateStepB.PreB Fits StateStepB.ssBudget StateDerivedB.sdBudget
  refine ⟨⟨h.2, ?_⟩, h.1.2⟩
  have := pair_le_base hF hlo hmM.le rfl
  omega

/-- **`NEXT` after `state_step`** from the prologue: at most `946` above entry. -/
theorem ss_le {m M M' : MachineState} {R r' : Reg → Word} (h : SSPostB env R M r' M')
    (hF : FlushesFormT env M (R .x10)) (hlo : ∀ x, FlushesMoveT.FFoot M (R .x10) x → (env.next m).toNat ≤ x.toNat)
    (hmM : (env.next m).toNat = (env.next M).toNat) : (env.next M').toNat ≤ (env.next m).toNat + 946 := by
  unfold SSPostB StateStepB.ssBudget StateDerivedB.sdBudget at h
  have := pair_le_base hF hlo hmM.le rfl
  have := h.1.2
  omega

/-! ## The entry -/

/-- The prologue writes only the stack: `NEXT` kept. -/
theorem st0_next {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) : env.next (FlushesArithT.st0 m top ret regs) = env.next m := by
  have hlay := env.layout
  have htl := hW.top_le
  have := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551584#64) (k := 32) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551240#64) (k := 376) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551248#64) (k := 368) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551256#64) (k := 360) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551264#64) (k := 352) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551272#64) (k := 344) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551280#64) (k := 336) rfl (by omega)
  show (FlushesArithT.st0 m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr
  unfold FlushesArithT.st0; repeat rw [get_ne (by omega)]

/-- The no-abort precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreB env regs m

theorem preBS_eq : PreBS env = PreB env := by unfold PreBS; rfl

set_option rv_sym.heap true in
/-- **`flushes_arith` never aborts** where the heap holds `arT (bcA opcode)`, and returns
    `Model.flushesArithRust opcode multiply`, with 384 bytes of stack beyond its callees'. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    (hd2 : DataRef.InData env [(L.d_c48_d54022a9, d_c48_d54022a9_words)])
    (hd3 : DataRef.InData env [(L.d_c72_414ecd3a, d_c72_414ecd3a_words)])
    (hck0 : env.heapEnd.toNat ≤ (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo).toNat ∧
      (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo).toNat + 16 ≤ env.nextAddr.toNat)
    (hck1 : env.heapEnd.toNat ≤ (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo).toNat ∧
      (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {need needS needA needC needB needP needM needSM needD needY : Nat} (hnS : 384 + needS ≤ need)
    (hnA : 384 + needA ≤ need) (hnC : 384 + needC ≤ need) (hnK : 384 + Constant.need ≤ need)
    (hnB : 384 + needB ≤ need) (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need) (hnSM : 384 + needSM ≤ need)
    (hnD : 384 + needD ≤ need) (hnY : 384 + needY ≤ need)
    (hss : HoldsT env p L.stateStep.idx needS (SSPreB env) (SSPostB env) PairT.OutT)
    (hal : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hcol : ColBF env p L.col.idx needC) (hconst : ConstBF env p L.constant.idx)
    (hbc : ∀ fl ops, HoldsT env p L.bytecode.idx needB (BytecodeB.PreB env fl ops)
      (fun regs m r' m' => BytecodeF.PostF env fl ops regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BytecodeB.bcBudget ops regs m) PairT.OutT)
    (hprod : ProdAB env p L.prod.idx needP)
    (hmc : ∀ fl addr c cols, HoldsT env p L.memoryCols.idx needM (MemoryColsB.PreB env fl addr c cols)
      (fun regs m r' m' => (MemoryColsF.PostF env fl addr cols regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryColsB.mcBudget addr c cols regs m) ∧
        PairFootT.Grows env m m' (regs .x10)) PairT.OutT)
    (hsm : ∀ lane, HoldsT env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needSM (SumMapB.PreB env lane)
      (fun regs m r' m' => SumMapF.PostF env lane regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumMapB.mapBudget (SumMapF.mapF lane) lane.length) SumArr3T.OutT)
    (hadd : FormAddGB.SpecGB env p L.add.idx needD)
    (hmem : ∀ fl addr c vals, HoldsT env p L.memory.idx needY (MemoryB.PreB env fl addr c vals)
      (fun regs m r' m' => (MemoryF.PostF env fl addr vals regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryB.memBudget addr c vals regs m) ∧
        PairFootT.Grows env m m' (regs .x10)) PairT.OutT)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) : SpecB env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ BytecodeB.FitsS env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m) := by
    rw [BytecodeB.fitsS_eq]; exact hal
  have hbc' : HoldsT env p L.bytecode.idx needB (BCPreB env fl0 ops) (BCPostB env fl0 ops) PairT.OutT := by
    unfold BCPreB BCPostB; exact hbc _ _
  have hmcF : ∀ fl addr c cols, HoldsT env p L.memoryCols.idx needM (MCPreB env fl addr c cols)
      (MCPostB env fl addr c cols) PairT.OutT := by
    unfold MCPreB MCPostB; exact hmc
  have hmemF : ∀ fl addr c vals, HoldsT env p L.memory.idx needY (MPreB env fl addr c vals)
      (MPostB env fl addr c vals) PairT.OutT := by
    unfold MPreB MPostB; exact hmem
  have hcolA := BytecodeB.colAB_of hcol
  suffices h : HoldsT env p i need (PreBS env) (PostF env) OutT by rwa [preBS_eq] at h
  rv_autoT hp stop [76] with [hL] using [hss, hal', hcolA, hpanic]
  all_goals
    have hPB : PreB env regs m := by rw [← preBS_eq]; exact hpre_6
    have hfit : (env.next m).toNat + aT (FlushesJumpTailB.step (FlushesJumpTailB.step 1353 (bcA (regs .x11)))
        mcA1) mcA2 (brT sb0 sb1 aA1 aA2) (mmT mmS mmA) ≤ env.heapEnd.toNat := hPB.2
    have hE : (env.next m).toNat + 1353 ≤ env.heapEnd.toNat := Nat.le_trans (Nat.add_le_add_left t00 _) hfit
    have hP : PreT env regs m := hPB.1
    clear hPB
    have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
    obtain ⟨hB0, hS0⟩ := FlushesArithT.st0_ok (ret := ret) (regs := regs) hpre_8 hlim hpre_7 hpre_4 hpre_5
    have hn0 := st0_next (ret := ret) (regs := regs) hpre_8 hlim
    have hn0' := congrArg BitVec.toNat hn0
  · exact ss_preA (ss0F (by omega) hS0 _ rfl rfl) hB0.2.1 hB0.2.2 hn0'.symm (by omega)
  all_goals have N1 := ss_le hret1_16 hB0.2.1 hB0.2.2 hn0'.symm
  · rw [BytecodeB.fitsS_eq]
    simp only [Fits, Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]
    omega
  all_goals
    have N2 := hret2_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat] at N2
  all_goals try (simp only [ColB.colBudget]; omega)
  have hlay := env.layout
  have htl := hpre_8.top_le
  unfold SSPostB at hret1_16
  obtain ⟨⟨hS1, -⟩, hv, hg⟩ := hret1_16
  have hFF := hS1.1
  obtain ⟨hB6, hBlo, hBhi, hFB, G2, F2, G3, F3, G4, F4⟩ := FlushesArithT.en_fin hB0 hpre_8 hlim hpre_7 hret1_14
    hret1_17 hret1_15 (by unfold FlushesArithT.SSPost StateStepFootT.PostF; exact ⟨hS1, hg⟩) rfl hret2_14 hret2_15
    hret2_16 hret2_17 hret2_18 hret2_20 hret4_14 hret4_15 hret4_16 ⟨hret4_17, hret4_18⟩ hret4_20 rfl hret5_14
    hret5_15 hret5_16 ⟨hret5_17, hret5_18⟩ hret5_20 rfl hret6_14 hret6_15 hret6_16 ⟨hret6_17, hret6_18⟩ hret6_20 rfl
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have e376 := FlushesArithBaseT.self_toNat (top := top) (by omega)
  have a3 : (r2 .x10).toNat + 120 = (env.next m2).toNat := hret2_18
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have n4 := hret4_14.1
  have n5 := hret5_14.1
  have n6 := hret6_14.1
  have x2 := hret2_14.2.1
  have x4 := hret4_14.2.1
  have fl1' := FlushesInBuild.FlIn.of (env := env) (a := self top) hv hFF.1 hFF.2.1
  have fl2' : FlIn env (env.next m1).toNat m2 (self top) fl0 :=
    fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
      fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
  have fl4' := fl_out hlim hret4_14 (by omega) (fun x hx => by
    have := tout (d := r2 .x10) (by rfl) x hx; exact .inr ⟨by omega, by omega⟩) fl2'
  have fl5' := fl_out hlim hret5_14 (by omega) (fun x hx => by
    have := tout (d := top + 18446744073709551504#64) rfl x hx; exact .inl (by omega)) fl4'
  have fl6' := fl_out hlim hret6_14 (by omega) (fun x hx => by
    have := tout (d := top + 18446744073709551528#64) rfl x hx; exact .inl (by omega)) fl5'
  have V0 : FormIn (env.next m2) (env.next m4) m4 (r2 .x10) (Model.colRust 2 0) := hret4_16
  have V1 : FormIn (env.next m2) (env.next m5) m5 (top + 18446744073709551504#64) (Model.colRust 3 0) :=
    formIn_lo hret5_16 n4
  have V2 : FormIn (env.next m2) (env.next m6) m6 (top + 18446744073709551528#64) (Model.colRust 4 0) :=
    formIn_lo hret6_16 (by omega)
  have V0 := fv_call (d := top + 18446744073709551504#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551528#64) hlim htl hret6_14 (tout rfl) (by omega)
    (.inr (by omega)) V0
  have V1 := fv_call (d := top + 18446744073709551528#64) hlim htl hret6_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have hX76 : (env.next m6).toNat ≤ (env.next m).toNat + 1259 := by omega
  have Cf := FlushesArithJoinB.finB hp hL hnP hnY hprod hmemF hk hpre_3 hpre_8 hpre_7 hpre_2 hP hfit
  have Cs2 := FlushesArithJoinB.sumA2B hp hL hpre_3 hpre_8 hpre_7 hfit hnSM hsm hd3 rfl
    (brS_le (s0 := sb0) (s1 := sb1) (a1 := aA1) (a2 := aA2)) (mmS_le (s := mmS) (a := mmA)) Cf
  have Cs1 := FlushesArithJoinB.sumA1B hp hL hpre_3 hpre_8 hpre_7 hfit hnSM hsm hd2 rfl
    (brS_le (s0 := sb0) (s1 := sb1) (a1 := aA1) (a2 := aA2)) Cs2
  have Cb := FlushesArithJoinB.addBB hp hL hpre_3 hpre_8 hpre_7 hfit hnC hnD hcol hadd rfl
    (brA_le (s0 := sb0) (s1 := sb1) (a1 := aA1) (a2 := aA2)) (mmA_le (s := mmS) (a := mmA)) Cf
  have Ca := FlushesArithJoinB.addAB hp hL hpre_3 hpre_8 hpre_7 hfit hnC hnD hcol hadd rfl
    (brA_le (s0 := sb0) (s1 := sb1) (a1 := aA1) (a2 := aA2)) Cb
  have Cc2 := cols2B hp hL hpre_3 hpre_8 hpre_7 hfit hnP hnM hprod hmcF hd1 hck1 rfl Cs1 Ca
  have Cc1 := cols1B hp hL hpre_3 hpre_8 hpre_7 hfit hnP hnM hprod hmcF hd0 hck0 rfl Cc2
  exact bcB hp hL hpre_3 hpre_8 hpre_7 hfit hnK hnB hconst hbc' rfl Cc1 _ _ (r2 .x10) _ (env.next m2)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hB6 hret2_17 hBlo hBhi hFB G2 F2 G3 F3 G4 F4
    fl6' (by omega) (by omega) (by omega) V0 V1 V2 hX76

/-! ## The heap use -/

/-- **`PreB` at the heap end `NEXT + arT (bcA opcode)`**: `PreT` reads no heap. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + arT (bcA (regs .x11)) = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, -, ⟨hP, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + arT (bcA (regs .x11)) ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := hle ▸ hf'
  refine ⟨hP, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`flushes_arith`'s heap use**: `NEXT` at most `arT (bcA opcode)` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + arT (bcA (regs .x11)))
      OutT :=
  HoldsT.within (Pre := fun e => PreB e) (B := fun regs _ => arT (bcA (regs .x11))) h hl
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.FlushesArithB

/-- info: 'Rv64mc.Proof.Layout.FlushesArithB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesArithB.totalB

/-- info: 'Rv64mc.Proof.Layout.FlushesArithB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesArithB.within

