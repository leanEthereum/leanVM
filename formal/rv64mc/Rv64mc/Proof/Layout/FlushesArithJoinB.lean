/-
  Rv64mc.Proof.Layout.FlushesArithJoinB

  The parts of `flushes_arith` (188) from the branch on `multiply` to the return with no abort: `FlushesArithF`'s
  `sumA1F`, `sumA2F`, `addAF`, `addBF` and `fin_okF` over the callees' no-abort contracts (`sumA1B`, `sumA2B`,
  `addAB`, `addBB`, `finB`). `NEXT` is carried as a bound above entry: `D3 + c2 + pb D3` at the branch (what the run
  used before it, `c2` the second `memory_cols`' budget but for `pair`'s), then each branch's calls, at most `br`
  together, then the join's `prod` and `memory`. The budget is `aT D3 c2 br mm`, `mm` at least `memory`'s but for
  `pair`'s at either branch's two values. `pair`'s budget at `memory` is bounded through `Base` (`pair_le_base`):
  `self`'s footprint lies at or above `NEXT` at entry, and its buffers below `NEXT`.

  ## Main definitions

  * `aT`, `SMPreB`, `SMPostB`, `At432B`, `At264B`, `At370B`

  ## Main results

  * `pair_le_base`, `fitM`, `nxtM`, `fitA`, `bndA`, `finB`, `sumA1B`, `sumA2B`, `addAB`, `addBB`
-/

import Rv64mc.Proof.Layout.FlushesArithF
import Rv64mc.Proof.Layout.FlushesDerefTailB
import Rv64mc.Proof.Layout.SumMapB
import Rv64mc.Proof.Layout.FormAddGB

namespace Rv64mc.Proof.Layout.FlushesArithJoinB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot buf_lt)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV formIn_mono)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn)
open Rv64mc.Proof.Layout.FlushesDerefVals (tout)
open Rv64mc.Proof.Layout.FlushesArithBaseT (Base self cs)
open Rv64mc.Proof.Layout.FlushesArithPartsT (PreT PostT OutT cpv cpS shf sha JRegs BRegs Keep prod_ok cpS_ok)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40)
open Rv64mc.Proof.Layout.FlushesArithVals (fl3 lane0 lane1 fl_eqS fl_eqA fl_out cpv_mv exA lane_sv mem_preF
  fin_flushes)
open Rv64mc.Proof.Layout.FlushesArithF (PostF cpv_keep prod_keep sum_step keep_shf add_step keep_sha addv_keep
  colv_keep)
open Rv64mc.Proof.Layout.FlushesSetB (pb ProdAB cap_le le_s5)
open Rv64mc.Proof.Layout.FlushesDerefTailB (memRest MPreB MPostB mPostB_elim mPostB_next memPreB_of mem_eq)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget)
open Rv64mc.Gen.Verifier.Layout.FlushesArith (Link tmpl d_c48_d54022a9_words d_c72_414ecd3a_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The budget -/

/-- **The heap from the branch on**, `D3 + c2 + pb D3` used before it: the branch's calls (`br`), the join's `prod`
    and `memory` (`mm` but for `pair`'s). -/
def aT (D3 c2 br mm : Nat) : Nat :=
  FlushesJumpTailB.step D3 (c2 + br) + mm + pb (FlushesJumpTailB.step D3 (c2 + br))

/-- **`pair`'s budget at a `Flushes` under `Base`**: its footprint at or above `NEXT` at entry, its buffers below
    `NEXT` now. -/
theorem pair_le_base {m M : MachineState} {a : Word} {R : Reg → Word} (hF : FlushesFormT env M a)
    (hlo : ∀ x, FFoot M a x → (env.next m).toNat ≤ x.toNat) (hmM : (env.next m).toNat ≤ (env.next M).toNat)
    (r10 : R .x10 = a) :
    PairB.pairBudget R M + 6 * (env.next m).toNat ≤ 6 * (env.next M).toNat + 446 := by
  obtain ⟨hV1, hV2, -⟩ := hF
  have c1 := cap_le (m := m) (N := (env.next M).toNat) hV1 fun x l1 l2 => ⟨hlo x (.inl ⟨l1, l2⟩), buf_lt hV1 l1 l2⟩
  have c2 := cap_le (m := m) (N := (env.next M).toNat) hV2 fun x l1 l2 =>
    ⟨hlo x (.inr (.inl ⟨l1, l2⟩)), buf_lt hV2 l1 l2⟩
  unfold PairB.pairBudget PairB.g24
  rw [r10]
  omega

/-- **`memory`'s `Fits`** at the join, after the `prod`. -/
theorem fitM {n0 n p E X D3 c2 br mm : Nat} (hp : p + 6 * n0 ≤ 6 * n + 446)
    (hn : n ≤ n0 + (D3 + c2 + pb D3 + br + 70)) (hX : X ≤ mm) (hE : n0 + aT D3 c2 br mm ≤ E) :
    n + (X + p) ≤ E := by
  unfold aT FlushesJumpTailB.step pb at hE; unfold pb at hn; omega

/-- **The join's `prod`'s `Fits`.** -/
theorem nxtM {n0 n E D3 c2 br mm : Nat} (hn : n ≤ n0 + (D3 + c2 + pb D3 + br)) (hE : n0 + aT D3 c2 br mm ≤ E) :
    n + 70 ≤ E := by
  unfold aT FlushesJumpTailB.step pb at hE; unfold pb at hn; omega

/-- **A call's `Fits`** inside the branch, its budget `a` the closed `a1`. -/
theorem fitA {n0 n x a a1 E T : Nat} (hn : n ≤ n0 + x) (ha : a = a1) (hk : x + a1 ≤ T) (hE : n0 + T ≤ E) :
    n + a ≤ E := by
  omega

/-- **The heap used after a call** inside the branch. -/
theorem bndA {n0 n n' x a a1 : Nat} (hn : n ≤ n0 + x) (h : n' ≤ n + a) (ha : a = a1) : n' ≤ n0 + (x + a1) := by
  omega

theorem aT_br {n0 E D3 c2 br mm : Nat} (hE : n0 + aT D3 c2 br mm ≤ E) : n0 + (D3 + c2 + pb D3 + br) ≤ E := by
  unfold aT FlushesJumpTailB.step pb at hE; unfold pb; omega

/-! ## The join -/

/-- `finB`'s continuation at the join, as the branches hand it on: `At432`'s, the heap used, and `memory`'s budget
    at the two values at most `mm`. -/
abbrev At432B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D3 c2 br mm : Nat) : Prop :=
  ∀ V R M N (r0 r1 : Form), JRegs top regs V R → Base env ret top regs m M →
    top.toNat - 256 ≤ V.toNat → V.toNat + 48 ≤ top.toNat - 64 → V.toNat % 8 = 0 →
    FormT env M V → FormT env M (V + 24#64) → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
    N ≤ (env.next M).toNat → FormIn 0#64 (env.next M) M V r0 → FormIn 0#64 (env.next M) M (V + 24#64) r1 →
    Model.FlushesRust.memory (fl3 (regs .x11).toNat) (Model.prodRust 1 4 0) 11 [r0, r1] =
      Model.flushesArithRust (regs .x11).toNat (regs .x12 != 0#64) →
    (env.next M).toNat ≤ (env.next m).toNat + (D3 + c2 + pb D3 + br) →
    memRest (Model.prodRust 1 4 0) 11 [r0, r1] ≤ mm →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 432, ret, top⟩ :: rest, R, M⟩

section Fin

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {D3 c2 br mm : Nat} {need needP needM : Nat} (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need)
    (hprod : ProdAB env p L.prod.idx needP)
    (hmem : ∀ fl addr c vals, HoldsT env p L.memory.idx needM (MPreB env fl addr c vals)
      (MPostB env fl addr c vals) PairT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hfit : (env.next m).toNat + aT D3 c2 br mm ≤ env.heapEnd.toNat)
include hp hL hnP hnM hprod hmem hk hneed hW h16 h2 hpre hfit

set_option rv_sym.heap true in
/-- **From the join** (instruction 216): `FlushesArithF.fin_okF` with no abort. -/
theorem finB : At432B env p i Q ret top rest regs m D3 c2 br mm := by
  intro V R M N ra rb hR hB hV1 hV2 hV3 G0 G1 hfl hN w0 w1 heq hX hmm
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hlay := env.layout
  have htl := hW.top_le
  have hxM := hB.1.1.2.1
  have hmem' := hmem (fl3 (regs .x11).toNat) (Model.prodRust 1 4 0) 11 [ra, rb]
  obtain ⟨w0', w1'⟩ := cpv_mv (top := top) (V := V) (M := M) (by omega) htl (by omega) w0 w1
  have hfl' : FlIn env N (cpv M top V) (self top) (fl3 (regs .x11).toNat) := by
    have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
    exact hfl.keep (fun x hx => cpv_keep (by omega) (.inl (by omega)))
      fun b l1 l2 => cpv_keep (by omega) (.inl (by omega))
  have hn1 : (env.next (cpv M top V)) = env.next M := cpv_keep (by omega) (.inl (by omega))
  rw [← hn1] at w0' w1'
  have hN' : N ≤ (env.next (cpv M top V)).toNat := by rw [hn1]; exact hN
  have hY := PLift.up (And.intro hB (And.intro G0 (And.intro G1 (And.intro hfl' (And.intro w0' (And.intro w1'
    (And.intro hN' hX)))))))
  clear hB G0 G1 hfl w0 w1 hfl' w0' w1' hN' hn1 hX
  rv_introT hR
  rv_symT hp with [hL, hlim] using [hprod, hmem']
  all_goals
    obtain ⟨hB, G0, G1, hfl, w0, w1, hN, hX⟩ := hY.down
    obtain ⟨hBc, hnc, Gc0, Gc1⟩ := FlushesArithPartsT.cpv_ok hB hW hlim h16 hV1 hV2 G0 G1
  · have hX' : (env.next (cpv M top V)).toNat ≤ (env.next m).toNat + (D3 + c2 + pb D3 + br) := by
      rw [hnc]; exact hX
    unfold ProdB.prodBudget; exact nxtM hX' hfit
  all_goals
    obtain ⟨hB1, P1, H0, H1⟩ := prod_ok hBc hW hlim h16 Gc0 Gc1 hret1_14 hret1_20 hret1_15
      (hW.after hB.1.2.1 hB.1.1.1).next_ge hret1_16
      ⟨hret1_17, hret1_18⟩ rfl
    obtain ⟨hfl1, v0, v1, hN1⟩ := prod_keep (M := cpv M top V) hlim htl hret1_14 rfl hN hfl w0 w1
  · refine memPreB_of ?_ ?_
    · refine mem_preF (by omega) ?_ (hfl1.get hN1) (formIn_lo hret1_16 (by simp)) v0 v1 rfl rfl rfl rfl
      rw [show MemoryT.PreT env = FlushesArithPartsT.MPre env from by unfold FlushesArithPartsT.MPre; rfl]
      exact FlushesArithPartsT.mem_pre hB1 hW hlim h16 P1 H0 H1 rfl rfl rfl rfl
    unfold Fits; rw [mem_eq]
    exact fitM (pair_le_base hB1.2.1 hB1.2.2 hB1.1.1.1 rfl) (bndA hX hret1_19 rfl) hmm hfit
  all_goals
    obtain ⟨hv2, hP2, hg2⟩ := mPostB_elim hret2_16
    have hB2 : Base env ret top regs m m2 := FlushesArithBaseT.base_flush hB1 hW hlim hret2_14 hret2_17 hret2_15 rfl
      hP2 hg2
    have hS := hB2.1.2.2.2
    simp only [Runtime.SavedT.Saved] at hS
    obtain ⟨s8, s16, s24, s32, s40, -⟩ := hS
  · exact s8
  · obtain ⟨hP, hFr, hSt⟩ := cpS_ok hB2 hW hlim h16 h2 hpre
    have hvo : FlushesIn env (cpS m2 top (regs .x10)) (regs .x10)
        (Model.FlushesRust.memory (fl3 (regs .x11).toNat) (Model.prodRust 1 4 0) 11 [ra, rb]) :=
      fin_flushes hW hlim hpre h2 hB2 hv2
    rw [heq] at hvo
    exact ⟨⟨rfl, s16, s24, s32, s40, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hFr, hSt, hP _, hvo⟩

end Fin

/-! ## The multiplying branch -/

/-- The sum's no-abort precondition, sealed. -/
@[irreducible] def SMPreB (env : Env) (lane : List (Nat × Nat × Nat)) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  SumMapB.PreB env lane regs m

/-- The sum's functional postcondition and heap use, sealed. -/
@[irreducible] def SMPostB (env : Env) (lane : List (Nat × Nat × Nat)) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  SumMapF.PostF env lane regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + SumMapB.mapBudget (SumMapF.mapF lane) lane.length

/-- `sumA2B`'s continuation, as `sumA1B` hands it on: `At264`'s and the heap used. -/
abbrev At264B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (x : Nat) : Prop :=
  ∀ R M N, BRegs top regs R → Base env ret top regs m M → FormT env M (top + 18446744073709551456#64) →
    FormIn 0#64 (env.next M) M (top + 18446744073709551456#64) (Model.formSumRust (SumMapF.mapF lane0)) →
    FlIn env N M (self top) (fl3 (regs .x11).toNat) → N ≤ (env.next M).toNat → (regs .x12 != 0#64) = true →
    (env.next M).toNat ≤ (env.next m).toNat + x →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩

/-- `addBB`'s continuation, as `addAB` hands it on: `At370`'s and the heap used. -/
abbrev At370B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (x : Nat) : Prop :=
  ∀ R M N, BRegs top regs R → Base env ret top regs m M → FormT env M (top + 18446744073709551360#64) →
    Fresh40 M (top + 18446744073709551360#64) (env.next m).toNat (env.next M).toNat →
    FormIn 0#64 (env.next M) M (top + 18446744073709551360#64) (Model.addRust (Model.colRust 5 0) (Model.colRust 7 0)) →
    FlIn env N M (self top) (fl3 (regs .x11).toNat) → N ≤ (env.next M).toNat → (regs .x12 != 0#64) = false →
    (env.next M).toNat ≤ (env.next m).toNat + x →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 370, ret, top⟩ :: rest, R, M⟩

section Mid

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {D3 c2 br mm : Nat} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + aT D3 c2 br mm ≤ env.heapEnd.toNat)
include hp hL hneed hW h16 hfit

set_option rv_sym.heap true in
/-- **The first sum** (instruction 111): `FlushesArithF.sumA1F` with no abort. -/
theorem sumA1B {needS s0 s1 : Nat} (hnS : 384 + needS ≤ need)
    (hsm : ∀ lane, HoldsT env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needS (SumMapB.PreB env lane)
      (fun regs m r' m' => SumMapF.PostF env lane regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumMapB.mapBudget (SumMapF.mapF lane) lane.length) SumArr3T.OutT)
    (hd0 : DataRef.InData env [(L.d_c48_d54022a9, d_c48_d54022a9_words)])
    (e0 : SumMapB.mapBudget (SumMapF.mapF lane0) lane0.length = s0) (hbr : s0 + s1 ≤ br)
    (h264 : At264B env p i Q ret top rest regs m (D3 + c2 + pb D3 + s0)) :
    ∀ R M N, BRegs top regs R → Base env ret top regs m M → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
      N ≤ (env.next M).toNat → (regs .x12 != 0#64) = true →
      (env.next M).toNat ≤ (env.next m).toNat + (D3 + c2 + pb D3) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩ := by
  have hsm' : HoldsT env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needS (SMPreB env lane0) (SMPostB env lane0)
      SumArr3T.OutT := by unfold SMPreB SMPostB; exact hsm lane0
  intro R M N hR hB hfl hN hmu hX
  have hE := aT_br hfit
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hY := PLift.up (And.intro hB (And.intro hfl (And.intro hN hX)))
  clear hB hfl hN hX
  rv_introT hR
  rv_symT hp stop [264] with [hL, hlim] using [hsm']
  all_goals obtain ⟨hB, hfl, hN, hX⟩ := hY.down
  · exact hB.1.1.2.1
  · unfold SMPreB SumMapB.PreB SumMapF.PreF
    refine ⟨⟨?_, lane_sv hd0 hW rfl (by decide) (by decide) (by decide) (fun n hn => ?_) rfl rfl⟩, by decide, ?_⟩
    · rw [show SumMapT.PreT env = FlushesArithPartsT.SPre env from by unfold FlushesArithPartsT.SPre; rfl]
      exact FlushesArithPartsT.s_pre hd0 hW hlim h16 (n := 6) rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl
    · have hn2 : n < 2 := hn
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    · unfold Fits; beta_reduce; rw [e0]; omega
  · have hlay := env.layout
    unfold SMPostB SumMapF.PostF at hret1_16
    obtain ⟨⟨hP, hSV⟩, hb⟩ := hret1_16
    rw [e0] at hb
    obtain ⟨hB1, P1, k1⟩ := FlushesArithPartsT.s_call hB hW hlim h16 hret1_14 hret1_17 hret1_15
      (by unfold FlushesArithPartsT.SPost; exact hP) rfl
    obtain ⟨hS1, A1, -, g1⟩ := FlushesArithPartsT.shf_ok (c := 18446744073709551456#64)
      (c8 := 18446744073709551464#64) (c16 := 18446744073709551472#64) (k := 160) hB1 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) P1
    obtain ⟨hfl2, hN2, v2⟩ := sum_step (k := 160) hlim htl hret1_14 rfl hN hfl hSV (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl) (StateDerivedT.add_add rfl)
      fun x hx => g1 x (.inl hx)
    have hn1 : env.next (shf m1 top 18446744073709551456#64 18446744073709551464#64 18446744073709551472#64) =
        env.next m1 := g1 _ (.inl (by omega))
    have hX1 : (env.next (shf m1 top 18446744073709551456#64 18446744073709551464#64
        18446744073709551472#64)).toNat ≤ (env.next m).toNat + (D3 + c2 + pb D3 + s0) := by rw [hn1]; omega
    exact h264 _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hS1 A1 v2 hfl2 hN2 hmu hX1

set_option rv_sym.heap true in
/-- **The second sum** (instruction 132): `FlushesArithF.sumA2F` with no abort. -/
theorem sumA2B {needS s0 s1 : Nat} (hnS : 384 + needS ≤ need)
    (hsm : ∀ lane, HoldsT env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needS (SumMapB.PreB env lane)
      (fun regs m r' m' => SumMapF.PostF env lane regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumMapB.mapBudget (SumMapF.mapF lane) lane.length) SumArr3T.OutT)
    (hd1 : DataRef.InData env [(L.d_c72_414ecd3a, d_c72_414ecd3a_words)])
    (e1 : SumMapB.mapBudget (SumMapF.mapF lane1) lane1.length = s1) (hbr : s0 + s1 ≤ br)
    (hmS : memRest (Model.prodRust 1 4 0) 11 [Model.formSumRust (SumMapF.mapF lane0),
      Model.formSumRust (SumMapF.mapF lane1)] ≤ mm)
    (hnext : At432B env p i Q ret top rest regs m D3 c2 br mm) :
    At264B env p i Q ret top rest regs m (D3 + c2 + pb D3 + s0) := by
  have hsm' : HoldsT env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needS (SMPreB env lane1) (SMPostB env lane1)
      SumArr3T.OutT := by unfold SMPreB SMPostB; exact hsm lane1
  intro R M N hR hB A1 w0 hfl hN hmu hX
  have hE := aT_br hfit
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hY := PLift.up (And.intro hB (And.intro A1 (And.intro w0 (And.intro hfl (And.intro hN hX)))))
  clear hB A1 w0 hfl hN hX
  rv_introT hR
  rv_symT hp stop [432] with [hL, hlim] using [hsm']
  all_goals obtain ⟨hB, A1, w0, hfl, hN, hX⟩ := hY.down
  · exact hB.1.1.2.1
  · unfold SMPreB SumMapB.PreB SumMapF.PreF
    refine ⟨⟨?_, lane_sv hd1 hW rfl (by decide) (by decide) (by decide) (fun n hn => ?_) rfl rfl⟩, by decide, ?_⟩
    · rw [show SumMapT.PreT env = FlushesArithPartsT.SPre env from by unfold FlushesArithPartsT.SPre; rfl]
      exact FlushesArithPartsT.s_pre hd1 hW hlim h16 (n := 9) rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl
    · have hn3 : n < 3 := hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    · unfold Fits; beta_reduce; rw [e1]; omega
  · have hlay := env.layout
    unfold SMPostB SumMapF.PostF at hret1_16
    obtain ⟨⟨hP, hSV⟩, hb⟩ := hret1_16
    rw [e1] at hb
    obtain ⟨hB2, P2, k2⟩ := FlushesArithPartsT.s_call hB hW hlim h16 hret1_14 hret1_17 hret1_15
      (by unfold FlushesArithPartsT.SPost; exact hP) rfl
    have t160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    obtain ⟨hS2, B2, FS2, g2⟩ := FlushesArithPartsT.shf_ok (c := 18446744073709551480#64)
      (c8 := 18446744073709551488#64) (c16 := 18446744073709551496#64) (k := 136) hB2 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) P2
    have A2 := k2 (top + 18446744073709551456#64) (by omega) (by omega) A1
    have hnM := hB2.1.1.2.1
    have A3 := (FlushesArithBaseT.form_mv (d := top + 18446744073709551456#64) A2 FS2 hnM (by omega) (by omega)
      (by omega) (g2 _ (by omega))
      (g2 _ (by rw [toNat_add_ofNat (by omega)]; omega)) (g2 _ (by rw [toNat_add_ofNat (by omega)]; omega))).1
    obtain ⟨hfl2, hN2, w1⟩ := sum_step (k := 136) hlim htl hret1_14 rfl hN hfl hSV (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl) (StateDerivedT.add_add rfl)
      fun x hx => g2 x (.inl hx)
    have w0' := FlushesArithVals.fv_call (d := top + 18446744073709551552#64) hlim htl hret1_14
      (fun x hx => by unfold SumArr3T.OutT InRange at hx; exact hx) (by omega)
      (.inl ⟨by omega, by omega, by omega⟩) w0
    have hn2 : env.next (shf m1 top 18446744073709551480#64 18446744073709551488#64 18446744073709551496#64) =
        env.next m1 := g2 _ (.inl (by omega))
    have w0'' := keep_shf (k := 136) (c := 18446744073709551480#64) (c8 := 18446744073709551488#64)
      (c16 := 18446744073709551496#64) (by omega) (by omega) (by omega) (by omega)
      (fun x hx => g2 x (by rcases hx with h | h; exacts [.inl h, .inr (.inl h)])) w0'
    rw [← hn2] at w0''
    have hX2 : (env.next (shf m1 top 18446744073709551480#64 18446744073709551488#64
        18446744073709551496#64)).toNat ≤ (env.next m).toNat + (D3 + c2 + pb D3 + br) := by rw [hn2]; omega
    refine hnext (top + 18446744073709551456#64) _ _ N (Model.formSumRust (SumMapF.mapF lane0))
      (Model.formSumRust (SumMapF.mapF lane1)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hS2 (by omega) (by omega) (by omega) A3 ?_ hfl2 hN2 w0'' ?_ ?_ hX2 hmS
    · rw [StateDerivedT.add_add (d := 18446744073709551480#64) rfl]; exact B2
    · rw [StateDerivedT.add_add (d := 18446744073709551480#64) rfl]; exact w1
    · rw [hmu]; exact fl_eqS _

set_option rv_sym.heap true in
/-- **The first half of the adding branch** (instruction 155): `FlushesArithF.addAF` with no abort, `add`'s budget
    `a1`. -/
theorem addAB {needC needD a1 a2 : Nat} (hnC : 384 + needC ≤ need) (hnD : 384 + needD ≤ need)
    (hcol : ColBF env p L.col.idx needC) (hadd : FormAddGB.SpecGB env p L.add.idx needD)
    (ha1 : asBudget (Model.colRust 5 0) (Model.colRust 7 0).terms = a1) (hbr : 124 + a1 + 124 + a2 ≤ br)
    (h370 : At370B env p i Q ret top rest regs m (D3 + c2 + pb D3 + (124 + a1))) :
    ∀ R M N, BRegs top regs R → Base env ret top regs m M → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
      N ≤ (env.next M).toNat → (regs .x12 != 0#64) = false →
      (env.next M).toNat ≤ (env.next m).toNat + (D3 + c2 + pb D3) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 310, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hR hB hfl hN hmu hX
  have hE := aT_br hfit
  have hadd' := hadd (env.next M)
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hY := PLift.up (And.intro hB (And.intro hfl (And.intro hN hX)))
  clear hB hfl hN hX
  rv_introT hR
  rv_symT hp stop [370] with [hL, hlim] using [hcol, hadd']
  all_goals obtain ⟨hB, hfl, hN, hX⟩ := hY.down
  · exact hB.1.1.2.1
  all_goals try (simp only [ColB.colBudget]; omega)
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    obtain ⟨hB1, G5, F5, sub1, -⟩ := FlushesArithPartsT.col_ok (k := 64) hB hW hlim h16 (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) hret1_14 hret1_22 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
    obtain ⟨hB2, G7, -, sub2, keep2⟩ := FlushesArithPartsT.col_ok (k := 304) hB1 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) hret2_14 hret2_22 hret2_15 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ rfl
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    obtain ⟨G5', ep, ec⟩ := keep2 (top + 18446744073709551552#64) (by omega) (.inr (by omega)) (by omega) G5
    have n1 := hret2_14.1
    have n0 := hret1_14.1
    have F5' : Fresh40 m2 (top + 18446744073709551552#64) (env.next M).toNat (env.next m2).toNat := by
      unfold Fresh40 at F5 ⊢; rw [ep, ec]; rcases F5 with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩
    have X1 := exA hlim htl hret2_14 rfl ⟨hret1_19, hret1_20⟩ n0 (MemoryIfT.blk_of hret1_16) hret2_16
      ⟨hret2_19, hret2_20⟩
  · refine FlushesArithPartsT.add_pre' (N := (env.next m1).toNat) hW hlim h16 G5' G7 ?_
      (StateDerivedT.FormIn.terms hret2_16 |>.imp id (·.1)) rfl rfl rfl rfl rfl
    unfold Fresh40 at F5 ⊢; rw [ep, ec]; rcases F5 with h | h
    · exact .inl h
    · exact .inr ⟨by omega, h.2⟩
  · refine AddScaledF.hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl, ?_⟩
    unfold Fits; beta_reduce
    exact fitA (bndA (bndA hX hret1_21 rfl) hret2_21 rfl) ha1 (by omega) hE
  · have hF0 := hB.2.1
    have W3 := (AddScaledF.hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have hxm2 := hB2.1.1.2.1
    obtain ⟨hfl1, hN1⟩ : FlIn env N m2 (self top) (fl3 (regs .x11).toNat) ∧ N ≤ (env.next m2).toNat := by
      have h1 := fl_out hlim hret1_14 hN (fun x hx => by
        have := tout (d := top + 18446744073709551552#64) rfl x hx; exact .inl (by omega)) hfl
      exact ⟨fl_out hlim hret2_14 (by omega) (fun x hx => by
        have := tout (d := top + 18446744073709551312#64) rfl x hx; exact .inl (by omega)) h1, by omega⟩
    obtain ⟨hB3, Gr, Fr, -⟩ := FlushesArithPartsT.add_ok (N := (env.next M).toNat) hB2 hW hlim h16 hret3_14
      hret3_18 hret3_15 hret3_16 rfl rfl rfl F5' hn0 (by omega)
      fun x hx => FlushesMoveT.FFoot.lt hF0 (sub1 x (sub2 x hx))
    obtain ⟨hS, GS, FS, -, g⟩ := FlushesArithPartsT.sha_ok (c := 18446744073709551360#64)
      (c8 := 18446744073709551368#64) (c16 := 18446744073709551376#64) (k := 256) hB3 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) Gr Fr
    obtain ⟨hfl3, hN3, v3⟩ := add_step (k := 256) hlim htl hret3_14 rfl rfl F5' (by omega) hxm2 hN1 hfl1 W3.1
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) fun x hx => g x (.inl hx)
    have hn4 : env.next (sha m3 top 18446744073709551360#64 18446744073709551368#64 18446744073709551376#64) =
        env.next m3 := g _ (.inl (by omega))
    have hb3 := bndA (bndA (bndA hX hret1_21 rfl) hret2_21 rfl) W3.2 ha1
    have hX3 : (env.next (sha m3 top 18446744073709551360#64 18446744073709551368#64
        18446744073709551376#64)).toNat ≤ (env.next m).toNat + (D3 + c2 + pb D3 + (124 + a1)) := by
      rw [hn4]; omega
    exact h370 _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hS GS (FlushesArithPartsT.fresh_lo FS hn0)
      v3 hfl3 hN3 hmu hX3

set_option rv_sym.heap true in
/-- **The second half of the adding branch** (instruction 185): `FlushesArithF.addBF` with no abort, `add`'s budget
    `a2`. -/
theorem addBB {needC needD a1 a2 : Nat} (hnC : 384 + needC ≤ need) (hnD : 384 + needD ≤ need)
    (hcol : ColBF env p L.col.idx needC) (hadd : FormAddGB.SpecGB env p L.add.idx needD)
    (ha2 : asBudget (Model.colRust 6 0) (Model.colRust 8 0).terms = a2) (hbr : 124 + a1 + 124 + a2 ≤ br)
    (hmA : memRest (Model.prodRust 1 4 0) 11 [Model.addRust (Model.colRust 5 0) (Model.colRust 7 0),
      Model.addRust (Model.colRust 6 0) (Model.colRust 8 0)] ≤ mm)
    (hnext : At432B env p i Q ret top rest regs m D3 c2 br mm) :
    At370B env p i Q ret top rest regs m (D3 + c2 + pb D3 + (124 + a1)) := by
  intro R M N hR hB G1 F1 w0 hfl hN hmu hX
  have hE := aT_br hfit
  have hadd' := hadd (env.next M)
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hY := PLift.up (And.intro hB (And.intro G1 (And.intro F1 (And.intro w0 (And.intro hfl (And.intro hN hX))))))
  clear hB G1 F1 w0 hfl hN hX
  rv_introT hR
  rv_symT hp stop [432] with [hL, hlim] using [hcol, hadd']
  all_goals obtain ⟨hB, G1, F1, w0, hfl, hN, hX⟩ := hY.down
  · exact hB.1.1.2.1
  all_goals try (simp only [ColB.colBudget]; omega)
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    have t256 := top_sub (top := top) (c := 18446744073709551360#64) (k := 256) rfl (by omega)
    obtain ⟨hB1, G6, F6, sub1, keep1⟩ := FlushesArithPartsT.col_ok (k := 64) hB hW hlim h16 (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) hret1_14 hret1_22 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
    obtain ⟨hB2, G8, -, sub2, keep2⟩ := FlushesArithPartsT.col_ok (k := 304) hB1 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) hret2_14 hret2_22 hret2_15 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ rfl
    obtain ⟨G6', ep, ec⟩ := keep2 (top + 18446744073709551552#64) (by omega) (.inr (by omega)) (by omega) G6
    obtain ⟨G1a, ep1, ec1⟩ := keep1 (top + 18446744073709551360#64) (by omega) (.inl (by omega)) (by omega) G1
    obtain ⟨G1b, ep2, ec2⟩ := keep2 (top + 18446744073709551360#64) (by omega) (.inr (by omega)) (by omega) G1a
    have n0 := hret1_14.1
    have n1 := hret2_14.1
    have F6' : Fresh40 m2 (top + 18446744073709551552#64) (env.next M).toNat (env.next m2).toNat := by
      unfold Fresh40 at F6 ⊢; rw [ep, ec]; rcases F6 with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩
    have X1 := exA hlim htl hret2_14 rfl ⟨hret1_19, hret1_20⟩ n0 (MemoryIfT.blk_of hret1_16) hret2_16
      ⟨hret2_19, hret2_20⟩
  · refine FlushesArithPartsT.add_pre' (N := (env.next m1).toNat) hW hlim h16 G6' G8 ?_
      (StateDerivedT.FormIn.terms hret2_16 |>.imp id (·.1)) rfl rfl rfl rfl rfl
    unfold Fresh40 at F6 ⊢; rw [ep, ec]; rcases F6 with h | h
    · exact .inl h
    · exact .inr ⟨by omega, h.2⟩
  · refine AddScaledF.hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl, ?_⟩
    unfold Fits; beta_reduce
    exact fitA (bndA (bndA hX hret1_21 rfl) hret2_21 rfl) ha2 (by omega) hE
  · have hF0 := hB.2.1
    have hle := G1b.1.2.2
    have W3 := (AddScaledF.hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have hxm2 := hB2.1.1.2.1
    obtain ⟨hfl1, hN1⟩ : FlIn env N m2 (self top) (fl3 (regs .x11).toNat) ∧ N ≤ (env.next m2).toNat := by
      have h1 := fl_out hlim hret1_14 hN (fun x hx => by
        have := tout (d := top + 18446744073709551552#64) rfl x hx; exact .inl (by omega)) hfl
      exact ⟨fl_out hlim hret2_14 (by omega) (fun x hx => by
        have := tout (d := top + 18446744073709551312#64) rfl x hx; exact .inl (by omega)) h1, by omega⟩
    have u1 := colv_keep (d := top + 18446744073709551552#64) hlim htl hret1_14 rfl (by omega) (by omega)
      (by omega) (.inl (by omega)) le_rfl w0
    have u2 := colv_keep (d := top + 18446744073709551312#64) hlim htl hret2_14 rfl (by omega) (by omega)
      (by omega) (.inr (by omega)) n0 u1
    have u3 := addv_keep hlim htl hret3_14 rfl rfl F6' le_rfl (by omega) hxm2 (by omega) (by omega) u2
    obtain ⟨hB3, Gr, Fr, keep3⟩ := FlushesArithPartsT.add_ok (N := (env.next M).toNat) hB2 hW hlim h16 hret3_14
      hret3_18 hret3_15 hret3_16 rfl rfl rfl F6' hn0 (by omega)
      fun x hx => FlushesMoveT.FFoot.lt hF0 (sub1 x (sub2 x hx))
    have G1c := keep3 (top + 18446744073709551360#64) (by omega) (by omega) (.inl (by omega)) (by omega) G1b (by
      rw [ep2, ep1]
      unfold Fresh40 at F1
      rw [ec2, ec1] at hle
      rcases F1 with h | h
      · exact .inl (by omega)
      · exact .inr (by omega))
    obtain ⟨hS, GS, -, FS, g⟩ := FlushesArithPartsT.sha_ok (c := 18446744073709551384#64)
      (c8 := 18446744073709551392#64) (c16 := 18446744073709551400#64) (k := 232) hB3 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) Gr Fr
    have G1d := (FlushesArithBaseT.form_mv (d := top + 18446744073709551360#64) G1c FS hB3.1.1.2.1 (by omega)
      (by omega) (by omega) (g _ (.inl (by omega))) (g _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega)))
      (g _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega)))).1
    obtain ⟨hfl3, hN3, v3⟩ := add_step (k := 232) hlim htl hret3_14 rfl rfl F6' (by omega) hxm2 hN1 hfl1 W3.1
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) fun x hx => g x (.inl hx)
    have hn4 : env.next (sha m3 top 18446744073709551384#64 18446744073709551392#64 18446744073709551400#64) =
        env.next m3 := g _ (.inl (by omega))
    have u4 := keep_sha (k := 232) (c := 18446744073709551384#64) (c8 := 18446744073709551392#64)
      (c16 := 18446744073709551400#64) (by omega) (by omega) (by omega) (by omega) (fun x hx => g x (.inl hx)) u3
    have u5 : FormIn 0#64 (env.next (sha m3 top 18446744073709551384#64 18446744073709551392#64
        18446744073709551400#64)) (sha m3 top 18446744073709551384#64 18446744073709551392#64
        18446744073709551400#64) (top + 18446744073709551360#64) (Model.addRust (Model.colRust 5 0)
        (Model.colRust 7 0)) := by
      rw [hn4]; exact formIn_mono u4 (by have := hret3_14.1; omega)
    have hb3 := bndA (bndA (bndA hX hret1_21 rfl) hret2_21 rfl) W3.2 ha2
    have hX3 : (env.next (sha m3 top 18446744073709551384#64 18446744073709551392#64
        18446744073709551400#64)).toNat ≤ (env.next m).toNat + (D3 + c2 + pb D3 + br) := by
      rw [hn4]; omega
    refine hnext (top + 18446744073709551360#64) _ _ N (Model.addRust (Model.colRust 5 0) (Model.colRust 7 0))
      (Model.addRust (Model.colRust 6 0) (Model.colRust 8 0)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hS (by omega) (by omega) (by omega) G1d ?_ hfl3 hN3 u5 ?_ ?_ hX3 hmA
    · rw [StateDerivedT.add_add (d := 18446744073709551384#64) rfl]; exact GS
    · rw [StateDerivedT.add_add (d := 18446744073709551384#64) rfl]; exact v3
    · rw [hmu]; exact fl_eqA _

end Mid

end Rv64mc.Proof.Layout.FlushesArithJoinB

/-- info: 'Rv64mc.Proof.Layout.FlushesArithJoinB.addBB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesArithJoinB.addBB
