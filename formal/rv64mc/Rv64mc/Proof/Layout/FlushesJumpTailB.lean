/-
  Rv64mc.Proof.Layout.FlushesJumpTailB

  The second half of `flushes_jump` (191) with no abort, from label 79 on: `FlushesJumpTailF`'s parts (`p79B`,
  `p104B`, `p144B`, `p158B`, `p172B`) over the callees' no-abort contracts, as `FlushesSetB`'s. `NEXT` is carried as
  a bound above entry: `j1` at label 104 (what the first half and the five builders used), then one `step` per call
  of `bytecode` or `memory_cols` and the `prod` after it, `pair`'s budget at each bounded by `FlushesSetB.pair_le`.
  The whole budget is `jTot`, a function of `j1` and the calls' budgets but for `pair`'s (`bcRest`, `mcRest`), stated
  over them so that no proof compares closed sums.

  ## Main definitions

  * `bcRest`, `mcRest`, `step`, `jTot`, `bcJ`, `mcC`, `mcD`, `mcF`, `JT`

  ## Main results

  * `bc_eq'`, `mc_eq'`, `fitX`, `nextX`, `jt0` to `jts3`, `bcPreB_of'`, `bcPostB_next`, `mcPostB_next`, `p172B`,
    `p158B`, `p144B`, `p104B`, `p79B`
-/

import Rv64mc.Proof.Layout.FlushesJumpTailF
import Rv64mc.Proof.Layout.FlushesSetB

namespace Rv64mc.Proof.Layout.FlushesJumpTailB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn)
open Rv64mc.Proof.Layout.FlushesSetT (PreT PostT OutT cs Hi Above Above.mono fstep fin_ok pstep cpb_ok cpb fnat
  self_nat)
open Rv64mc.Proof.Layout.FlushesBuildF (fl_keepP fl_call fv_call cpb_vals fin_flushes)
open Rv64mc.Proof.Layout.FlushesSetF (ops z SetVals)
open Rv64mc.Proof.Layout.FlushesSetB (pb pair_le ProdAB BCPreB BCPostB MCPreB MCPostB mcPostB_elim mcPreB_of
  cpb_next le_s5)
open Rv64mc.Proof.Layout.FlushesJumpTailT (At prod48)
open Rv64mc.Proof.Layout.FlushesJumpTailF (bcV addrC addrD addrF mc1V mc2V tailV PostV Col1 mc_preF1)
open Rv64mc.Proof.Layout.LayoutLimbB (ConstBF)
open Rv64mc.Proof.Layout.BytecodeB (ColAB)
open Rv64mc.Proof.Layout.ConcatFormB (ccBudget rsvC)
open Rv64mc.Proof.Layout.SpecExtendFormB (formsB)
open Rv64mc.Gen.Verifier.Layout.FlushesJump (Link tmpl d_c8_f13ee6ed_words d_c8_23d7f42b_words d_c8_aae89fc0_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The budget -/

/-- `bytecode`'s budget over the five operands but for `pair`'s, `count` and `opcode` the words `c`, `o`. -/
def bcRest (c o : Word) : Nat :=
  31 + 47 + (24 * (ops.length + 1) + 7) + 2 * rsvC (ops.length + 1) +
    formsB [Model.constantRust (Model.gpowRust o)] + formsB ops +
    (47 + 62 + 62 + ccBudget BytecodeB.pre0 [Model.colRust c.toNat 1] (BytecodeF.sfx o ops) + 62 +
      ccBudget BytecodeB.pre0 [Model.colRust c.toNat 0] (BytecodeF.sfx o ops))

/-- `memory_cols`' budget but for `pair`'s. -/
def mcRest (addr : Form) (c : Nat) (cols : List Word) : Nat :=
  218 + (47 + 62 + ccBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] [Model.colRust c 1]
      (MemoryColsF.valsM cols) + 62 +
    ccBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] [Model.colRust c 0] (MemoryColsF.valsM cols))

theorem bc_eq' {R : Reg → Word} {M : MachineState} :
    BytecodeB.bcBudget ops R M = bcRest (R .x11) (R .x12) + PairB.pairBudget R M := by
  unfold BytecodeB.bcBudget BytecodeB.tailB bcRest
  omega

theorem mc_eq' {addr : Form} {c : Nat} {cols : List Word} {R : Reg → Word} {M : MachineState} :
    MemoryColsB.mcBudget addr c cols R M = mcRest addr c cols + PairB.pairBudget R M := by
  unfold MemoryColsB.mcBudget MemoryB.memBudget mcRest
  omega

/-- The heap used after a call of budget `x` but for `pair`'s, from `d` used before it, and the `prod` after it. -/
def step (d x : Nat) : Nat := d + x + pb d + 70

/-- **The heap from label 104 on**, `j1` used by then: `bytecode`, three `memory_cols`, a `prod` between each. -/
def jTot (j1 bc m1 m2 m3 : Nat) : Nat :=
  step (step (step j1 bc) m1) m2 + m3 + pb (step (step (step j1 bc) m1) m2)

/-- `bytecode`'s budget at its call (`count = 11`, `opcode = 4`) but for `pair`'s. -/
def bcJ : Nat := bcRest 11#64 4#64

/-- The first `memory_cols`' budget but for `pair`'s. -/
def mcC : Nat := mcRest addrC 8 d_c8_f13ee6ed_words

/-- The second `memory_cols`' budget but for `pair`'s. -/
def mcD : Nat := mcRest addrD 9 d_c8_23d7f42b_words

/-- The third `memory_cols`' budget but for `pair`'s. -/
def mcF : Nat := mcRest addrF 10 d_c8_aae89fc0_words

/-- **The heap `flushes_jump` may use**, `j1` used by label 104. -/
def JT (j1 : Nat) : Nat := jTot j1 bcJ mcC mcD mcF

/-- **A call's `Fits`**: `pair`'s budget bounded through `FInv`, the heap used before it at most `d`. -/
theorem fitX {n0 n N p E X D T : Nat} (hp : p + 6 * n0 ≤ 6 * N + 446) (hNN : N ≤ n) (hn : n ≤ n0 + D)
    (hT : D + X + pb D ≤ T) (hE : n0 + T ≤ E) : n + (X + p) ≤ E := by
  unfold pb at hT; omega

/-- **`NEXT` after a call** and the `prod` after it. -/
theorem nextX {n0 n N p n' X D : Nat} (hp : p + 6 * n0 ≤ 6 * N + 446) (hNN : N ≤ n) (hn : n ≤ n0 + D)
    (h' : n' ≤ n + (X + p)) : n' + 70 ≤ n0 + step D X := by
  unfold step pb; omega

theorem jt0 {j1 bc m1 m2 m3 : Nat} : j1 + bc + pb j1 ≤ jTot j1 bc m1 m2 m3 := by
  unfold jTot step pb; omega

theorem jt1 {j1 bc m1 m2 m3 : Nat} : step j1 bc + m1 + pb (step j1 bc) ≤ jTot j1 bc m1 m2 m3 := by
  unfold jTot step pb; omega

theorem jt2 {j1 bc m1 m2 m3 : Nat} :
    step (step j1 bc) m1 + m2 + pb (step (step j1 bc) m1) ≤ jTot j1 bc m1 m2 m3 := by
  unfold jTot step pb; omega

theorem jt3 {j1 bc m1 m2 m3 : Nat} :
    step (step (step j1 bc) m1) m2 + m3 + pb (step (step (step j1 bc) m1) m2) ≤ jTot j1 bc m1 m2 m3 :=
  Nat.le_refl _

theorem jtj {j1 bc m1 m2 m3 : Nat} : j1 ≤ jTot j1 bc m1 m2 m3 := by
  unfold jTot step pb; omega

theorem le_of_step {a n0 s E : Nat} (h1 : a + 70 ≤ n0 + s) (h2 : n0 + s ≤ E) : a + 70 ≤ E := Nat.le_trans h1 h2

theorem jts1 {j1 bc m1 m2 m3 : Nat} : step j1 bc ≤ jTot j1 bc m1 m2 m3 := by
  unfold jTot step pb; omega

theorem jts2 {j1 bc m1 m2 m3 : Nat} : step (step j1 bc) m1 ≤ jTot j1 bc m1 m2 m3 := by
  unfold jTot step pb; omega

theorem jts3 {j1 bc m1 m2 m3 : Nat} : step (step (step j1 bc) m1) m2 ≤ jTot j1 bc m1 m2 m3 := by
  unfold jTot step pb; omega

theorem bcPreB_of' {fl : Flushes} {R : Reg → Word} {M : MachineState} (h : FlushesBuildF.BCPreF env fl ops R M)
    (hf : Fits env (BytecodeB.bcBudget ops) R M) : BCPreB env fl ops R M := by
  unfold FlushesBuildF.BCPreF at h; unfold BCPreB BytecodeB.PreB; exact ⟨h, hf⟩

theorem bcPostB_next {fl : Flushes} {R r' : Reg → Word} {M M' : MachineState} (h : BCPostB env fl ops R M r' M') :
    (env.next M').toNat ≤ (env.next M).toNat + (bcRest (R .x11) (R .x12) + PairB.pairBudget R M) := by
  unfold BCPostB at h; rw [← bc_eq']; exact h.2

theorem mcPostB_next {fl : Flushes} {addr : Form} {c : Nat} {cols : List Word} {R r' : Reg → Word}
    {M M' : MachineState} (h : MCPostB env fl addr c cols R M r' M') :
    (env.next M').toNat ≤ (env.next M).toNat + (mcRest addr c cols + PairB.pairBudget R M) := by
  unfold MCPostB at h; rw [← mc_eq']; exact h.1.2

/-! ## The parts -/

set_option rv_sym.heap true in
/-- **From label 172** (pc 345): the last `memory_cols`, the copy to `sret`, the return. -/
theorem p172B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {j1 : Nat}
    {need needM : Nat} (hnM : 176 + needM ≤ need) {fl V : Flushes} (hV : tailV fl = V)
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPreB env (mc2V fl) addrF 10 d_c8_aae89fc0_words)
      (MCPostB env (mc2V fl) addrF 10 d_c8_aae89fc0_words) PairT.OutT)
    (hC : Col1 env L.d_c8_aae89fc0 d_c8_aae89fc0_words)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostV env V) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + JT j1 ≤ env.heapEnd.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M N, At env top ret regs m R M N → FlushesIn env M (top + 18446744073709551448#64) (mc2V fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrF →
      (env.next M).toNat ≤ (env.next m).toNat + step (step (step j1 bcJ) mcC) mcD →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 345, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hA0 hv hA hN
  obtain ⟨r2, r8, hH, hM, hF, hD⟩ := hA0
  have hFN := hF.2.2.2
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  replace hv : True → FlushesIn env M (top + 18446744073709551448#64) (mc2V fl) := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrF := fun _ => hA
  rv_introT r2
  rv_symT hp with [hL, hnM] using [hmc]
  all_goals try exact (hM trivial).2.2.1
  all_goals try exact (hM trivial).1.2.1
  · refine mcPreB_of ?_ ?_
    · exact mc_preF1 hW h16 hlim (hF trivial) (hD trivial) hC (hM trivial).2.2.1 (hv trivial) (hA trivial) rfl rfl
        rfl rfl rfl rfl
    unfold Fits; rw [mc_eq']
    exact fitX (pair_le (hF trivial) rfl) hFN hN jt3 hfit
  all_goals
    obtain ⟨hv1, hP1, hg1⟩ := mcPostB_elim hret1_16
    obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP1 hg1
    obtain ⟨-, -, -, t1, t2, t3, -⟩ := id M1
  · exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 M1 F1
    have hvo : FlushesIn env (FlushesSetT.cpo m1 (regs .x10) top) (regs .x10) V := by
      rw [← hV]; exact fin_flushes hW hlim hpre h2 M1 F1 hv1
    rw [r8]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, hPo _, hvo⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact k18
    · rw [Tactic.rf_get_x19]; exact k19
    · rw [Tactic.rf_get_x20]; exact k20
    · rw [Tactic.rf_get_x21]; exact k21
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
  · simp only [MachineState.code_setMem]; rw [hret1_17]; exact (hM trivial).2.1

set_option rv_sym.heap true in
/-- **From label 158** (pc 317): the second `memory_cols`, the last `prod`, then `p172B`. -/
theorem p158B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {j1 : Nat}
    {need needM needP : Nat} (hnM : 176 + needM ≤ need) (hnP : 176 + needP ≤ need) {fl : Flushes}
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPreB env (mc1V fl) addrD 9 d_c8_23d7f42b_words)
      (MCPostB env (mc1V fl) addrD 9 d_c8_23d7f42b_words) PairT.OutT)
    (hprod : ProdAB env p L.prod.idx needP) (hC : Col1 env L.d_c8_23d7f42b d_c8_23d7f42b_words)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + JT j1 ≤ env.heapEnd.toNat)
    (h345 : ∀ R M N, At env top ret regs m R M N → FlushesIn env M (top + 18446744073709551448#64) (mc2V fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrF →
      (env.next M).toNat ≤ (env.next m).toNat + step (step (step j1 bcJ) mcC) mcD →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 345, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, At env top ret regs m R M N → FlushesIn env M (top + 18446744073709551448#64) (mc1V fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrD →
      (env.next M).toNat ≤ (env.next m).toNat + step (step j1 bcJ) mcC →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 317, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hA0 hv hA hN
  obtain ⟨r2, r8, hH, hM, hF, hD⟩ := hA0
  have hFN := hF.2.2.2
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  replace hv : True → FlushesIn env M (top + 18446744073709551448#64) (mc1V fl) := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrD := fun _ => hA
  rv_introT r2
  rv_symT hp stop [345] with [hL, hnM, hnP] using [hmc, hprod]
  all_goals try exact (hM trivial).2.2.1
  all_goals try exact (hM trivial).1.2.1
  · refine mcPreB_of ?_ ?_
    · exact mc_preF1 hW h16 hlim (hF trivial) (hD trivial) hC (hM trivial).2.2.1 (hv trivial) (hA trivial) rfl rfl
        rfl rfl rfl rfl
    unfold Fits; rw [mc_eq']
    exact fitX (pair_le (hF trivial) rfl) hFN hN jt2 hfit
  · unfold ProdB.prodBudget
    exact le_of_step (nextX (pair_le (hF trivial) rfl) hFN hN (mcPostB_next hret1_16))
      (Nat.le_trans (Nat.add_le_add_left jts3 _) hfit)
  have hb := nextX (pair_le (hF trivial) rfl) hFN hN (mcPostB_next hret1_16)
  obtain ⟨hv1, hP1, hg1⟩ := mcPostB_elim hret1_16
  have hv1' : FlushesIn env m1 (top + 18446744073709551448#64) (mc2V fl) := hv1
  obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP1 hg1
  obtain ⟨M2, F2, D2⟩ := prod48 hW h16 hlim M1 F1 hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_20
  have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
  have hv2 := fl_keepP (d := top + 18446744073709551568#64) hlim hret2_14 rfl (by rw [t48]; omega) F1.1 hv1'
  have hA2 : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551568#64) addrF := formIn_lo hret2_16 (by simp)
  exact h345 _ _ _ ⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M2, F2, D2⟩ hv2 hA2
    (le_s5 hb hret2_19)

set_option rv_sym.heap true in
/-- **From label 144** (pc 289): the first `memory_cols`, the second `prod`, then `p158B`. -/
theorem p144B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {j1 : Nat}
    {need needM needP : Nat} (hnM : 176 + needM ≤ need) (hnP : 176 + needP ≤ need) {fl : Flushes}
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPreB env (bcV fl) addrC 8 d_c8_f13ee6ed_words)
      (MCPostB env (bcV fl) addrC 8 d_c8_f13ee6ed_words) PairT.OutT)
    (hprod : ProdAB env p L.prod.idx needP) (hC : Col1 env L.d_c8_f13ee6ed d_c8_f13ee6ed_words)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + JT j1 ≤ env.heapEnd.toNat)
    (h317 : ∀ R M N, At env top ret regs m R M N → FlushesIn env M (top + 18446744073709551448#64) (mc1V fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrD →
      (env.next M).toNat ≤ (env.next m).toNat + step (step j1 bcJ) mcC →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 317, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, At env top ret regs m R M N → FlushesIn env M (top + 18446744073709551448#64) (bcV fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrC →
      (env.next M).toNat ≤ (env.next m).toNat + step j1 bcJ →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 289, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hA0 hv hA hN
  obtain ⟨r2, r8, hH, hM, hF, hD⟩ := hA0
  have hFN := hF.2.2.2
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  replace hv : True → FlushesIn env M (top + 18446744073709551448#64) (bcV fl) := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrC := fun _ => hA
  rv_introT r2
  rv_symT hp stop [317] with [hL, hnM, hnP] using [hmc, hprod]
  all_goals try exact (hM trivial).2.2.1
  all_goals try exact (hM trivial).1.2.1
  · refine mcPreB_of ?_ ?_
    · exact mc_preF1 hW h16 hlim (hF trivial) (hD trivial) hC (hM trivial).2.2.1 (hv trivial) (hA trivial) rfl rfl
        rfl rfl rfl rfl
    unfold Fits; rw [mc_eq']
    exact fitX (pair_le (hF trivial) rfl) hFN hN jt1 hfit
  · unfold ProdB.prodBudget
    exact le_of_step (nextX (pair_le (hF trivial) rfl) hFN hN (mcPostB_next hret1_16))
      (Nat.le_trans (Nat.add_le_add_left jts2 _) hfit)
  have hb := nextX (pair_le (hF trivial) rfl) hFN hN (mcPostB_next hret1_16)
  obtain ⟨hv1, hP1, hg1⟩ := mcPostB_elim hret1_16
  have hv1' : FlushesIn env m1 (top + 18446744073709551448#64) (mc1V fl) := hv1
  obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP1 hg1
  obtain ⟨M2, F2, D2⟩ := prod48 hW h16 hlim M1 F1 hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_20
  have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
  have hv2 := fl_keepP (d := top + 18446744073709551568#64) hlim hret2_14 rfl (by rw [t48]; omega) F1.1 hv1'
  have hA2 : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551568#64) addrD := formIn_lo hret2_16 (by simp)
  exact h317 _ _ _ ⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M2, F2, D2⟩ hv2 hA2
    (le_s5 hb hret2_19)

set_option rv_sym.heap true in
/-- **From label 104** (pc 209): `FlushesJumpTailT.p104`'s run, `self` holding `fl` as of `NEXT = N` and the five
    operands their values (`SetVals`), then `p144B`. -/
theorem p104B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {j1 : Nat}
    {need needB needP : Nat} (hnB : 176 + needB ≤ need) (hnP : 176 + needP ≤ need) {fl : Flushes}
    (hbc : HoldsT env p L.bytecode.idx needB (BCPreB env fl ops) (BCPostB env fl ops) PairT.OutT)
    (hprod : ProdAB env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + JT j1 ≤ env.heapEnd.toNat)
    (h289 : ∀ R M N, At env top ret regs m R M N → FlushesIn env M (top + 18446744073709551448#64) (bcV fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrC →
      (env.next M).toNat ≤ (env.next m).toNat + step j1 bcJ →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 289, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N lo, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      FlIn env N M (top + 18446744073709551448#64) fl → (R .x9).toNat + 120 ≤ lo.toNat → SetVals env M (R .x9) top lo →
      (env.next M).toNat ≤ (env.next m).toNat + j1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 209, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N lo r2 r8 hH hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4 hfl hlo hV hN
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hn : env.next (cpb M (R .x9) top) = env.next M :=
    cpb_next (by have := hM.1.2.1; omega) hlim htl
  rw [← hn] at hN
  obtain ⟨M1, F1, BC⟩ := cpb_ok hW h16 hlim hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  have BCF := cpb_vals hW hlim hM hF b1 b3 hlo hfl hV BC
  clear BC hfl hV f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  replace M1 : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m (cpb M (R .x9) top) := fun _ => M1
  replace F1 : True → FInv env m (top + 18446744073709551448#64) N (cpb M (R .x9) top) := fun _ => F1
  replace BCF : True → ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 →
      R' .x10 = top + 18446744073709551448#64 → R' .x13 = top + 18446744073709551544#64 →
      FlushesBuildF.BCPreF env fl ops R' (cpb M (R .x9) top) := fun _ => BCF
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hN : True → (env.next (cpb M (R .x9) top)).toNat ≤ (env.next m).toNat + j1 := fun _ => hN
  have hx9 : 0x10000000 ≤ (R .x9).toNat ∧ (R .x9).toNat + 120 ≤ 0x78000000 := by
    have := hWM.next_ge; have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1
    have := hW.next_ge; omega
  obtain ⟨hx9a, hx9b⟩ := hx9
  clear hn
  rv_introT r2
  rv_symT hp stop [289] with [hL, hnB, hnP] using [hbc, hprod]
  all_goals try exact (M1 trivial).2.2.1
  all_goals try exact (hM trivial).1.2.1
  · refine bcPreB_of' ?_ ?_
    · exact BCF trivial _ rfl rfl rfl
    unfold Fits; rw [bc_eq']
    exact fitX (pair_le (F1 trivial) rfl) (F1 trivial).2.2.2 (hN trivial) jt0 hfit
  · unfold ProdB.prodBudget
    exact le_of_step (nextX (pair_le (F1 trivial) rfl) (F1 trivial).2.2.2 (hN trivial) (bcPostB_next hret1_16))
      (Nat.le_trans (Nat.add_le_add_left jts1 _) hfit)
  · have hb := nextX (pair_le (F1 trivial) rfl) (F1 trivial).2.2.2 (hN trivial) (bcPostB_next hret1_16)
    unfold BCPostB BytecodeF.PostF at hret1_16
    obtain ⟨⟨hPT, hv1⟩, -⟩ := hret1_16
    have hv1' : FlushesIn env m1 (top + 18446744073709551448#64) (bcV fl) := hv1
    obtain ⟨M2, F2⟩ := fstep hW hlim (M1 trivial) (F1 trivial) hret1_14 rfl hret1_17 hret1_15 hPT.1.1 hPT.2
    have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
    obtain ⟨M3, F3, D3, -, -⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M2 F2
      (.inl ⟨by rw [t48]; omega, by rw [t48]; omega⟩) (by rw [t48]; omega) hret2_14 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ hret2_15 hret2_20
    have hv2 := fl_keepP (d := top + 18446744073709551568#64) hlim hret2_14 rfl (by rw [t48]; omega) F2.1 hv1'
    have hA : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551568#64) addrC := formIn_lo hret2_16 (by simp)
    obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
    exact h289 _ _ _ ⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M3, F3, D3⟩ hv2 hA
      (le_s5 hb hret2_19)

set_option rv_sym.heap true in
/-- **From label 79** (pc 159): `FlushesJumpTailT.p79`'s run, `self` holding `fl` as of `NEXT = N` (`fl_call`),
    each operand's value from its builder's post kept across the later ones (`fv_call`), then `p104B`. -/
theorem p79B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {j1 : Nat}
    {need needC : Nat} (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need) {fl : Flushes}
    (hconst : ConstBF env p L.constant.idx) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + JT j1 ≤ env.heapEnd.toNat)
    (h209 : ∀ R M N lo, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      FlIn env N M (top + 18446744073709551448#64) fl → (R .x9).toNat + 120 ≤ lo.toNat → SetVals env M (R .x9) top lo →
      (env.next M).toNat ≤ (env.next m).toNat + j1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 209, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlIn env N M (top + 18446744073709551448#64) fl → (env.next M).toNat + 280 ≤ (env.next m).toNat + j1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 159, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF b1 b2 b3 hfl hN
  have hE : (env.next m).toNat + j1 ≤ env.heapEnd.toNat := Nat.le_trans (Nat.add_le_add_left jtj _) hfit
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hFN := hF.2.2.2
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hfl : True → FlIn env N M (top + 18446744073709551448#64) fl := fun _ => hfl
  have hx10 : 0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat + 120 ≤ 0x78000000 := by
    have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1; have := hW.next_ge; omega
  obtain ⟨hx10a, hx10b⟩ := hx10
  have hx10c : (R .x10).toNat + 120 ≤ env.heapEnd.toNat := by have := (hM trivial).1.2.1; omega
  replace b3 : True → (R .x10).toNat + 120 = (env.next M).toNat := fun _ => b3
  rv_introT r2
  rv_symT hp stop [209] with [hL, hnK, hnC] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol]
  · exact (hM trivial).2.2.1
  · have := b3 trivial; simp only [Layouts.Form.byteSize]; omega
  iterate 5
    · simp only [ColB.colBudget, TermB.termBudget]
      omega
  obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
  have b3 := b3 trivial
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have n3 := hret3_14.1
  have n4 := hret4_14.1
  have n5 := hret5_14.1
  obtain ⟨M1, F1, G0, A0, -⟩ := pstep (d := R .x10) hW h16 hlim (hM trivial) (hF trivial) (.inr ⟨b1, by omega⟩) b2
    hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20
  obtain ⟨M2, F2, G1, A1, K2⟩ := pstep (d := top + 18446744073709551496#64) hW h16 hlim M1 F1
    (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_20
  obtain ⟨G0, A0⟩ := K2 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨M3, F3, G2, A2, K3⟩ := pstep (d := top + 18446744073709551520#64) hW h16 hlim M2 F2
    (.inl ⟨by omega, by omega⟩) (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩ hret3_15 hret3_20
  obtain ⟨G0, A0⟩ := K3 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K3 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨M4, F4, G3, A3, K4⟩ := pstep (d := top + 18446744073709551544#64) hW h16 hlim M3 F3
    (.inl ⟨by omega, by omega⟩) (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_20
  obtain ⟨G0, A0⟩ := K4 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K4 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K4 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨M5, F5, G4, A4, K5⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M4 F4
    (.inl ⟨by omega, by omega⟩) (by omega) hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩ hret5_15 hret5_20
  obtain ⟨G0, A0⟩ := K5 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K5 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K5 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨G3, A3⟩ := K5 _ _ (by omega) G3 A3 (by omega) (.inl (by omega))
  have fl1' := fl_call (d := R .x10) hlim hret1_14 rfl (.inr ⟨b1, by omega⟩) hFN (hfl trivial)
  have fl2' := fl_call (d := top + 18446744073709551496#64) hlim hret2_14 rfl (.inl (by omega)) (by omega) fl1'
  have fl3' := fl_call (d := top + 18446744073709551520#64) hlim hret3_14 rfl (.inl (by omega)) (by omega) fl2'
  have fl4' := fl_call (d := top + 18446744073709551544#64) hlim hret4_14 rfl (.inl (by omega)) (by omega) fl3'
  have fl5' := fl_call (d := top + 18446744073709551568#64) hlim hret5_14 rfl (.inl (by omega)) (by omega) fl4'
  have V0 : FormIn (env.next M) (env.next m1) m1 (R .x10) (Model.colRust 2 0) := hret1_16
  have V1 : FormIn (env.next M) (env.next m2) m2 (top + 18446744073709551496#64) (Model.colRust 3 0) :=
    formIn_lo hret2_16 n1
  have V2 : FormIn (env.next M) (env.next m3) m3 (top + 18446744073709551520#64) (Model.colRust 4 0) :=
    formIn_lo hret3_16 (by omega)
  have V3 : FormIn (env.next M) (env.next m4) m4 (top + 18446744073709551544#64) (Model.constantRust z) :=
    formIn_lo hret4_16 (by omega)
  have V4 : FormIn (env.next M) (env.next m5) m5 (top + 18446744073709551568#64) (Model.constantRust z) :=
    formIn_lo hret5_16 (by omega)
  have V0 := fv_call (d := top + 18446744073709551496#64) hlim htl hret2_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551520#64) hlim htl hret3_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega) (.inr (by omega)) V0
  have V1 := fv_call (d := top + 18446744073709551520#64) hlim htl hret3_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V2 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V2 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V3 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V3
  refine h209 _ _ _ (env.next M) rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M5 F5 ?_ ?_ ?_ G0 G1 G2 G3
    G4 ?_ ?_ ?_ ?_ ?_ fl5' ?_ ?_ ?_
  all_goals try rw [Tactic.rf_get_x9]
  exacts [b1, b2, by omega, A0.mono (by omega), A1.mono (by omega), A2.mono (by omega), A3.mono (by omega),
    A4.mono (by omega), by omega, ⟨V0, V1, V2, V3, V4⟩, by omega]

end Rv64mc.Proof.Layout.FlushesJumpTailB

/-- info: 'Rv64mc.Proof.Layout.FlushesJumpTailB.p79B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesJumpTailB.p79B
