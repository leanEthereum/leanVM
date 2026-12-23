module

public import ProverAsm.Bus.X64.Rms.BlockEnd
public import ProverAsm.Bus.X64.Rms.End.W3

/-!
# `round_message_scalar`'s window: past a block's end

At `c875` the block's products are in the run's sums (`Fk142e`: `Sr + hi[block] · blockSum`,
`runNext`). The block ended before the run's end: the next block (`k142`). Else the run's sums are
added to the totals (`Ftot`): the next run (`r103`), or, at the window's end, the final store
(`f923`). `msg_block` moves the window's message across the block (`SplitEq.sumFrom_step`).
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Coarsen (ult64)
open ProverAsm.Bus.X64.FoldWindow (flag)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

@[expose] public section

/-- The run's sums after the block from `p0` to `e`: `Sr` plus `hi[block]` times the block's sums. -/
def runNext (eq : SplitEq) (values : Array E) (p0 e : Nat) (Sr : Msg) : Msg :=
  add4 Sr fun i ↦ eq.hi.getD (p0 / 2 ^ eq.loBits) 0 * eq.blockSum (termR values) p0 e i

end

public section

/-- A `lim` fact's ghost: the atoms' limb. -/
theorem factsHold_lim {A : Type} {R : Arith A} {F : List (Nat × Fact A)} {g : Nat → BitVec 64}
    (h : FactsHold R F g) {j m : Nat} {as : List A} (hm : (j, Fact.lim as m 0) ∈ F) :
    g j = lwk m (R.sum as 0) := by
  have := h _ hm
  simp only at this
  rw [this, xsD_lims]

theorem fk142e_run : ∀ q ∈ runSumAt, (q.1, Fact.lim [RB.p q.2.1, RB.t q.2.1] q.2.2 0) ∈ Fk142e := by decide
theorem fk142e_tot : ∀ q ∈ totAt, (q.1, Fact.lim [RB.u q.2.1] q.2.2 0) ∈ Fk142e := by decide
theorem ftot_tot : ∀ q ∈ totAt, (q.1, Fact.lim [RB.p q.2.1, RB.t q.2.1, RB.u q.2.1] q.2.2 0) ∈ Ftot := by
  decide

variable {eq : SplitEq} {values : Array E} {p0 e : Nat} {T Sr : Msg} {g : Nat → BitVec 64} {d : MachineData}

/-- At the next block: the run's sums `runNext`. -/
theorem rs_next (hF : FactsHold (endAN eq values p0 e T Sr) Fk142e g) : RS (runNext eq values p0 e Sr) g := by
  intro q hq
  rw [factsHold_lim hF (fk142e_run q hq)]
  congr 1
  simp only [Arith.sum, endAN, endArithN, endArith, endVal, sumAt, runNext, add4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  exact add_comm _ _

/-- At the next block: the totals kept. -/
theorem qf_next (hF : FactsHold (endAN eq values p0 e T Sr) Fk142e g) : QF T g d := by
  intro q hq
  rw [factsHold_lim hF (fk142e_tot q hq)]
  simp only [Arith.sum, endAN, endArithN, endArith, endVal, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]

/-- Past the run: the totals plus the run's sums. -/
theorem qf_tot (hF : FactsHold (endAN eq values p0 e T Sr) Ftot g) : QF (add4 T (runNext eq values p0 e Sr)) g d := by
  intro q hq
  rw [factsHold_lim hF (ftot_tot q hq)]
  congr 1
  simp only [Arith.sum, endAN, endArithN, endArith, endVal, sumAt, runNext, add4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [add_comm, add_comm (Sr _), add_assoc]

/-- **The window's message across a block**: its high factor times its sum moves into the run's sums. -/
theorem msg_block {M O : Msg} {stop : Nat} (hp : p0 < stop)
    (hM : M = add4 (add4 T (add4 Sr (eq.sumFrom stop (termR values) (stop - p0) p0))) O) :
    M = add4 (add4 T (add4 (runNext eq values p0 (eq.blockEnd stop p0) Sr)
      (eq.sumFrom stop (termR values) (stop - eq.blockEnd stop p0) (eq.blockEnd stop p0)))) O := by
  rw [hM, eq.sumFrom_step (termR values) hp]
  simp only [runNext, add4_eq, add_assoc]

end

public section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

/-- Where a block's end goes: the next block, past the block's start; the next run, past it; the
final store. -/
@[expose] def BNext (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p0 : Nat) (g0 : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∃ g, (AtR k S m0 k142 (QK R fullPairs index identity eq values m0) g st ∧ p0 < (g 60).toNat ∧ g 42 = g0 42) ∨
    (∃ j, AtR k S m0 r103 (QR R fullPairs index identity eq values m0 j) g st ∧ p0 < (g 102).toNat) ∨
    AtR k S m0 f923 (QF (rmsWindow R fullPairs identity eq values index)) g st

/-- **Past a block's end**: the next block, the next run, or the final store. -/
theorem c875_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {p0 e j' : Nat} {T Sr : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 c875 (QX R fullPairs index identity eq values m0 p0 e j' T Sr Fc875) g st) :
    Eventually (step1 Host.exe) (BNext (k := k) (S := S) R fullPairs index identity eq values m0 p0 g) st := by
  obtain ⟨hC, hW, h33, -, -, hF⟩ := id hA.p.2
  have hB := hC.lb
  have hAd : ∀ q ∈ c875.dirty, q = (0, 0, 728) := fun q hq => by simpa [c875, mkL, dirtyB] using hq
  have he : e = eq.blockEnd (g 42).toNat p0 := h33 ▸ hW.bend
  have hmsg := msg_block (values := values) hC.pe hC.msg
  rw [← he] at hmsg
  have hnx := hW.nxt
  have hpe := hC.pe
  refine At2.walk hp hA (cuts := [k142.i, r103.i, f923.i]) (jt := jt) we3 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the block ended before the run's end: the next block
    have c := hc.1
    beta_reduce at c
    change CmpOp.apply .ult .W64 (g 44) (g 42) = true at c
    rw [ult64] at c
    have c' : (g 44).toNat < (g 42).toNat := of_decide_eq_true c
    have he44 : e = (g 44).toNat := by rw [he, SplitEq.blockEnd, hnx]; rw [hnx] at c'; omega
    have ht := t875_142
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hkp⟩ := ht
    set σ := σE we3.S0 k142 5 37
    set env := c875.envAt k g st.data
    have kv : ∀ j ∈ lbG ++ totG ++ itG ++ [39], gOf σ env j = g j := fun j hj => by rw [keeps_eval hkp hj]; rfl
    have g60 : gOf σ env 60 = g 33 := by rw [lkAll_eval hl (j := 60) (T := .var 33) (by simp)]; rfl
    have g42 : gOf σ env 42 = g 42 := by rw [lkAll_eval hl (j := 42) (T := .var 42) (by simp)]; rfl
    have g62 : gOf σ env 62 = g 62 := by rw [lkAll_eval hl (j := 62) (T := .var 62) (by simp)]; rfl
    have hF' : FactsHold (endAN eq values p0 e T Sr) Fk142e (gOf σ env) :=
      factsOk_inv (endArithN_ok _ _ _ _) (R := endAN eq values p0 e T Sr) factsE3k hF (fun _ _ _ h => by cases h)
    refine .done _ ⟨_, .inl ⟨rstep (B := k142) hI hS hA rfl rfl hAd (List.mem_singleton_self _) rfl rfl rfl hm hpc
      edgeE3k (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨lb_keep hB rfl (keeps_sub hkp (by decide)), by rw [kv 39 (by decide)]; exact hC.rows,
        by rw [g62]; exact hC.cnt, by rw [g60, g42, h33]; omega, by rw [g42]; exact hC.eW,
        j', T, runNext eq values p0 e Sr, ?_, by rw [g42, g60, h33]; exact hmsg, qf_next hF', rs_next hF'⟩,
      by rw [g60, h33, he]; exact eq.lt_blockEnd hpe, g42⟩⟩
    rw [g42, kv 43 (by decide), kv 48 (by decide), kv 37 (by decide), kv 49 (by decide), kv 38 (by decide)]
    exact hC.it
  · -- the run ended at the window's end: the final store
    have c1 := hc.1
    beta_reduce at c1
    change (!CmpOp.apply .ult .W64 (g 42) (g 35)) = true at c1
    rw [ult64, hB.hi] at c1
    have c1' : hi R fullPairs index ≤ (g 42).toNat := by simpa using c1
    have c2 := hc.2.1
    beta_reduce at c2
    change CmpOp.apply .ult .W64 (g 44) (g 42) = false at c2
    rw [ult64, hnx] at c2
    have c2' := of_decide_eq_false c2
    have hee : e = (g 42).toNat := by rw [he, SplitEq.blockEnd]; omega
    have h0 : eq.sumFrom (g 42).toNat (termR values) ((g 42).toNat - e) e = 0 := by
      rw [hee]; exact eq.sumFrom_self _ _
    rw [h0, openSum_stop c1'] at hmsg
    have hF' : FactsHold (endAN eq values p0 e T Sr) Ftot (gOf (σE we3.S1 f923 4 37) (c875.envAt k g st.data)) :=
      factsOk_inv (endArithN_ok _ _ _ _) (R := endAN eq values p0 e T Sr) factsE3f hF (fun _ _ _ h => by cases h)
    refine .done _ ⟨_, .inr (.inr (rstep (B := f923) hI hS hA rfl rfl hAd (List.mem_singleton_self _) rfl rfl rfl hm hpc
      edgeE3f (fresh2_none (by decide)) (fun q hq => by cases hq) ?_))⟩
    rw [hmsg]
    simpa only [add4_eq, add_zero] using qf_tot hF'
  · -- the next run
    have c1 := hc.1
    beta_reduce at c1
    change (!CmpOp.apply .ult .W64 (g 42) (g 35)) = false at c1
    rw [ult64, hB.hi] at c1
    have c1' : (g 42).toNat < hi R fullPairs index := by simpa using c1
    have c2 := hc.2.1
    beta_reduce at c2
    change CmpOp.apply .ult .W64 (g 44) (g 42) = false at c2
    rw [ult64, hnx] at c2
    have c2' := of_decide_eq_false c2
    have hee : e = (g 42).toNat := by rw [he, SplitEq.blockEnd]; omega
    have h0 : eq.sumFrom (g 42).toNat (termR values) ((g 42).toNat - e) e = 0 := by
      rw [hee]; exact eq.sumFrom_self _ _
    rw [h0] at hmsg
    have ht := t875_103
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hkp⟩ := ht
    set σ := σE we3.S1 r103 5 37
    set env := c875.envAt k g st.data
    have g102 : gOf σ env 102 = g 42 := by rw [lkAll_eval hl (j := 102) (T := .var 42) (by simp)]; rfl
    have g103 : gOf σ env 103 = g 38 := by rw [lkAll_eval hl (j := 103) (T := .var 38) (by simp)]; rfl
    have g100 : gOf σ env 100 = advN (g 43) (g 48) (g 37) := by
      rw [lkAll_eval hl (j := 100) (T := advS (.var 43) (.var 48) (.var 37)) (by simp), advS_eval]; rfl
    have g101 : flag (gOf σ env 101) = flag (g 49) := by
      rw [lkAll_eval hl (j := 101) (T := .un (.bytes 0 4) .W64 (.var 49)) (by simp)]; exact flag_bytes4 _
    have hF' : FactsHold (endAN eq values p0 e T Sr) Ftot (gOf σ env) :=
      factsOk_inv (endArithN_ok _ _ _ _) (R := endAN eq values p0 e T Sr) factsE3r hF (fun _ _ _ h => by cases h)
    obtain ⟨hit, hpast⟩ := hC.it c1'
    refine .done _ ⟨_, .inr (.inl ⟨j', rstep (B := r103) hI hS hA rfl rfl hAd (List.mem_singleton_self _) rfl rfl rfl
      hm hpc edgeE3r (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨lb_keep hB rfl hkp, by rw [g102]; exact c1', add4 T (runNext eq values p0 e Sr),
        by rw [g100, g101, g103]; exact hit, by rw [g102]; exact hpast, ?_, qf_tot hF'⟩, by rw [g102]; exact hpe⟩)⟩
    rw [g102, hmsg]
    simp only [add4_eq, add_zero]

end

end ProverAsm.Bus.X64.Rms
