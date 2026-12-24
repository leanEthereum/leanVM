module

public import ProverX64V3Clmul.Mle.FillTab.Tail
public meta import ProverX64V3Clmul.Mle.FillTab.Exec

/-!
# `fill_eq_table`'s `IN_TASK` (x86-64)

From `AtTask` (directive 145): `IN_TASK` tested (clear), set, and the split (`task_spec`): fewer
than two tasks or threads to the inline path (271), else to `POOL` (159), `AtDisp`.

`AtDisp` keeps the memory `dz` from before the set: the machine's agrees with it but at `IN_TASK`,
which holds `1`; the run's state (`Mid`), the tables and the layout's words are `dz`'s.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- **At the dispatch** (directive `i`, 271 or 159): RSP `F`, RBX `IN_TASK`, R15 the task count; the
machine's memory is `dz` but at `IN_TASK`, which holds `1`; `dz` holds the run's state, both tables
and the layout's words. -/
structure AtDisp [Host] (i k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (r : List E) (m0 : MachineData) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (lo hi : BitVec 64) (R : Nat) (dz : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  rbx : reg st.data .rbx = X.it
  r15 : reg st.data .r15 = BitVec.ofNat 64 (layout m0 lo hi R r).tasks
  agree : ∀ q, q ≠ X.it → st.data.dmem.get? q = dz.get? q
  itSet : st.data.dmem.get? X.it = some 1
  n16 : 16 ≤ r.length
  rows : 0 < R ∧ R ≤ 2 ^ (r.length - 10)
  mid : Mid rt S σ X lines r m0 σc linesc { st.data with dmem := dz }
  low : Table σ m0 X σc linesc dz lo (r.take 10)
  high : Table σ m0 X σc linesc dz hi (r.drop 10)
  words : ∀ w ∈ (layout m0 lo hi R r).words, WordAt dz w.1 8 w.2
  lowCap : WordAt dz (fb m0 + BitVec.ofNat 64 48) 8 1024
  highCap : WordAt dz (fb m0 + BitVec.ofNat 64 80) 8 (2 ^ (r.length - 10))
  distinct : lo ≠ hi
  /-- No block newly live but the tables' and the scratches' lines. -/
  fresh : NewLiveIn σ σc X.T lines linesc (tableBlocks r lo hi)

end

/-! ## The test and the set -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- **`IN_TASK` tested and set, and the split.** -/
theorem task_spec (hp : Placed code k) (hpre : FillTabPre rt S Sc σ X lines r m0) {σc : RtState}
    {linesc : Nat → BitVec 64 × Nat} {lo hi : BitVec 64} {R : Nat} {st : MachineState}
    (h : AtTask k rt S σ X lines r m0 σc linesc lo hi R st)
    (inline : ∀ st',
      AtDisp 271 k rt S σ X lines r m0 σc linesc lo hi R st.data.dmem st' →
      Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st')
    (pool : ∀ st', 2 ≤ (layout m0 lo hi R r).tasks → 2 ≤ X.T →
      AtDisp 159 k rt S σ X lines r m0 σc linesc lo hi R st.data.dmem st' →
      Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFnw : NoWrap (fb m0) 248 := by unfold NoWrap; rw [hfb]; omega
  have hmid := h.mid
  set d := st.data.dmem with hd
  have hdisp := hmid.disp
  have hpub := hdisp.pub
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := TopologyAt.counts hpub.topo
  have hperf64 := Trace.lt_of_wordAt hperf
  have heff64 := Trace.lt_of_wordAt heff
  have hitS : X.Shared linesc d X.it := .inr (.inl (.inr (.inl (inRange_self _))))
  have hfr_it : ∀ q, InRange (fb m0) 248 q → q ≠ X.it := fun q hq he ↦
    (hmid.stack hpre (hpre.fb_scratch hq)).2.2.1 (he ▸ hitS)
  have htopoS : ∀ i < 20, X.Shared linesc d (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (.inl (.inl (Runtime.inRange_add (by decide) hi))))
  have A01 : Apart (fb m0) 248 (addrOf topologyLabel) 20 :=
    EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
      (hmid.stack hpre (hpre.fb_scratch hin)).2.2.1 (htopoS j hj)
  have A02 : Apart (fb m0) 248 X.it 1 := EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ hfr_it _ hin (by
      obtain rfl : j = 0 := (by omega)
      exact BitVec.add_zero _)
  have A12 : Apart (addrOf topologyLabel) 20 X.it 1 :=
    EqTabSer.apart_of_out (by decide) (by decide) hpub.topoNw fun j hj hin ↦ hpub.itStatics (by
      obtain rfl : j = 0 := (by omega)
      rw [BitVec.add_zero] at hin
      exact .inl hin)
  set env : Env := { Env.ofMachine st.data [(fb m0, 248), (addrOf topologyLabel, 20), (X.it, 1)]
    (fun _ ↦ 0) 0 with roRegions := [1] } with henv
  have hitM : (d.get? X.it).isSome := by
    have := hpub.inTask.1 0 (by decide); rwa [BitVec.add_zero] at this
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmid.fb_mapped hpre, hFnw⟩, ⟨TopologyAt.mapped hpub.topo, hpub.topoNw⟩,
      ⟨fun i hi ↦ by
        obtain rfl : i = 0 := (by omega)
        show (d.get? (X.it + BitVec.ofNat 64 0)).isSome = true
        rw [BitVec.add_zero]; exact hitM, (X.it.isLt : NoWrap X.it 1)⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq3 := (List.getElem?_eq_some_iff.mp h1).1
    have hq3' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq3 hq3'
    simp only [env, List.mem_singleton] at hq
    interval_cases q <;> interval_cases q' <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 hne hq <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
      first | exact (hne rfl).elim | exact (hq trivial).elim | exact A01 | exact A02 |
        exact Trace.apart_symm A02 | exact Trace.apart_symm A12
  have hm0 : Match env taskS st.data :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact h.rsp, trivial⟩
      ⟨rfl, trivial⟩ trivial
      ⟨by
        show BinOp.apply .add .W64 (reg st.data .rax) (addrOf inTaskDtpoffLabel) = X.it + BitVec.ofInt 64 0
        rw [Trace.add_apply, h.rax, Trace.add_ofInt_zero]
        rfl, trivial⟩
  have hL16 : env.load 1 16 4 = BitVec.ofNat 64 0 := Trace.eval_load (TopologyAt.once hpub.topo)
  have hL0 : env.load 1 0 8 = BitVec.ofNat 64 perf :=
    Trace.eval_load (by show WordAt d (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                        rw [BitVec.add_zero]; exact hperf)
  have hL8 : env.load 1 8 8 = BitVec.ofNat 64 eff := Trace.eval_load heff
  have hLit : env.load 2 0 1 = BitVec.ofNat 64 0 :=
    Trace.eval_load (by show WordAt d (X.it + BitVec.ofNat 64 0) 1 0; rw [BitVec.add_zero]; exact hpub.inTask)
  have hn : (layout m0 lo hi R r).tasks < 2 ^ 64 := by
    have hN := Nat.two_pow_pos r.length
    have hW : 1 ≤ R * 1024 := by have := h.rows.1; omega
    have : (layout m0 lo hi R r).tasks ≤ 2 ^ r.length := by
      unfold FillLayout.tasks
      simp only [layout, FillLayout.width]
      refine Nat.div_le_of_le_mul ?_
      generalize 2 ^ r.length = N at hN ⊢
      generalize R * 1024 = W at hW ⊢
      have h1 : W * (N - 1) ≥ 1 * (N - 1) := Nat.mul_le_mul_right _ hW
      have e : W * N = W * (N - 1) + W := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    have : 2 ^ r.length < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hpre.len_lt; omega)
    omega
  -- What each path out leaves.
  have out : ∀ (S' : SState), S' ∈ [wTask.S1, wTask.S2, wTask.S3] → ∀ st' : MachineState,
      Match env S' st'.data → ∀ i, st'.pc = Host.addrOf (k + i) →
      AtDisp i k rt S σ X lines r m0 σc linesc lo hi R d st' := by
    intro S' hS' st' hm i hpc
    obtain ⟨hbx, hsp, hmem, hkeep⟩ := taskFacts S' hS'
    have hreg : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st'.data q = reg st.data q :=
      fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hq
    have hagree : ∀ q, q ≠ X.it → st'.data.dmem.get? q = d.get? q := fun q hq ↦
      hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ by
        rw [hmem] at hw
        simp only [List.mem_singleton] at hw
        subst hw
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have := X.it.isLt
        simp at h1 h2
        exact hq (BitVec.eq_of_toNat_eq (by omega))
    have hset : st'.data.dmem.get? X.it = some 1 := by
      have := hm.mem 2 X.it 1 rfl 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this, memByte, hmem]
      simp [findWrite, Sym.byteOf, Sym.eval]
    exact {
      pc := hpc
      rsp := by
        show st'.data.regs.get64 .rsp = _
        rw [hm.regs _ _ hsp]
        rfl
      df := hm.df.trans h.df
      rbx := by
        show st'.data.regs.get64 .rbx = _
        rw [hm.regs _ _ hbx]
        show BinOp.apply .add .W64 (reg st.data .rax) (addrOf inTaskDtpoffLabel) = X.it
        rw [Trace.add_apply, h.rax]
        rfl
      r15 := (hreg .r15 (by simp)).trans h.r15
      agree := hagree
      itSet := hset
      n16 := h.n16
      rows := h.rows
      mid := hmid.congr rfl
      low := h.low
      high := h.high
      words := h.words
      lowCap := h.lowCap
      highCap := h.highCap
      distinct := h.distinct
      fresh := h.fresh }
  refine walk_then hp wTask hwf (by simp [AllOf, Stop.RetOk]) h.pc hm0
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · -- `IN_TASK` set: it is clear.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h1
    change (!CmpOp.apply .eq .W8 (env.load 2 0 1) (BitVec.ofNat 64 0)) = true at hc
    rw [hLit] at hc
    exact absurd hc (by decide)
  · -- `TOPOLOGY` uninitialized: it is.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h1
    change (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 16 4) (env.load 1 16 4))
      (BitVec.ofNat 64 0)) = true at hc
    rw [hL16] at hc
    exact absurd hc (by decide)
  · -- One task or none: inline.
    obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := h1
    change CmpOp.apply .ult .W64 (reg st.data .r15) (BitVec.ofNat 64 2) = true at hc
    rw [h.r15, Trace.ult_apply hn (by decide)] at hc
    exact inline st1 (out _ (by simp) st1 hm 271 hpc)
  · -- One thread: inline.
    obtain ⟨hm, -, hpc⟩ := h1
    exact inline st1 (out _ (by simp) st1 hm 271 hpc)
  · -- The pool.
    obtain ⟨hm, ⟨hc1, hc2, -⟩, hpc⟩ := h1
    change (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8))
      (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 1 8 8)
        (env.load 1 0 8)) (BitVec.ofNat 64 1)) = false at hc1
    change CmpOp.apply .ult .W64 (reg st.data .r15) (BitVec.ofNat 64 2) = false at hc2
    rw [hL8, hL0, Trace.add_ofNat_apply, show BitVec.ofNat 64 (eff + perf) =
      BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) from BitVec.eq_of_toNat_eq (by simp), Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide),
      Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)] at hc1
    rw [h.r15, Trace.ult_apply hn (by decide)] at hc2
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc1 hc2
    have : 2 ≤ (eff + perf) % 2 ^ 64 := by omega
    have : (eff + perf) % 2 ^ 64 ≤ eff + perf := Nat.mod_le _ _
    exact pool st1 (by omega) (by omega) (out _ (by simp) st1 hm 159 hpc)

end

end ProverX64V3Clmul.Mle.FillTab
