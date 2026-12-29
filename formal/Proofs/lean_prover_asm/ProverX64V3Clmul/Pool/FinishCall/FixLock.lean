module

public import ProverX64V3Clmul.Pool.FinishCall.FixHead
public import ProverX64V3Clmul.Pool.FinishCall.PassLock

/-!
# The first pass of `finish`: the job's head, the inline call (x86-64)

From the publication (`L583`, directive `3728`), `run`'s frame at `R` (RSP), the task count `n` in RBX:

- `pub_head`: fewer than two tasks or threads, the inline path (`L606`, `3839`); else `POOL`'s test (`3735`);
- `inline_call`: from `3839`, the trampoline's entry with all the tasks, or `L608` (`3847`) with none.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Fix

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.Fixups (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (eval_load ult_apply eq_apply add_ofNat_apply add_ofNat_zero add_ofInt_zero ofNat_toNat' writesIn
  get?_of_unwritten apart_of_not_inRange apart_symm)

public section

variable [Host] {k : Nat}

/-- **The job's head** (`L583`): fewer than two tasks or threads, to the inline path (`L606`);
else to `POOL`'s test (`3735`). Memory, RSP, the direction flag and `pubKeep` as before. -/
theorem pub_head {k : Nat} (hp : Placed code k) {S : Nat} {R : BitVec 64} {n T : Nat}
    (hF : FrameFit S R) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3728))
    (hrsp : reg st.data .rsp = R) (hrbx : reg st.data .rbx = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hfm : Mapped st.data.dmem (R - 8#64) 2456) (htopo : TopologyAt T st.data.dmem)
    (hTnw : NoWrap (addrOf topologyLabel) topoBytes)
    (hTap : Apart (R - 8#64) 2456 (addrOf topologyLabel) topoBytes) (hT64 : T < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun st' ↦ ((st'.pc = Host.addrOf (k + 3735) ∧ 2 ≤ n ∧ 2 ≤ T) ∨
      (st'.pc = Host.addrOf (k + 3839) ∧ (n < 2 ∨ T < 2))) ∧ st'.data.dmem = st.data.dmem ∧
      reg st'.data .rsp = R ∧ st'.data.df = st.data.df ∧
      ∀ r ∈ pubKeep, reg st'.data r = reg st.data r) st := by
  obtain ⟨perf, eff, hperf, heff, hT, hT1⟩ := TopologyAt.counts htopo
  let env : Env := { Env.ofMachine st.data [(R - 8#64, 2456), (addrOf topologyLabel, topoBytes)]
    with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, ⟨TopologyAt.mapped htopo, hTnw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    obtain rfl : r' = 1 := by omega
    cases h1; cases h2
    exact hTap
  have hm0 : Match env pubS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  have hLp : env.load 1 0 8 = BitVec.ofNat 64 perf :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                  rw [add_ofNat_zero]; exact hperf)
  have hLe : env.load 1 8 8 = BitVec.ofNat 64 eff := eval_load heff
  have c_n : cN2.eval env = decide (n < 2) := by
    show CmpOp.apply .ult .W64 (reg st.data .rbx) (BitVec.ofNat 64 2) = _
    rw [hrbx, ult_apply hn (by decide)]
  have c_T : cT1.eval env = decide (T ≤ 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8)) (BitVec.ofNat 64 1)) = _
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  obtain ⟨hs0, hm0', hk0, hs1, hm1, hk1⟩ := pA_S
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.reg .rsp = some (.ptr 0 8) →
      S'.mem = [] → keepsAll S' pubKeep = true →
      d.dmem = st.data.dmem ∧ reg d .rsp = R ∧ d.df = st.data.df ∧ ∀ r ∈ pubKeep, reg d r = reg st.data r :=
    fun hm hs hmem hk ↦ ⟨hm.dmem_eq_ro hwf hmem, (hm.regs .rsp _ hs).trans (rsp8 R), hm.df,
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr⟩
  refine walk_then hp pA_eq hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    exact .done _ ⟨.inr ⟨hpc', .inl (of_decide_eq_true hc1)⟩, post hm' hs0 hm0' hk0⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_T] at hc1
    exact .done _ ⟨.inr ⟨hpc', .inr (by have := of_decide_eq_true hc1; omega)⟩, post hm' hs1 hm1 hk1⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    exact .done _ ⟨.inl ⟨hpc', by have := of_decide_eq_false hc2; omega,
      by have := of_decide_eq_false hc1; omega⟩, post hm' hs1 hm1 hk1⟩

/-- **The inline path's call** (`L606`): with no output, `L608`; else the trampoline's entry with RDI the job's data (`R + 704`), RSI `0`, RDX the
task count, the return address `L608` in the frame's return slot, and nothing else changed. -/
theorem inline_call (hp : NativeRustcX64.Placed code k) {S : Nat} {R : BitVec 64} (hF : FrameFit S R) {n M w : Nat} (hM : M < 2 ^ 64)
    (hw : w < 2 ^ 64) {st : MachineState} (hfm : Mapped st.data.dmem (R - 8#64) 2456) (hpc : st.pc = Host.addrOf (k + 3839))
    (hrsp : reg st.data .rsp = R) (hrbx : reg st.data .rbx = BitVec.ofNat 64 n) (hr14 : reg st.data .r14 = BitVec.ofNat 64 M)
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 w) :
    Eventually (step1 Host.exe) (fun st' ↦
      (M < w ∧ st'.pc = Host.addrOf (k + 3847) ∧ reg st'.data .rsp = R ∧ st'.data.df = st.data.df ∧ st'.data.dmem = st.data.dmem) ∨
      (w ≤ M ∧ st'.pc = Kraken.label! finishFixupsTrampoline ∧ rspOf st'.data = R - 8#64 ∧ retOf st'.data = Host.addrOf (k + 3847) ∧
        reg st'.data .rdi = R + BitVec.ofNat 64 704 ∧ reg st'.data .rsi = 0#64 ∧ reg st'.data .rdx = BitVec.ofNat 64 n ∧
        st'.data.df = st.data.df ∧ Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange (R - 8#64) 8))) st := by
  let env : Env := renv R st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + 3847)).toBitVec
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hr1' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env frS st.data := match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial trivial
  have cE : cEmpty.eval env = decide (M < w) := by
    simp only [cEmpty, SBool.eval, Sym.eval, show env.regs .r15 = _ from hr15, show env.regs .r14 = _ from hr14, ult_apply hw hM, eq_apply hw hM]
    by_cases h1 : w < M <;> by_cases h2 : w = M <;> simp [h1, h2] <;> omega
  obtain ⟨hs0, hm0', hs1, hdi, hsi, hdx, hm1, hwi⟩ := pI_S
  refine walk_then hp pI_eq hwf ⟨trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d', pc⟩ ⟨hm', ⟨hc, -⟩, hpc'⟩
    rw [cE] at hc
    exact .done _ (.inl ⟨of_decide_eq_true hc, hpc', (hm'.regs .rsp _ hs0).trans (rsp8 R), hm'.df, hm'.dmem_eq_ro hwf hm0'⟩)
  · rintro ⟨d', pc⟩ ⟨hm', ⟨hc, -⟩, hpc'⟩
    rw [cE] at hc
    have hb0 : env.regions[0]? = some (R - 8#64, 2456) := rfl
    have hsp : rspOf d' = R - 8#64 := (hm'.regs .rsp _ hs1).trans (add_ofInt_zero _)
    refine .done _ (.inr ⟨Nat.le_of_not_lt (of_decide_eq_false hc), hpc'.1, hsp, ?_, (hm'.regs .rdi _ hdi).trans ?_, hm'.regs .rsi _ hsi,
      (hm'.regs .rdx _ hdx).trans hrbx, hm'.df, fun q hq ↦ hm'.kept_ro hwf q hq, fun q hq ↦ ?_⟩)
    · exact hpc'.2
    · show R - 8#64 + BitVec.ofInt 64 712 = _
      rw [show BitVec.ofInt 64 712 = BitVec.ofNat 64 (704 + 8) from rfl, fr_add]
    · refine frame_same hm' hwf hb0 (rs := []) hwi (P := fun i ↦ i < 8) (fun i _ hP ↦ findWrite_none ?_) (fun _ hP ↦ hq hP)
        fun r hr ↦ absurd hr List.not_mem_nil
      rw [hm1]
      intro w hw _
      rw [List.mem_singleton] at hw; subst hw
      simp only at hP ⊢
      omega

end

end ProverX64V3Clmul.Pool.FinishCall.Fix
