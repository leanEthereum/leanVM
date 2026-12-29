module

public import ProverAsm.Runtime.Hole
public import ProverX64V3Clmul.Pool.FinishCounts.Ends
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Pool.GPowers.Trampoline

/-!
# `finish`'s count pass's trampoline (x86-64)

`trampoline_run`: the trampoline placed at `k`, run on a claim `[start, stop)` of the count pass's
job from a state with the job's invariant `CountsInv`, `S ≥ 56` bytes of stack below RSP and the
job's bytes `CountsLayout.J` apart from them and from the return address, makes the counts of the
claim's tasks' pcs serial (`regionsEff countsTask`) and returns, with the callee-saved registers
and the direction flag kept, memory the claim's effect but for the scratch stack.

The run: the prologue (`prologue_spec`), then a task (`task_spec`) and the loop's end
(`next_spec`) for each `t` from `start` to `stop` (`loop`), then the epilogue (`epilogue_spec`).
Memory in the loop is the prologue's with the tasks `[start, t)` run (`LoopAt`); the tasks write
only the counts, which lie outside the prologue's frame, so the saved registers, `stop` and the
return address keep their values, and the job's invariant holds before each task.

`finishCountsTrampoline_spec`: the trampoline meets the job's contract `JobSpec`, where the counts
are apart (`CountsApart`) and the words do not wrap around (`CountsNoWrap`).
-/

namespace ProverX64V3Clmul.Pool.FinishCounts

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.FinishClosure2Closure0
open ProverX64V3Clmul.Calib (frame_noWrap stackBelow_toNat)
open ProverAsm.Runtime (WordAt CountsLayout CountsNoWrap CountsInv CountsApart countsTask slotScan
  slotReg slots_taskRegions chunks_disjoint taskAt regionsEff rangeReg regionAt chunkLo chunkHi
  scratch scratchRet finishCountsJob finishCountsTrampoline regionsW)
open ProverAsm.Runtime (EnvIn exec_atIn roIn rwIn bytes_words inRange_add_ofNat)

@[expose] public section

/-- The tasks of the count pass, each below the task count. -/
abbrev tasksOf (C : CountsLayout) : Nat → DataMem → DataMem :=
  fun t ↦ taskAt (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096) t

/-- The task loop's head at task `t` of a claim from `start`, in a run from `m`, with `d1` the
memory after the prologue. -/
def LoopAt (C : CountsLayout) (m : MachineData) (d1 : DataMem) (start t : Nat) (m' : MachineData) :
    Prop :=
  reg m' .rsi = BitVec.ofNat 64 t ∧ reg m' .r8 = C.e ∧ rspOf m' = stackBelow m 56 ∧
    m'.df = m.df ∧ m'.dmem = (List.range' start (t - start)).foldl (fun d t ↦ tasksOf C t d) d1

end

public section

section
variable {C : CountsLayout} {cell : BitVec 64}

theorem inv_foldl {f : Nat → DataMem → DataMem} {N : Nat}
    (hf : ∀ j < N, ∀ d, CountsInv C d → CountsInv C (f j d)) :
    ∀ (l : List Nat) (d : DataMem), CountsInv C d →
      CountsInv C (l.foldl (fun d j ↦ taskAt f N j d) d)
  | [], _, h => h
  | j :: l, d, h => by
    rw [List.foldl_cons]
    refine inv_foldl hf l _ ?_
    unfold taskAt
    split
    · exact hf j (by assumption) d h
    · exact h

theorem kept_foldl {f : Nat → DataMem → DataMem} {N : Nat} (hf : ∀ j < N, ∀ d, Kept d (f j d)) :
    ∀ (l : List Nat) (d : DataMem), Kept d (l.foldl (fun d j ↦ taskAt f N j d) d)
  | [], _ => fun _ h ↦ h
  | j :: l, d => fun p hp ↦ by
    rw [List.foldl_cons]
    refine kept_foldl hf l _ p ?_
    unfold taskAt
    split
    · exact hf j (by assumption) d p hp
    · exact hp

theorem inv_countsTask (hc : CountsApart C.tot C.seg C.K C.P cell) (t : Nat) {d : DataMem}
    (h : CountsInv C d) : CountsInv C (countsTask C.tot C.seg C.K C.P t d) :=
  inv_foldl (fun _ hj _ h ↦ inv_slotScan hc h hj) _ d h

theorem kept_countsTask (hc : CountsApart C.tot C.seg C.K C.P cell) (t : Nat) (d : DataMem) :
    Kept d (countsTask C.tot C.seg C.K C.P t d) :=
  kept_foldl (fun _ hj d ↦ kept_slotScan hc hj d) _ d

/-- The tasks of the count pass write their chunks' pcs' words. -/
theorem tasks_regions (hc : CountsApart C.tot C.seg C.K C.P cell) :
    ProverAsm.Runtime.TaskRegions (countsTask C.tot C.seg C.K C.P)
      (rangeReg (slotReg C.tot C.seg C.K) C.P (chunkLo 4096) (chunkHi 4096 C.P))
      ((C.P + 4096 - 1) / 4096) cell :=
  (slots_taskRegions hc).ranges (chunks_disjoint 4096 C.P) _

/-- A task's region is the job's bytes. -/
theorem J_of_region {t : Nat} {p : BitVec 64}
    (h : regionAt (rangeReg (slotReg C.tot C.seg C.K) C.P (chunkLo 4096) (chunkHi 4096 C.P))
      ((C.P + 4096 - 1) / 4096) t p) : C.J p := by
  obtain ⟨_, e, _, _, he, hr⟩ := h
  exact .inr ⟨e, he, hr⟩

end

/-- The prologue's frame is in the stack. -/
theorem frame_scratchRet {m : MachineData} {S : Nat} (hst : StackOk m S) (hS : 56 ≤ S)
    {p : BitVec 64} (hp : InRange (stackBelow m 56) 64 p) : scratchRet m S p := by
  have := hst.1
  have := hst.2.1
  have h56 := stackBelow_toNat (m0 := m) (F := 56) (by omega)
  have hS' := stackBelow_toNat (m0 := m) (F := S) hst.1
  rw [stackBelow] at hS'
  simp only [scratchRet]
  rw [inRange_iff (by rw [h56]; omega), h56] at hp
  rw [inRange_iff (by rw [hS']; omega), hS']
  omega

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

section
variable {C : CountsLayout} {cell : BitVec 64}

/-- **The task loop**: from task `t`'s head, the epilogue (`L22`) with the tasks to `stop` run. -/
theorem loop (hp : Placed code k) (hc : CountsApart C.tot C.seg C.K C.P cell)
    (hnw : CountsNoWrap C) {m : MachineData} {start stop : Nat} {d1 : DataMem}
    (hst : StackOk m 56) (hrdx : reg m .rdx = BitVec.ofNat 64 stop)
    (hstop : stop ≤ (C.P + 4096 - 1) / 4096) (hinv1 : CountsInv C d1)
    (hsv1 : Saves m d1)
    (hframe : ∀ p, InRange (stackBelow m 56) 64 p → ¬ C.J p)
    (hrd : ∀ p, C.Reads p → Rd p)
    (hwr : ∀ t, start ≤ t → t < stop →
      ∀ p, regionAt (rangeReg (slotReg C.tot C.seg C.K) C.P (chunkLo 4096) (chunkHi 4096 C.P))
        ((C.P + 4096 - 1) / 4096) t p → Rd p ∧ Wr p)
    (hfin : ∀ i < 64, Rd (stackBelow m 56 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m 56 + BitVec.ofNat 64 i)) :
    ∀ j t (st : MachineState), t + j = stop → start ≤ t → 0 < j →
      st.pc = Host.addrOf (k + b4Offset) → LoopAt C m d1 start t st.data →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b27Offset) ∧
        LoopAt C m d1 start stop st'.data) st
  | 0, _, _, _, _, hj, _, _ => absurd hj (Nat.lt_irrefl 0)
  | j + 1, t, st, htj, hst', _, hpc, ⟨hrsi, hr8, hrsp, hdf, hmem⟩ => by
    have ht : t < (C.P + 4096 - 1) / 4096 := by omega
    have hinv : CountsInv C st.data.dmem := by
      rw [hmem]
      exact inv_foldl (fun t _ d h ↦ inv_countsTask hc t h) _ d1 hinv1
    refine Eventually.bindR (task_spec hp hc hnw hpc hinv hr8 hrsi ht hrd
      fun j h1 h2 p h ↦ hwr t (by omega) (by omega) p ⟨ht, j, by simp only [chunkLo]; omega,
        by simp only [chunkHi]; omega, by omega, h⟩)
      fun st1 ⟨hpc1, hmem1, hk1, hdf1⟩ ↦ ?_
    have hmem1' : st1.data.dmem =
        (List.range' start (t + 1 - start)).foldl (fun d t ↦ tasksOf C t d) d1 := by
      rw [hmem1, hmem, show t + 1 - start = (t - start) + 1 by omega, List.range'_concat,
        List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul,
        show start + (t - start) = t by omega]
      simp only [tasksOf, taskAt, ite_eq_left ht]
    -- The frame is the prologue's.
    have hfr : ∀ p, InRange (stackBelow m 56) 64 p → st1.data.dmem.get? p = d1.get? p :=
      fun p hp ↦ by
        rw [hmem1']
        exact (tasks_regions hc).foldl_writes start _ d1 p fun ⟨_, _, _, hr⟩ ↦ hframe p hp
          (J_of_region hr)
    have hrsp1 : rspOf st1.data = stackBelow m 56 :=
      (hk1 .rsp (by simp [headKept])).trans hrsp
    have hnw56 := frame_noWrap hst
    unfold NoWrap at hnw56
    have hstop64 : stop < 2 ^ 64 := by
      have := hinv1.env.count.2
      have := GPowers.wordOf_lt d1 (C.v + 16#64) 8
      omega
    have hw0 : WordAt d1 (stackBelow m 56) 8 stop := by
      have := hsv1.1
      rwa [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop64] at this
    have hstopw : WordAt st1.data.dmem (rspOf st1.data) 8 stop := by
      rw [hrsp1]
      refine hw0.of_agree fun i hi ↦ hfr _ ?_
      simp only [InRange]
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    refine Eventually.bindR (next_spec hp hpc1 hstopw (by rw [hrsp1]; omega)
      (by rw [hrsp1]; exact fun i hi ↦ (hfin i (by omega)).1))
      fun st2 ⟨hrsi2, hpc2, hk2, hd2, hdf2⟩ ↦ ?_
    have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 t := (hk1 .rsi (by simp [headKept])).trans hrsi
    have hrsi2' : reg st2.data .rsi = BitVec.ofNat 64 (t + 1) := by
      rw [hrsi2, hrsi1, BitVec.ofNat_add]
    have heq : (reg st1.data .rsi + 1#64 = BitVec.ofNat 64 stop) ↔ j = 0 := by
      rw [hrsi1, show BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 (t + 1) by
        rw [BitVec.ofNat_add]]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro h
        congr 1
        omega
    have hloop : LoopAt C m d1 start (t + 1) st2.data :=
      ⟨hrsi2', (hk2 .r8 (by simp)).trans ((hk1 .r8 (by simp [headKept])).trans hr8),
        (hk2 .rsp (by simp)).trans hrsp1, hdf2.trans (hdf1.trans hdf), hd2.trans hmem1'⟩
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left (heq.mpr rfl)] at hpc2
      exact .done _ ⟨hpc2, by rw [show stop = t + 1 by omega]; exact hloop⟩
    · rw [ite_eq_right (fun h ↦ hj (heq.mp h))] at hpc2
      exact loop hp hc hnw hst hrdx hstop hinv1 hsv1 hframe hrd hwr hfin j (t + 1) st2 (by omega) (by omega)
        (by omega) hpc2 hloop

/-- **The trampoline on a claim** `c` of the count pass's job: the claim's tasks run, every other
byte the same outside the scratch stack, the return to `retOf m` with RSP 8 above, the
callee-saved registers and the direction flag kept. -/
theorem trampoline_run (hp : Placed code k) (hc : CountsApart C.tot C.seg C.K C.P cell)
    (hnw : CountsNoWrap C) {S : Nat} (hS : 56 ≤ S) {c : ProverAsm.Runtime.Claim}
    (hcs : c.start < c.stop) (hcn : c.stop ≤ (C.P + 4096 - 1) / 4096) {m : MachineData}
    (hrdi : reg m .rdi = C.data) (hrsi : (reg m .rsi).toNat = c.start)
    (hrdx : (reg m .rdx).toNat = c.stop) (hst : StackOk m S)
    (hJ : ∀ p, scratchRet m S p → ¬ C.J p) (hinv : CountsInv C m.dmem)
    (hrd : ∀ p, C.Reads p → Rd p)
    (hwr : ∀ t, c.start ≤ t → t < c.stop →
      ∀ p, regionAt (rangeReg (slotReg C.tot C.seg C.K) C.P (chunkLo 4096) (chunkHi 4096 C.P))
        ((C.P + 4096 - 1) / 4096) t p → Rd p ∧ Wr p)
    (hfr : ∀ i < 64, Rd (stackBelow m 56 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m 56 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SameOutside (regionsEff (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096) c m.dmem)
        st.data.dmem (scratch m S) ∧ Saved m st.data ∧ st.data.df = m.df)
      ⟨m, Kraken.label! finishCountsTrampoline⟩ := by
  rw [show Kraken.label! finishCountsTrampoline = Host.addrOf (k + b0Offset) from
    hp.label entry_at]
  have hst56 := GPowers.stackOk_mono hst hS
  have hframe : ∀ p, InRange (stackBelow m 56) 64 p → ¬ C.J p := fun p h ↦
    hJ p (frame_scratchRet hst hS h)
  have hnw56 := frame_noWrap hst56
  unfold NoWrap at hnw56
  -- The prologue.
  have hdataJ : ∀ i < 8, C.J (C.data + BitVec.ofNat 64 i) := fun i hi ↦
    .inl ⟨C.data, .inl rfl, ProverAsm.Runtime.inRange_add_ofNat _ hi (by decide)⟩
  have hap : Apart (stackBelow m 56) 64 C.data 8 :=
    apart_of_inRange (by decide) (by decide) hnw56 hnw.data fun p h h' ↦ by
      refine hframe p h ?_
      have hp : p = C.data + BitVec.ofNat 64 (p - C.data).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [hp]
      exact hdataJ _ h'
  refine Eventually.bindR (prologue_spec hp hst56 hrdi hinv.env.data hnw.data hap
    (by rw [hrsi, hrdx]; exact hcs) hfr
    fun i hi ↦ hrd _ ⟨_, .inl rfl, inRange_add_ofNat _ hi (by decide)⟩)
    fun st1 ⟨hpc1, hr81, hrsp1, hrsi1, hso1, hkept1, hsv1, hdf1⟩ ↦ ?_
  let d1 := st1.data.dmem
  -- What the tasks read is the prologue's: the job's bytes lie outside the frame.
  have hagree : ∀ p, C.J p → d1.get? p = m.dmem.get? p := fun p hp ↦
    hso1 p fun h ↦ hframe p (by
      have := stackBelow_toNat (m0 := m) (F := 56) (by have := hst56.1; omega)
      rw [inRange_iff (by omega), this] at h ⊢
      omega) hp
  have hinv1 : CountsInv C d1 := hinv.of_reads hkept1 fun p hp ↦ hagree p (.inl hp)
  have hrdx' : reg m .rdx = BitVec.ofNat 64 c.stop := by
    rw [← hrdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hloop := loop (d1 := d1) (start := c.start) hp hc hnw hst56 hrdx' hcn hinv1 hsv1 hframe hrd hwr hfr
    (c.stop - c.start) c.start st1 (by omega) le_rfl (by omega) hpc1
    ⟨by rw [hrsi1, ← hrsi, BitVec.ofNat_toNat, BitVec.setWidth_eq], hr81, hrsp1, hdf1,
      by rw [Nat.sub_self]; rfl⟩
  refine Eventually.bindR hloop fun st2 ⟨hpc2, hrsi2, hr82, hrsp2, hdf2, hmem2⟩ ↦ ?_
  -- The epilogue.
  have hfr2 : ∀ p, InRange (stackBelow m 56) 64 p → st2.data.dmem.get? p = d1.get? p :=
    fun p hp ↦ by
      rw [hmem2]
      exact (tasks_regions hc).foldl_writes c.start _ d1 p fun ⟨_, _, _, hr⟩ ↦ hframe p hp
        (J_of_region hr)
  have hslot : ∀ (o : Nat) (x : Nat), o + 8 ≤ 64 →
      WordAt d1 (stackBelow m 56 + BitVec.ofNat 64 o) 8 x →
      WordAt st2.data.dmem (stackBelow m 56 + BitVec.ofNat 64 o) 8 x := fun o x ho hx ↦
    hx.of_agree fun i hi ↦ hfr2 _ (by
      simp only [InRange]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel,
        BitVec.toNat_ofNat]
      omega)
  have hsv2 : Saves m st2.data.dmem := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hsv1
    refine ⟨?_, hslot 8 _ (by decide) h1, hslot 16 _ (by decide) h2, hslot 24 _ (by decide) h3,
      hslot 32 _ (by decide) h4, hslot 40 _ (by decide) h5, hslot 48 _ (by decide) h6⟩
    have := hslot 0 _ (by decide) (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hret2 : ∀ j < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := fun j hj ↦ by
    have h56 := stackBelow_toNat (m0 := m) (F := 56) (by have := hst56.1; omega)
    have hin : InRange (stackBelow m 56) 64 (rspOf m + BitVec.ofNat 64 j) := by
      rw [inRange_iff (by omega), h56, toNat_add_ofNat _ _ (by have := hst56.2.1; omega)]
      have := hst56.1
      omega
    rw [hfr2 _ hin, hso1 _ fun h ↦ by
      rw [inRange_iff (by omega), h56, toNat_add_ofNat _ _ (by have := hst56.2.1; omega)] at h
      have := hst56.1
      omega]
  have hmap2 : Mapped st2.data.dmem (stackBelow m 56) 64 := fun i hi ↦ by
    rw [hfr2 _ (by
      simp only [InRange]
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)]
    exact hkept1 _ (hst56.2.2 i hi)
  refine (epilogue_spec hp hst56 hpc2 hrsp2 hsv2 hmap2 hret2 hfr).monoR
    fun st3 ⟨hpc3, hrsp3, hd3, hk3, hdf3⟩ ↦ ⟨hpc3, hrsp3, fun q hq ↦ ?_, ⟨fun r hr ↦ ?_, ?_⟩,
      by rw [hdf3, hdf2]⟩
  · -- Memory: the claim's effect outside the scratch stack.
    have hS' := stackBelow_toNat (m0 := m) (F := S) hst.1
    rw [stackBelow] at hS'
    have hnf : ¬ InRange (stackBelow m 56) 56 q := fun h ↦ hq (by
      have h56 := stackBelow_toNat (m0 := m) (F := 56) (by have := hst56.1; omega)
      have := hst.1
      have := hst.2.1
      simp only [scratch]
      rw [inRange_iff (by omega), h56] at h
      rw [inRange_iff (by rw [hS']; omega), hS']
      omega)
    rw [hd3, hmem2]
    simp only [regionsEff, ProverAsm.Runtime.loopEff]
    by_cases hr : ∃ t, c.start ≤ t ∧ t < c.start + (c.stop - c.start) ∧
        regionAt (rangeReg (slotReg C.tot C.seg C.K) C.P (chunkLo 4096) (chunkHi 4096 C.P))
          ((C.P + 4096 - 1) / 4096) t q
    · exact ((tasks_regions hc).foldl_reads c.start _ m.dmem d1
        (fun p ⟨_, _, _, hrp⟩ ↦ (hagree p (J_of_region hrp)).symm) q hr).symm
    · rw [(tasks_regions hc).foldl_writes c.start _ m.dmem q hr,
        (tasks_regions hc).foldl_writes c.start _ d1 q hr]
      exact hso1 q hnf
  · -- The callee-saved registers.
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    all_goals first
      | exact hk3 _ (by simp)
  · -- Mapped memory stays mapped.
    intro q hq
    rw [hd3, hmem2]
    exact kept_foldl (fun t _ d ↦ kept_countsTask hc t d) _ d1 q (hkept1 q hq)

end

/-- **The count pass's trampoline meets the job's contract**: placed at `k`, with a stack of
`S ≥ 56` bytes (its seven pushes), the counts apart (`CountsApart`) and the words not wrapping
around (`CountsNoWrap`), on every claim of the job its effect is the claim's tasks, each pc's
counts made serial (`regionsEff countsTask`). It needs no readiness of the claims: it holds for
every `Ready`. It writes only the counts and its stack, off the runtime's state (`OffRt`), so the
runtime's state and the workers' scratches stay as they were (`RtStep` to `σ` and `lines`). -/
theorem finishCountsTrampoline_spec (hp : Placed code k) (rt : ProverAsm.Runtime.Runtime) {S T : Nat}
    (tbs : Nat → BitVec 64) (off : Nat) (hS : 56 ≤ S) (C : CountsLayout) {cell : BitVec 64}
    (hc : CountsApart C.tot C.seg C.K C.P cell) (hnw : CountsNoWrap C) (vt : BitVec 64)
    (Ready : ProverAsm.Runtime.Claim → DataMem → Prop) :
    ProverAsm.Runtime.JobSpec rt S T tbs off (finishCountsJob C.data vt C.P) cell (CountsInv C)
      C.J Ready (regionsEff (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096)) Eq (fun _ ↦ []) := by
  intro _ c ⟨hcs, hcn, _⟩ σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩, _, hrt, htls, hoff⟩
  refine ((trampoline_run (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) hp hc hnw hS hcs hcn hrdi hrsi hrdx hst hJ hinv
    (fun _ _ ↦ trivial) (fun _ _ _ _ _ ↦ ⟨trivial, trivial⟩) fun _ _ ↦ ⟨trivial, trivial⟩).step1).monoR
    fun st ⟨hpc, hrsp, hso, hsv, hdf'⟩ ↦ Or.inl ⟨hpc, hrsp, σ, lines,
      ⟨⟨_, rfl, fun p hp ↦ hso p fun h ↦ hp (Or.inl h)⟩, ⟨hsv.1, fun p _ h ↦ hsv.2 p h⟩, hdf'.trans hdf, ?_⟩, ?_⟩
  · -- The hole: the claim writes only the counts, data memory, and its stack.
    refine ProverAsm.Runtime.HoleKept.of_sameOutside
      (R := fun p ↦ scratch m S p ∨ ∃ j < C.P, slotReg C.tot C.seg C.K j p) (fun p hp ↦ ?_)
      fun p hp ↦ hp.elim (hst.isSome_of_scratch le_rfl) fun ⟨j, hj, q, _, hq, _, hr⟩ ↦
        (hinv.mapped j hj q (by omega)).isSome_of_inRange hr
    rw [hso p fun h ↦ hp (.inl h)]
    simp only [regionsEff, ProverAsm.Runtime.loopEff]
    exact (tasks_regions hc).foldl_writes c.start _ m.dmem p fun ⟨_, _, _, hr⟩ ↦
      hp (.inr (by obtain ⟨_, e, _, _, he, hr⟩ := hr; exact ⟨e, he, hr⟩))
  -- Memory changed only in the counts and the stack.
  have hW : SameOutside m.dmem st.data.dmem (fun p ↦ C.J p ∨ scratchRet m S p) := fun p hp ↦ by
    rw [hso p fun h ↦ hp (Or.inr (by
      simp only [scratch, scratchRet, InRange] at h ⊢; omega))]
    simp only [regionsEff, ProverAsm.Runtime.loopEff]
    exact (tasks_regions hc).foldl_writes c.start _ m.dmem p fun ⟨_, _, _, hr⟩ ↦
      hp (Or.inl (J_of_region hr))
  exact ⟨ProverX64V3Clmul.Runtime.rtStep_of_offRt hrt htls hsv.2 hW hoff,
    fun _ h ↦ (nomatch h)⟩

end

end ProverX64V3Clmul.Pool.FinishCounts
