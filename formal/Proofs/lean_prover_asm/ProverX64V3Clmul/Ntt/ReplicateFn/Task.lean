module

public import ProverX64V3Clmul.Ntt.ReplicateFn.Entry

/-!
# `replicate`'s `IN_TASK` and the split (x86-64)

From `AtTask` (directive 52): `IN_TASK` tested (clear) and set, its address at `fb + 24` and in R14, the
tasks `replicas · chunks` in R15, `TOPOLOGY` initialized (its `Once` word `0`), and the split (`task_spec`):
fewer than two tasks or threads to the inline path (176), else to `POOL` (68), `AtGo`.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (Capture CaptureAt chunk)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

section
variable [Host]

/-- **At the dispatch** (directive `i`, 176 or 68): RSP `fb + 8`, R14 `IN_TASK`, R15 the tasks; the run's
invariant, the runtime at `σ1` with the entry's live blocks; the frame, `IN_TASK`'s address at `fb + 24`;
`IN_TASK` set; the pool's memory and the window as at the entry. -/
structure AtGo (i k : Nat) (rt : Runtime) (X : RX) (σ1 : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = X.fb + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = X.it
  r15 : reg st.data .r15 = BitVec.ofNat 64 (ntask X.cap)
  inv : RInv rt X σ1 X.sc.lines st.data.dmem
  live : σ1.live = X.σ.live
  frame : FrameAt X st.data.dmem
  itSlot : KeccakF.WordAt st.data.dmem (X.fb + BitVec.ofNat 64 24) X.it
  itSet : st.data.dmem.get? X.it = some 1
  pool : ∀ q, 2 ≤ X.T ∧ PoolMem X.pool X.wp X.T X.m0.dmem q → st.data.dmem.get? q = X.m0.dmem.get? q
  win : ∀ q, InRange X.w X.winB q → st.data.dmem.get? q = X.m0.dmem.get? q

end

end

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

/-- The tasks fit a word: `replicas · chunks ≤ len`. -/
theorem ntask_lt (h : X.Pre rt) : ntask X.cap < 2 ^ 64 ∧ ntask X.cap ≤ X.held * X.numNtts := by
  obtain ⟨-, -, hL0, -, hN64, hdiv, -⟩ := h.values
  have hc : X.cap.chunks ≤ X.L := by
    show (X.L + chunk - 1) / chunk ≤ X.L
    unfold chunk
    exact Nat.div_le_of_le_mul (by omega)
  have hRL : X.R * X.L = X.held * X.numNtts := by
    rw [← hdiv]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.values.2.2.2.2.2.2)
  have : ntask X.cap ≤ X.held * X.numNtts := by
    show X.cap.chunks * X.R ≤ _
    rw [← hRL, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hc
  exact ⟨by omega, this⟩

/-- **`IN_TASK` tested and set, and the split**. -/
theorem task_spec (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) {σ1 : RtState} {st : MachineState}
    (hA : AtTask k rt X σ1 st) {Q : MachineState → Prop}
    (inline : ∀ st', AtGo 176 k rt X σ1 st' → Eventually (step1 Host.exe) Q st')
    (pool : ∀ st', 2 ≤ X.T → 2 ≤ ntask X.cap → AtGo 68 k rt X σ1 st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  set d := st.data.dmem with hd
  have hinv := hA.inv
  -- `TOPOLOGY` in the machine's memory: none of its bytes is what the run may change.
  have htopoC : ∀ i < 20, ¬ X.Chg (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi hc ↦ by
    have hr : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 i) :=
      .inr (.inl (inRange_add_lt hi))
    obtain ⟨hsr, ho, -, hreg⟩ := h.reads hr
    rcases hc with ((hs | he | hw | ⟨-, hpm⟩) | ho' | hu | hl)
    · exact hsr (Trace.scratchRet_of_scratch hs)
    · exact hreg ⟨_, List.mem_append_right _ RX.Pre.it_mem, by rw [he]; simp [InRange]⟩
    · exact hreg ⟨_, List.mem_append_right _ RX.Pre.win_mem, hw⟩
    · exact (h.shared.1 _ hpm) (.inl (inRange_add_lt hi))
    · exact ho ho'
    · have := RX.Pre.mapped_at (ProverX64V3Clmul.Runtime.TopologyAt.mapped h.ready.1)
        (inRange_add_lt (N := topoBytes) hi)
      rw [Option.isNone_iff_eq_none] at hu; rw [hu] at this; cases this
    · obtain ⟨s, hs, hqs⟩ := RX.Pre.lines_sc hl
      exact hreg ⟨s, List.mem_append_left _ hs, hqs⟩
  have htopo : TopologyAt X.T d :=
    ProverX64V3Clmul.Runtime.TopologyAt.of_agree h.ready.1 fun i hi ↦ hinv.same _ (htopoC i hi)
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts htopo
  have hitIn : InRange X.it 1 X.it := by simp [InRange]
  obtain ⟨hitR, hitO, hitG⟩ := h.region_byte RX.Pre.it_mem hitIn
  have hitNF : ∀ q, InRange X.fb 184 q → q ≠ X.it := fun q hq he ↦ by
    subst he
    exact hitR (h.fb_scratchRet hS hq)
  have htopoR : ∀ j < 20, ¬ scratchRet X.m0 X.S (addrOf topologyLabel + BitVec.ofNat 64 j) := fun j hj ↦
    (h.reads (.inr (.inl (inRange_add_lt hj)))).1
  have A01 : Apart X.fb 184 (addrOf topologyLabel) 20 :=
    ProverX64V3Clmul.Mle.EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
      htopoR j hj (h.fb_scratchRet hS hin)
  have A02 : Apart X.fb 184 X.it 1 := ProverX64V3Clmul.Mle.EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ hitNF _ hin (by obtain rfl : j = 0 := (by omega); exact BitVec.add_zero _)
  have A12 : Apart (addrOf topologyLabel) 20 X.it 1 :=
    ProverX64V3Clmul.Mle.EqTabSer.apart_of_out (by decide) (by decide) h.shared.2.1 fun j hj hin ↦ by
      obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero] at hin
      exact (h.reads (.inr (.inl hin))).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.it_mem, hitIn⟩
  set env : Env := { Env.ofMachine st.data [(X.fb, 184), (addrOf topologyLabel, 20), (X.it, 1)]
    (fun _ ↦ 0) 0 with roRegions := [1] } with henv
  have hitM : (d.get? X.it).isSome := by
    have := hA.inTask.1 0 (by decide); rwa [BitVec.add_zero] at this
  have hFmapd : Mapped d X.fb 184 := NativeRustcX64.Mapped.of_kept hFmap hinv.kept
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFmapd, hFnw⟩, ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped htopo, h.shared.2.1⟩,
      ⟨fun i hi ↦ by
        obtain rfl : i = 0 := (by omega)
        show (d.get? (X.it + BitVec.ofNat 64 0)).isSome = true
        rw [BitVec.add_zero]; exact hitM, X.it.isLt⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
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
      ⟨by show reg st.data .rsp = X.fb + BitVec.ofInt 64 8; exact hA.rsp, trivial⟩
      ⟨rfl, trivial⟩ trivial
      ⟨by
        show BinOp.apply .add .W64 (reg st.data .rax) (addrOf inTaskDtpoffLabel) = X.it + BitVec.ofInt 64 0
        rw [Trace.add_apply, hA.rax, Trace.add_ofInt_zero]
        rfl, trivial⟩
  have hL16 : env.load 1 16 4 = BitVec.ofNat 64 0 :=
    Trace.eval_load (ProverX64V3Clmul.Runtime.TopologyAt.once htopo)
  have hL0 : env.load 1 0 8 = BitVec.ofNat 64 perf :=
    Trace.eval_load (by show WordAt d (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                        rw [BitVec.add_zero]; exact hperf)
  have hL8 : env.load 1 8 8 = BitVec.ofNat 64 eff := Trace.eval_load heff
  have hLit : env.load 2 0 1 = BitVec.ofNat 64 0 :=
    Trace.eval_load (by show WordAt d (X.it + BitVec.ofNat 64 0) 1 0; rw [BitVec.add_zero]; exact hA.inTask)
  obtain ⟨hn64, -⟩ := ntask_lt h
  have hmul : (Sym.bin .mul .W64 (.reg .r15) (.reg .rbx)).eval env = BitVec.ofNat 64 (ntask X.cap) := by
    show BinOp.apply .mul .W64 (reg st.data .r15) (reg st.data .rbx) = _
    rw [hA.r15, hA.rbx, Trace.mul_apply]
    show BitVec.ofNat 64 (X.R * X.cap.chunks) = BitVec.ofNat 64 (X.cap.chunks * X.cap.replicas)
    rw [Nat.mul_comm]; rfl
  -- What each path out leaves.
  have out : ∀ (S' : SState), S' ∈ [wTask.S2, wTask.S3] → ∀ st' : MachineState,
      Match env S' st'.data → ∀ i, st'.pc = Host.addrOf (k + i) → AtGo i k rt X σ1 st' := by
    intro S' hS' st' hm i hpc'
    obtain ⟨hr14, hr15, hsp, hmem, hkeep⟩ := taskFacts S' hS'
    have hb0 : env.regions[0]? = some (X.fb, 184) := rfl
    have hitE : itS.eval env = X.it := by
      show BinOp.apply .add .W64 (reg st.data .rax) (addrOf inTaskDtpoffLabel) = X.it
      rw [Trace.add_apply, hA.rax]; rfl
    -- Memory: the slot at `fb + 24` and `IN_TASK` written, the rest kept.
    have hagree : ∀ q, q ≠ X.it → ¬ InRange (X.fb + BitVec.ofNat 64 24) 8 q → st'.data.dmem.get? q = d.get? q :=
      fun q hq hq' ↦ hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ by
        rw [hmem] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simp only at h1 h2
          refine hq' ?_
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)]
          omega
        · simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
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
    have hslot : KeccakF.WordAt st'.data.dmem (X.fb + BitVec.ofNat 64 24) X.it := by
      have := hm.bytesAt_write hb0 (o := 24) (n := 8) (v := itS) (by decide) (by rw [hmem]; decide)
      rwa [hitE] at this
    have hk : Kept d st'.data.dmem := hm.kept_ro hwf
    have hslotW : ∀ q, InRange (X.fb + BitVec.ofNat 64 24) 8 q → InRange X.fb 176 q := fun q hq ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hq
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega
    have hfr176 : ∀ q, InRange X.fb 176 q → InRange X.fb 184 q := fun q hq ↦ by
      unfold InRange at hq ⊢; omega
    have hinv' : RInv rt X σ1 X.sc.lines st'.data.dmem := hinv.writes h hk fun q hq ↦ by
      by_cases hqi : q = X.it
      · exact absurd (.inr (.inl hqi)) hq
      · exact hagree q hqi fun hs ↦ hq (.inl (h.fb_scratch hS (hslotW q hs)))
    have hfb24 : ∀ q, FrameBytes X q → ¬ InRange (X.fb + BitVec.ofNat 64 24) 8 q := fun q hq hin ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hin
      rcases hq with hq | hq
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hq
        omega
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hq
        omega
    have hfbF : ∀ q, FrameBytes X q → InRange X.fb 184 q := fun q hq ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      rcases hq with hq | hq
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hq
        omega
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hq
        omega
    exact {
      pc := hpc'
      rsp := by
        show st'.data.regs.get64 .rsp = _
        rw [hm.regs _ _ hsp]
        rfl
      df := hm.df.trans hA.df
      r14 := (hm.regs _ _ hr14).trans hitE
      r15 := (hm.regs _ _ hr15).trans hmul
      inv := hinv'
      live := hA.live
      frame := hA.frame.of_agree fun q hq ↦ hagree q (hitNF q (hfbF q hq)) (hfb24 q hq)
      itSlot := hslot
      itSet := hset
      pool := fun q hq ↦ by
        rw [hagree q (fun he ↦ (h.poolPre.itApart) (he ▸ hq.2)) fun hin ↦
          (h.reads (.inl hq.2)).1 (h.fb_scratchRet hS (hfr176 q (hslotW q hin)))]
        exact hA.pool q hq
      win := fun q hq ↦ by
        rw [hagree q (fun he ↦ h.region_apart RX.Pre.win_mem RX.Pre.it_mem (fun e ↦ by
            have := congrArg Prod.snd e; simp only [winRegion] at this; omega) hq (he ▸ hitIn)) fun hin ↦
          (h.region_byte RX.Pre.win_mem hq).1 (h.fb_scratchRet hS (hfr176 q (hslotW q hin)))]
        exact hA.win q hq }
  refine walk_then hp wTask hwf (by simp [AllOf, Stop.RetOk]) hA.pc hm0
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
    obtain ⟨hm, -, hpc'⟩ := h1
    exact inline st1 (out _ (by simp) st1 hm 176 hpc')
  · -- One thread: inline.
    obtain ⟨hm, -, hpc'⟩ := h1
    exact inline st1 (out _ (by simp) st1 hm 176 hpc')
  · -- The pool.
    obtain ⟨hm, ⟨hc1, hc2, -⟩, hpc'⟩ := h1
    change (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8))
      (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 1 8 8)
        (env.load 1 0 8)) (BitVec.ofNat 64 1)) = false at hc1
    change CmpOp.apply .ult .W64 ((Sym.bin .mul .W64 (.reg .r15) (.reg .rbx)).eval env)
      (BitVec.ofNat 64 2) = false at hc2
    rw [hL8, hL0, Trace.add_ofNat_apply, show BitVec.ofNat 64 (eff + perf) =
      BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) from BitVec.eq_of_toNat_eq (by simp),
      Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide),
      Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)] at hc1
    rw [hmul, Trace.ult_apply hn64 (by decide)] at hc2
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc1 hc2
    have : 2 ≤ (eff + perf) % 2 ^ 64 := by omega
    have : (eff + perf) % 2 ^ 64 ≤ eff + perf := Nat.mod_le _ _
    exact pool st1 (by omega) (by omega) (out _ (by simp) st1 hm 68 hpc')

end

end ProverX64V3Clmul.Ntt.ReplicateFn
