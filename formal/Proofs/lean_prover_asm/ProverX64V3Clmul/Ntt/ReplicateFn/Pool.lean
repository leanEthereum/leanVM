module

public import ProverX64V3Clmul.Ntt.ReplicateFn.Lock
public import ProverX64V3Clmul.Ntt.ReplicateFn.Job
public import ProverAsm.Runtime.TaskRegions

/-!
# `replicate`'s pool path: `drain`, the join and the locks' release (x86-64)

`pool_drain`: from `drain`'s call (directive 105, `AtPub`), `drain(pool)` under the pool's contract for
race-free jobs (`DrainSpecRaceFree`) with `replicate`'s job (`replJob`, its trampoline's contract
`replJob_keepsLive`, the tasks on disjoint regions `taskRegions`), then the join: `entry`'s read (109),
`CLOSED` set (111; the `Pool` as `JoinAt` gives it, so the `cmpxchg` succeeds and `exited` is the joined
count `0`), both locks released without a wake and no payload (127), to `IN_TASK`'s clear (351, `AtDone`).
The runtime goes from `σ1` to `drain`'s `σ'` (`RInv.drain`). `pool_path`: the lock, the wake loop and this.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (Capture CaptureAt reads ReplSpec replStack)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of Mapped.sub)
open ProverX64V3Clmul.Trace (eval_load apart_of_not_inRange apart_symm get?_of_unwritten)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

/-! ## The run's invariant across `drain` -/

public section

variable [Kraken.Labels] {rt : Runtime} {X : RX}

/-- **Across a step of the runtime** that keeps the live blocks but the scratches' old lines (`RtStep`), hands
no block out but new lines (`NewLiveIn` with no `extra`), and changes no byte the run may not change. -/
theorem RInv.drain {σ1 σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hi : RInv rt X σ1 X.sc.lines m.dmem)
    (hstep : RtStep rt X.T X.sc.tbs X.sc.off σ1 X.sc.lines σ' lines' m m')
    (hnl : NewLiveIn σ1 σ' X.T X.sc.lines lines' []) (hk : Kept m.dmem m'.dmem)
    (hsame : ∀ q, ¬ X.Chg q → m'.dmem.get? q = m.dmem.get? q) : RInv rt X σ' lines' m'.dmem := by
  obtain ⟨hrt, htls, hnewl, hlive, hown, hnewlive⟩ := hstep
  have hun : ∀ q, (m.dmem.get? q).isNone → (X.m0.dmem.get? q).isNone := fun q hu ↦ by
    rw [Option.isNone_iff_eq_none] at hu ⊢
    by_contra hne
    have := hi.kept q (Option.isSome_iff_ne_none.mpr hne)
    rw [hu] at this; cases this
  have hlift : ∀ q, RtMem σ1 X.T X.sc.lines m.dmem q → RtMem X.σ X.T X.sc.lines X.m0.dmem q := by
    rintro q (ho | hu | hl)
    · exact hi.own q ho
    · exact .inr (.inl (hun q hu))
    · exact .inr (.inr hl)
  refine ⟨fun q hq ↦ hk q (hi.kept q hq), fun q hq ↦ (hsame q hq).trans (hi.same q hq), hrt,
    fun b hb hnb ↦ hlive b (hi.live b hb hnb) fun i hi' he ↦
      hnb (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', he.symm⟩),
    fun q ho ↦ ?_, htls, fun i hi' q hq ↦ hlift q (hnewl i hi' q hq), fun b hb hnb q hq ↦ ?_, fun b hb hc ↦ ?_⟩
  · rcases hown q ho with h' | h' | h'
    · exact hi.own q h'
    · exact .inr (.inl (hun q h'))
    · exact .inr (.inr h')
  · by_cases hb1 : b ∈ σ1.live
    · exact hi.newLive b hb1 hnb q hq
    · exact hlift q (hnewlive b hb hb1 q hq)
  · by_cases hb1 : b ∈ σ1.live
    · rcases hi.newIn b hb1 hc with hx | hx
      · cases hx
      · exact hnl b hb (.inr hx)
    · exact hnl b hb (.inl hb1)

/-- A byte of the memory the runtime may change along the run is one the run may change. -/
theorem RInv.rtMem_chg {σ1 : RtState} {d : DataMem} (hi : RInv rt X σ1 X.sc.lines d) {q : BitVec 64}
    (hq : RtMem σ1 X.T X.sc.lines d q) : X.Chg q := by
  rcases hq with ho | hu | hl
  · rcases hi.own q ho with h' | h' | h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · refine .inr (.inr (.inl ?_))
    rw [Option.isNone_iff_eq_none] at hu ⊢
    by_contra hne
    have := hi.kept q (Option.isSome_iff_ne_none.mpr hne)
    rw [hu] at this; cases this
  · exact .inr (.inr (.inr hl))

/-- A byte off the runtime at the entry, mapped and in no scratch, is none the runtime may change along
the run. -/
theorem RInv.not_rtMem {σ1 : RtState} {d : DataMem} (hi : RInv rt X σ1 X.sc.lines d) {q : BitVec 64}
    (ho : ¬ X.σ.own q) (hm : (X.m0.dmem.get? q).isSome) (hsc : ∀ s ∈ X.sc.regions X.T, ¬ InRange s.1 s.2 q) :
    ¬ RtMem σ1 X.T X.sc.lines d q := fun hr ↦ by
  rcases hi.rtMem_chg hr with ((-) | ho' | hu | ⟨i, hi', hl⟩)
  · rcases hr with ho1 | hu | ⟨i, hi', hl⟩
    · rcases hi.own q ho1 with h' | h' | ⟨i, hi', hl⟩
      · exact ho h'
      · rw [Option.isNone_iff_eq_none] at h'; rw [h'] at hm; cases hm
      · exact hsc _ (RX.Pre.line_mem hi') hl
    · have := hi.kept q hm
      rw [Option.isNone_iff_eq_none] at hu; rw [hu] at this; cases this
    · exact hsc _ (RX.Pre.line_mem hi') hl
  · exact ho ho'
  · rw [Option.isNone_iff_eq_none] at hu; rw [hu] at hm; cases hm
  · exact hsc _ (RX.Pre.line_mem hi') hl

/-- The run's own writes are bytes the run may change. -/
theorem wr_chg {q : BitVec 64} (hq : X.Wr q) : X.Chg q := .inl hq

omit [Kraken.Labels] in
/-- **The captures are in the frame**, from `fb + 16`. -/
theorem reads_frame (hFnw : X.fb.toNat + 184 ≤ 2 ^ 64) {r : BitVec 64 × Nat} (hr : r ∈ reads X.env X.cap) :
    X.fb.toNat + 16 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ X.fb.toNat + 176 := by
  have key : ∀ (o n : Nat), 16 ≤ o → o + n ≤ 176 → X.fb.toNat + 16 ≤ (X.fb + BitVec.ofNat 64 o).toNat ∧
      (X.fb + BitVec.ofNat 64 o).toNat + n ≤ X.fb.toNat + 176 := fun o n h1 h2 ↦ by
    rw [toNat_add (by omega)]; omega
  simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 48 8 (by decide) (by decide)
  · exact key 88 40 (by decide) (by decide)
  · exact key 64 8 (by decide) (by decide)
  · exact key 23 1 (by decide) (by decide)
  · exact key 56 8 (by decide) (by decide)
  · exact key 72 8 (by decide) (by decide)
  · exact key 80 8 (by decide) (by decide)

omit [Kraken.Labels] in
/-- The `Pool`'s counter is in the `Pool`. -/
theorem counter_pool {p q : BitVec 64} (hq : InRange (p + BitVec.ofNat 64 poolCounter) 8 q) :
    InRange p poolBytes q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange' hq
  rw [add_off]
  exact inRange_add_lt (by unfold poolCounter poolBytes; omega)

omit [Kraken.Labels] in
/-- A byte of the `Pool` off the counter's offsets is not the counter's. -/
theorem not_counter {p : BitVec 64} (hnw : NoWrap p poolBytes) {i : Nat} (hi : i < poolBytes)
    (hi' : i < 128 ∨ 136 ≤ i) : ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 (p + BitVec.ofNat 64 i) := fun hin ↦ by
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi
  have hpc : poolCounter = 128 := rfl
  have e1 : (p + BitVec.ofNat 64 poolCounter).toNat = p.toNat + poolCounter := toNat_add (by omega)
  have e2 : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := toNat_add (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, e2] at hin
  omega

end

/-! ## `drain` and the join -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

/-- **`drain` and the join**: from `drain`'s call (105) to `IN_TASK`'s clear (351), or a stop. -/
theorem pool_drain (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) (hN : 2 ≤ ntask X.cap)
    {Smc : Nat} (hrepl : ReplSpec Smc) (hd : DrainSpecRaceFree rt (replStack Smc) X.cell X.sc.off)
    (hSd : replStack Smc + drainFrame + 176 ≤ X.S) {σ1 : RtState} {st : MachineState}
    (hA : AtPub 105 k rt X σ1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ' lc, AtDone k rt X σ' lc st') ∨ AtStop st') st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  have PP := h.poolPre
  have hpa0 := h.poolAt
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa0).2
  have hR : 0 < X.R := R_pos (t := 0) (by omega)
  have hst0 := h.stackOk
  have hS1 := hst0.1
  set d := st.data.dmem with hd0
  have hk0 : Kept X.m0.dmem d := hA.inv.kept
  have hPm : ∀ i < poolBytes, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (X.pool + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inl (.inl (inRange_add_lt hi))
  have hGS : ∀ i < 8, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inr (.inr (inRange_add_lt hi))))
  have hGnp : ∀ i < 8, ¬ PoolMem X.pool X.wp X.T X.m0.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi hp' ↦ (PP.statics _ hp').2 (inRange_add_lt hi)
  have hgnw : NoWrap (addrOf globalPanicCountLabel) 8 := by rw [← panicCountAddr_eq]; exact h.panicFree.1.1
  -- The call's walk.
  let env : Env := Env.ofMachine st.data [(X.fb, 184), (X.pool, poolBytes)] (fun _ ↦ 0)
    (Host.addrOf (k + 109)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env)
    ⟨⟨NativeRustcX64.Mapped.of_kept hFmap hk0, hFnw⟩,
      ⟨fun i hi ↦ hk0 _ ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa0).1 i hi), hpnw⟩, trivial⟩
    (List.pairwise_pair.mpr (fb_apart_reads (n := poolBytes) h hS (by decide) hPm))).toWFRo
  have hm0 : Match env callS st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨by show reg st.data .rsp = X.fb + BitVec.ofInt 64 8; exact hA.rsp,
      by show reg st.data .r14 = X.pool + BitVec.ofInt 64 0; rw [hA.r14, Trace.add_ofInt_zero], trivial⟩
    trivial trivial trivial
  obtain ⟨hdi, hsp, hmem, hbx, h14, hkc⟩ := callFacts
  refine walk_then hp wCall hwf ⟨rfl, trivial⟩ hA.pc hm0 ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨m, pc1⟩ := st1
  obtain ⟨hm1, -, hpc1, hret1⟩ := hh
  simp only at hpc1 hm1 hret1
  subst hpc1
  set M1 := m.dmem with hM1
  have hrspm : rspOf m = X.fb := by
    show m.regs.get64 .rsp = _
    rw [hm1.regs _ _ hsp]
    exact Trace.add_ofInt_zero _
  have hrdi : reg m .rdi = X.pool := (hm1.regs _ _ hdi).trans (Trace.add_ofInt_zero _)
  have hk1 : Kept d M1 := hm1.kept_ro hwf
  have hs01 : SameOutside d M1 (InRange X.fb 8) := fun q hq ↦ hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, e1, e2⟩ ↦ by
    rw [hmem] at hw
    simp only [List.mem_singleton] at hw
    subst hw
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at e1 e2
    exact hq (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)
  have hfb8 : ∀ q, InRange X.fb 8 q → scratch X.m0 X.S q ∧ q.toNat < X.fb.toNat + 8 := fun q hq ↦ by
    refine ⟨h.fb_scratch hS (by unfold InRange at hq ⊢; omega), ?_⟩
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
    omega
  have hlo : ∀ q, (¬ scratch X.m0 X.S q ∨ X.fb.toNat + 8 ≤ q.toNat) → M1.get? q = d.get? q := fun q hq ↦
    hs01 q fun hin ↦ by
      rcases hq with hq | hq
      · exact hq (hfb8 q hin).1
      · have := (hfb8 q hin).2; omega
  have inv1 : RInv rt X σ1 X.sc.lines M1 := hA.inv.writes h hk1 fun q hq ↦ hs01 q fun hin ↦ hq (.inl (hfb8 q hin).1)
  have hnS : ∀ q, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q → ¬ scratch X.m0 X.S q := fun q hq hs ↦
    (h.reads hq).1 (Trace.scratchRet_of_scratch hs)
  have hPW1 : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d (X.pool + BitVec.ofNat 64 o) n v →
      WordAt M1 (X.pool + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_off]; exact hlo _ (.inl (hnS _ (hPm _ (by omega))))
  have hwin1 : ∀ q, InRange X.w X.winB q → M1.get? q = X.m0.dmem.get? q := fun q hq ↦
    (hlo q (.inl fun hs ↦ (h.region_byte RX.Pre.win_mem hq).1 (Trace.scratchRet_of_scratch hs))).trans (hA.win q hq)
  have hfr1 : ∀ q, FrameBytes X q → M1.get? q = d.get? q := fun q hq ↦
    hlo q (.inr (by have := (frameBytes_toNat hFnw hq).1; omega))
  -- The stack `drain` takes.
  set Sd := replStack Smc with hSd_def
  have hsb : (rspOf X.m0 - BitVec.ofNat 64 X.S).toNat = (rspOf X.m0).toNat - X.S := toNat_sub_of hst0.1
  have hfsd : (X.fb - BitVec.ofNat 64 (Sd + drainFrame)).toNat = X.fb.toNat - (Sd + drainFrame) :=
    toNat_sub_of (by omega)
  have hcallee : ∀ q, scratchRet m (Sd + drainFrame) q → scratch X.m0 X.S q :=
    fun q hq ↦ h.callee_scratch (Sr := Sd + drainFrame) (by omega) hrspm hq
  have hcalleeLt : ∀ q, scratchRet m (Sd + drainFrame) q → q.toNat < X.fb.toNat + 8 := fun q hq ↦ by
    unfold scratchRet at hq
    rw [hrspm, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfsd]; omega), hfsd] at hq
    omega
  -- Bytes off the runtime.
  have hoffRt : ∀ q, ¬ X.σ.own q → GotApart q 1 → (X.m0.dmem.get? q).isSome →
      (∀ s ∈ X.sc.regions X.T, ¬ InRange s.1 s.2 q) → OffRt σ1 X.T X.sc.tbs X.sc.off X.sc.lines q :=
    fun q ho hg hm hsc ↦ ⟨fun ho1 ↦ by
        rcases inv1.own q ho1 with h' | h' | h'
        · exact ho h'
        · rw [Option.isNone_iff_eq_none] at h'; rw [h'] at hm; cases hm
        · obtain ⟨s, hs, hqs⟩ := RX.Pre.lines_sc h'; exact hsc s hs hqs,
      hg, fun i hi hin ↦ hin.elim (fun hc ↦ hsc _ (RX.Pre.cell_mem hi) hc) fun hl ↦ hsc _ (RX.Pre.line_mem hi) hl⟩
  have hgotS : ∀ q, scratchRet X.m0 X.S q → GotApart q 1 := fun q hr l hl i hi hin ↦ by
    rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin] at hr
    exact h.rtPre.2.2.2.2.2 l hl i hi hr
  have hoffS : ∀ q, scratchRet X.m0 X.S q → OffRt σ1 X.T X.sc.tbs X.sc.off X.sc.lines q := fun q hr ↦
    hoffRt q (h.rtPre.2.2.2.1 q hr) (hgotS q hr) (RX.Pre.mapped_at hst0.2.2 hr) fun s hs hqs ↦ h.sc_stack hs hqs hr
  have hoffR : ∀ {r : BitVec 64 × Nat}, r ∈ X.rs ++ replRo → ∀ q, InRange r.1 r.2 q →
      (X.m0.dmem.get? q).isSome → OffRt σ1 X.T X.sc.tbs X.sc.off X.sc.lines q := fun hr q hq hm ↦
    hoffRt q (h.region_byte hr hq).2.1 (h.region_byte hr hq).2.2 hm fun s hs hqs ↦ h.region_sc hr hs hq hqs
  -- The message held apart, a region.
  have hmsgR : ∀ p, X.cap.inPlace = false → InRange X.cap.msg (8 * X.cap.msgLen) p →
      reg X.m0 .rdx ≠ 0 ∧ InRange (reg X.m0 .rdx) (8 * X.msgW.length) p ∧ (X.m0.dmem.get? p).isSome := by
    intro p hip hq
    have hz : reg X.m0 .rdx ≠ 0 := fun hz ↦ by
      have : X.cap.inPlace = true := decide_eq_true hz
      rw [this] at hip; cases hip
    have hm' : X.cap.msg = reg X.m0 .rdx := by show X.msgA = _; unfold RX.msgA; rw [ite_eq_right hz]
    have hL : X.msgW.length = X.L := (h.msg hz).2
    have hmap := RX.Pre.mapped_at (h.msg_geo hR).1 hq
    rw [hm'] at hq
    exact ⟨hz, by rw [hL]; exact hq, hmap⟩
  have hJoff : ∀ p, replJ X.env X.cap p ∨ scratchRet m (Sd + drainFrame) p →
      OffRt σ1 X.T X.sc.tbs X.sc.off X.sc.lines p := by
    rintro p ((⟨r, hr, hq⟩ | hq | ⟨hip, hq⟩) | hq)
    · have hrf := reads_frame hFnw hr
      have hnw : r.1.toNat + r.2 ≤ 2 ^ 64 := by omega
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw] at hq
      exact hoffS p (h.fb_scratchRet hS (by rw [ProverX64V3Clmul.Runtime.inRange_iff hFnw]; omega))
    · rw [h.capWin] at hq
      exact hoffR RX.Pre.win_mem p hq (RX.Pre.mapped_at h.winMapped hq)
    · obtain ⟨hz, hq', hm'⟩ := hmsgR p hip hq
      exact hoffR (RX.Pre.msg_mem hz) p hq' hm'
    · exact hoffS p (Trace.scratchRet_of_scratch (hcallee p hq))
  have hnJ : ∀ p, scratchRet m (Sd + drainFrame) p → ¬ replJ X.env X.cap p := by
    intro p hp' hj
    have hlt := hcalleeLt p hp'
    have hsr := Trace.scratchRet_of_scratch (hcallee p hp')
    rcases hj with ⟨r, hr, hq⟩ | hq | ⟨hip, hq⟩
    · have hrf := reads_frame hFnw hr
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
      omega
    · rw [h.capWin] at hq
      exact (h.region_byte RX.Pre.win_mem hq).1 hsr
    · obtain ⟨hz, hq', -⟩ := hmsgR p hip hq
      exact (h.region_byte (RX.Pre.msg_mem hz) hq').1 hsr
  -- The job and its invariant.
  have hw : X.cap.dst.toNat + X.cap.winBytes ≤ 2 ^ 64 := by rw [h.capWin]; exact h.winNw
  have hcellW : ∀ i < 8, ¬ InRange X.cap.dst X.cap.winBytes (X.cell + BitVec.ofNat 64 i) := fun i hi hin ↦ by
    rw [h.capWin] at hin
    exact (h.reads (.inr (.inr (.inr (.inl (inRange_add_lt hi)))))).2.2.2
      ⟨_, List.mem_append_right _ RX.Pre.win_mem, hin⟩
  have hTR := taskRegions (c := X.cap) X.B hR hw hcellW
  have hjobK := replJob_keepsLive hrepl rt X.T X.sc.tbs X.sc.off X.env X.cap X.B X.cell (fun _ _ ↦ True)
  have he := regions_commute hTR
  have hframe1 : FrameAt X M1 := hA.frame.of_agree hfr1
  have hinv : ReplInv X.env X.cap X.B X.cell M1 := by
    refine ⟨hframe1.cap, hR, ?_, hw, ?_, fun k' hk' ↦ ?_, fun r hr ↦ ?_, hcellW⟩
    · rw [h.capWin]; exact Mapped.of_kept h.winMapped inv1.kept
    · by_cases hz : reg X.m0 .rdx = 0
      · exact .inl ⟨decide_eq_true hz, by show X.msgA = X.w; unfold RX.msgA RX.w; rw [ite_eq_left hz]⟩
      · right
        have hm' : X.cap.msg = reg X.m0 .rdx := by show X.msgA = _; unfold RX.msgA; rw [ite_eq_right hz]
        have hL : X.msgW.length = X.L := (h.msg hz).2
        have ha := h.msg_apart hz
        have hnw := (h.regions.1 _ (RX.Pre.msg_mem hz)).1.1
        rw [hL] at ha hnw
        refine ⟨decide_eq_false hz, by rw [hm']; exact hnw, ?_⟩
        rw [hm', h.capWin]
        unfold Apart at ha
        show (reg X.m0 .rdx).toNat + 8 * X.L ≤ X.w.toNat ∨ X.w.toNat + X.winB ≤ (reg X.m0 .rdx).toNat
        omega
    · have hms := msg_same h hR (n := 0) (Nat.zero_le _) inv1 (fun q hq ↦ (hwin1 q hq).trans rfl) hk'
      rw [show X.cap.msg = X.msgA from rfl, hms]
      show X.m0.dmem.get? (X.msgA + BitVec.ofNat 64 k') =
        some ((X.m0.dmem.get? (X.msgA + BitVec.ofNat 64 k')).getD 0)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h.msg_geo hR).1 k' hk')
      rw [hv]
      rfl
    · have hrf := reads_frame hFnw hr
      rw [h.capWin]
      have hwf' := win_fb h hS
      show r.1.toNat + r.2 ≤ X.w.toNat ∨ X.w.toNat + X.winB ≤ r.1.toNat
      omega
  -- `drain`'s precondition.
  obtain ⟨w0, hw0, hw0lt⟩ := h.ready.2.2.1
  have hcell1 : WordAt M1 X.cell 8 w0 :=
    inv1.readsW h (fun i hi ↦ ⟨.inr (.inr (.inr (.inl (inRange_add_lt hi)))), PP.cellApart i hi⟩) hw0
  have hrr := (List.pairwise_append.mp h.regions.2).2.2
  have hvtM : (addrOf replicateVtableLabel, vtableCall + 8) ∈ replRo := by
    simp [replRo, vtableRegions, dispatchVtables, replicateVtables]
  have hvtC : ∀ i < vtableCall + 8, ¬ X.Chg (addrOf replicateVtableLabel + BitVec.ofNat 64 i) := fun i hi hc ↦ by
    have hq : InRange (addrOf replicateVtableLabel) (vtableCall + 8) (addrOf replicateVtableLabel + BitVec.ofNat 64 i) :=
      inRange_add_lt hi
    obtain ⟨hsr, ho, -⟩ := h.region_byte RX.Pre.vt_mem hq
    obtain ⟨hmap, hro⟩ := h.rodata _ RX.Pre.vt_mem_ro
    have hnw := (h.regions.1 _ RX.Pre.vt_mem).1.1
    rcases hc with ((hs | he' | hwn | ⟨-, hpm⟩) | ho' | hu | hl)
    · exact hsr (Trace.scratchRet_of_scratch hs)
    · have hitRs : (X.it, 1) ∈ X.rs := by simp [RX.rs, replRegions, RX.it]
      have hqi : InRange X.it 1 (addrOf replicateVtableLabel + BitVec.ofNat 64 i) := by
        rw [he']; simp [InRange]
      have hitnw : NoWrap X.it 1 := (h.regions.1 _ RX.Pre.it_mem).1.1
      exact not_both_of_apart (hrr (X.it, 1) hitRs _ hvtM) hitnw hnw hqi hq
    · have hwRs : winRegion X.w X.numNtts X.held ∈ X.rs := by simp [RX.rs, replRegions, RX.w]
      exact not_both_of_apart (hrr _ hwRs _ hvtM) h.winNw hnw hwn hq
    · exact (hro i hi).2 hpm
    · exact ho ho'
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none] at hu; rw [hu] at this; cases this
    · obtain ⟨s, hs, hqs⟩ := RX.Pre.lines_sc hl
      exact h.region_sc RX.Pre.vt_mem hs hq hqs
  have hvt0 := h.vt (replicateVtableLabel, (transformVtables.lookup replicateVtableLabel).getD "")
    (by simp [replicateVtables])
  have hlab : (transformVtables.lookup replicateVtableLabel).getD "" = Replicate.replLabel := by decide
  rw [hlab] at hvt0
  have hvt1 : VtableSlotAt M1 (addrOf replicateVtableLabel) vtableCall (Kraken.label! Replicate.replLabel) :=
    ⟨hvt0.1.of_agree fun i hi ↦ by
      rw [add_off]; exact inv1.same _ (hvtC _ (by unfold vtableCall at *; omega)), hvt0.2⟩
  have hDP : DrainPre Sd X.T (replJob X.env X.cap) X.cell 0 w0 m := by
    refine ⟨⟨by rw [hrspm]; omega, by rw [hrspm]; omega, ?_⟩, by rw [hrspm]; have := h.rsp16; omega, ?_,
      by rw [hrdi]; exact hpnw, by rw [hrdi]; exact hPW1 (by decide) hA.counter, ?_, hcell1, hw0lt,
      hm1.df.trans hA.df⟩
    · rw [hrspm]
      refine Mapped.of_kept (Mapped.of_kept (Mapped.sub hst0.2.2 (by rw [hfsd, hsb]; omega)
        (by rw [hfsd, hsb]; omega) (by rw [hsb]; omega)) hk0) hk1
    · exact ProverX64V3Clmul.Runtime.TopologyAt.of_agree h.ready.1 fun i hi ↦
        inv1.reads h (.inr (.inl (inRange_add_lt hi))) (fun hp' ↦ (h.shared.1 _ hp') (.inl (inRange_add_lt hi)))
          (RX.Pre.mapped_at (ProverX64V3Clmul.Runtime.TopologyAt.mapped h.ready.1) (inRange_add_lt (N := topoBytes) hi))
    · rw [hrdi]
      refine ⟨fun he' ↦ ?_, hPW1 (by decide) hA.data, hPW1 (by decide) hA.vt, hPW1 (by decide) hA.tasks, hvt1⟩
      have h48 : (X.fb + BitVec.ofNat 64 48).toNat = X.fb.toNat + 48 := toNat_add (by omega)
      have := congrArg BitVec.toNat he'
      change (X.fb + BitVec.ofNat 64 48).toNat = (0 : BitVec 64).toNat at this
      rw [h48] at this
      simp at this
  have hspec := hd X.T (replJob X.env X.cap) 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ1 X.sc.tbs X.sc.lines (fun _ ↦ [])
    (fun _ ↦ True) (upToBlocks_eq _) ((KeepsLiveJob.jobSpec hjobK).in (fun _ ↦ rfl) _) (fun _ _ _ ↦ rfl)
    (regions_confined hTR)
    (replInv_frame X.env X.cap X.B X.cell) (readyFrame_true _) (invSame_eq _) (readySame_eq _)
    (freeFrame_none _ _ _) (regions_raceFree hTR) (fun _ hp' ↦ hp'.elim) he.upTo m
    ⟨hDP, hinv, allReady_true _ _ _ _, heapPre_nil, inv1.rtAt, inv1.tls, hJoff, hnJ, fun _ _ ↦ trivial⟩
  refine Eventually.bind hspec fun st3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, hrsp3, hpost⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  have hran := DrainPost.ranInOrder (upToBlocks_eq _) he.upTo hpost
  obtain ⟨⟨cs, π, dd, σ', lines', -, -, hdd, hso, hstep, -, hkeep, -⟩, hsv3, hdf3⟩ := hpost
  set M2 := st3.data.dmem with hM2
  -- What `drain` keeps.
  have hkD : ∀ q, ¬ scratch m (Sd + drainFrame) q → ¬ InRange (X.pool + BitVec.ofNat 64 poolCounter) 8 q →
      ¬ RtMem σ1 X.T X.sc.lines M1 q → ¬ InRange X.w X.winB q → M2.get? q = M1.get? q := fun q e1 e2 e3 e4 ↦ by
    rw [hso q fun hc ↦ by
      rcases hc with hc | hc | hc | hc
      · exact e1 hc
      · rw [hrdi] at hc; exact e2 hc
      · exact hc
      · exact e3 hc.1, hdd]
    exact runClaims_get?_of (regions_confined hTR).1 (fun c hc ↦ by
      obtain ⟨t, -, -, ht, hr⟩ := (regionsW_iff c q).mp hc
      exact e4 (by rw [← h.capWin]; exact taskReg_win ht hR hw hr)) π M1
  have hsc' : ∀ q, scratch m (Sd + drainFrame) q → scratch X.m0 X.S q ∧ q.toNat < X.fb.toNat + 8 := fun q hq ↦
    ⟨hcallee q (Trace.scratchRet_of_scratch hq), hcalleeLt q (Trace.scratchRet_of_scratch hq)⟩
  have hsame2 : ∀ q, ¬ X.Chg q → M2.get? q = M1.get? q := fun q hq ↦
    hkD q (fun hs ↦ hq (.inl (.inl (hsc' q hs).1)))
      (fun hc ↦ hq (.inl (.inr (.inr (.inr ⟨hT, .inl (counter_pool hc)⟩)))))
      (fun hr ↦ hq (inv1.rtMem_chg hr)) (fun hw' ↦ hq (.inl (.inr (.inr (.inl hw')))))
  have inv2 : RInv rt X σ' lines' M2 := inv1.drain hstep (hkeep hjobK) hsv3.2 hsame2
  have hkDr : ∀ q, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q → (X.m0.dmem.get? q).isSome →
      ¬ InRange (X.pool + BitVec.ofNat 64 poolCounter) 8 q → M2.get? q = M1.get? q := fun q hq hm hc ↦
    hkD q (fun hs ↦ (h.reads hq).1 (Trace.scratchRet_of_scratch (hsc' q hs).1)) hc
      (inv1.not_rtMem (h.reads hq).2.1 hm fun s hs hqs ↦ (h.reads hq).2.2.2 ⟨s, List.mem_append_left _ hs, hqs⟩)
      fun hw' ↦ (h.reads hq).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hw'⟩
  have hkDb : ∀ q, InRange X.fb 184 q → X.fb.toNat + 8 ≤ q.toNat → M2.get? q = M1.get? q := fun q hq hle ↦ by
    have hsr := h.fb_scratchRet hS hq
    refine hkD q (fun hs ↦ by have := (hsc' q hs).2; omega)
      (fun hc ↦ fb_not_reads h hS hq (.inl (.inl (counter_pool hc))))
      (inv1.not_rtMem (h.rtPre.2.2.2.1 q hsr) (RX.Pre.mapped_at hst0.2.2 hsr) fun s hs hqs ↦ h.sc_stack hs hqs hsr)
      fun hw' ↦ (h.region_byte RX.Pre.win_mem hw').1 hsr
  have hkDf : ∀ q, FrameBytes X q → M2.get? q = M1.get? q := fun q hq ↦
    hkDb q (frameBytes_fb hFnw hq) (by have := (frameBytes_toNat hFnw hq).1; omega)
  -- The window after `drain`: the tasks run in order.
  obtain ⟨⟨cs', d', ht', hd', hso'⟩, -, -⟩ := hran
  have hwin2 : ∀ q, InRange X.w X.winB q →
      M2.get? q = (tasksRun (task X.cap X.B) (ntask X.cap) X.m0.dmem).get? q := fun q hq ↦ by
    have hnot : ¬ (DrainFrame Sd σ1 X.T X.sc.lines m q ∨ False) := by
      rintro ((hs | hc | hrm) | hf)
      · exact (h.region_byte RX.Pre.win_mem hq).1 (Trace.scratchRet_of_scratch (hsc' q hs).1)
      · rw [hrdi] at hc
        exact (h.reads (.inl (.inl (counter_pool hc)))).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩
      · exact inv1.not_rtMem (h.region_byte RX.Pre.win_mem hq).2.1 (RX.Pre.mapped_at h.winMapped hq)
          (fun s hs hqs ↦ h.region_sc RX.Pre.win_mem hs hq hqs) hrm
      · exact hf
    rw [hso' q hnot, hd', runClaims_regions (f := task X.cap X.B) (n := ntask X.cap) ht']
    obtain ⟨e1, e2⟩ := hTR.tasksRun_get? M1 q
    obtain ⟨f1, f2⟩ := hTR.tasksRun_get? X.m0.dmem q
    by_cases hex : ∃ t < ntask X.cap, taskReg X.cap t q
    · obtain ⟨t, ht, hr⟩ := hex
      rw [e1 t ht hr, f1 t ht hr]
      show (bytesWrite X.cap.copyDst (taskB X.cap X.B) (taskSz X.cap) t _).get? q =
        (bytesWrite X.cap.copyDst (taskB X.cap X.B) (taskSz X.cap) t _).get? q
      rw [get?_bytesWrite _ _ _ (taskSz_le _ t), get?_bytesWrite _ _ _ (taskSz_le _ t),
        ite_eq_left (show bytesReg X.cap.copyDst (taskSz X.cap) t q from hr),
        ite_eq_left (show bytesReg X.cap.copyDst (taskSz X.cap) t q from hr)]
    · have hn : ∀ t < ntask X.cap, ¬ taskReg X.cap t q := fun t ht hr ↦ hex ⟨t, ht, hr⟩
      rw [e2 hn, f2 hn]
      exact hwin1 q hq
  -- The `Pool` at `drain`'s return.
  have hJ1 : JoinAt X.pool M1 := JoinAt.of_lock hpa0 (fun q hq ↦ hk1 q (hk0 q hq))
    (fun i hi hn ↦ (hlo _ (.inl (hnS _ (hPm i hi)))).trans (hA.pool i hi hn))
    (fun i hi ↦ inv1.reads h (hGS i hi) (hGnp i hi) ((ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa0).1 i hi)) hgnw
    (hPW1 (by decide) hA.entry) (hPW1 (by decide) hA.exited) (hPW1 (by decide) hA.lock)
  have hpm1 : ∀ i < poolBytes, (M1.get? (X.pool + BitVec.ofNat 64 i)).isSome := fun i hi ↦ hJ1.mapped i hi
  have hgnc : ∀ i < 8, ¬ InRange (X.pool + BitVec.ofNat 64 poolCounter) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi hc ↦ hGnp i hi (.inl (counter_pool hc))
  have hJ2 : JoinAt X.pool M2 := hJ1.of_agree hsv3.2
    (fun i h1' h2' ↦ hkDr _ (hPm i h2') ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa0).1 i h2')
      (not_counter hpnw h2' (.inr (by unfold poolEntry at h1'; omega))))
    fun i hi ↦ hkDr _ (hGS i hi) ((ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa0).1 i hi) (hgnc i hi)
  -- The callee-saved registers.
  have hkm : ∀ r ∈ [Reg64.rbp, .r12], reg m r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkc hr
  have hr14_3 : reg st3.data .r14 = X.pool := (hsv3.1 .r14 rfl).trans ((hm1.regs _ _ h14).trans (Trace.add_ofInt_zero _))
  have hr12_3 : reg st3.data .r12 = BitVec.ofNat 64 (2 ^ 63) :=
    (hsv3.1 .r12 rfl).trans ((hkm .r12 (by simp)).trans hA.r12)
  have hrbp3 : reg st3.data .rbp = BitVec.ofNat 64 0 := (hsv3.1 .rbp rfl).trans ((hkm .rbp (by simp)).trans hA.rbp)
  have hrbx3 : reg st3.data .rbx = X.pool + BitVec.ofInt 64 536 := (hsv3.1 .rbx rfl).trans
    ((hm1.regs _ _ hbx).trans (congrArg (· + BitVec.ofInt 64 536) (show env.base 1 = X.pool from rfl)))
  have hrsp3' : reg st3.data .rsp = X.fb + 8#64 := by
    show rspOf st3.data = _; rw [hrsp3, hrspm]
  -- `entry`'s read (109).
  have hwfP : ∀ (dm : MachineData), dm.dmem = M2 → (Env.ofMachine dm [(X.pool, poolBytes)]).WFRo := fun dm hdm ↦
    (Env.wf_of (env := Env.ofMachine dm [(X.pool, poolBytes)])
      ⟨⟨by show Mapped dm.dmem _ _; rw [hdm]; exact hJ2.mapped, hJ2.nw⟩, trivial⟩
      (List.pairwise_singleton _ _)).toWFRo
  have hmP : ∀ (dm : MachineData), reg dm .r14 = X.pool → Match (Env.ofMachine dm [(X.pool, poolBytes)]) joinS dm :=
    fun dm h14' ↦ match_ofMachine ⟨rfl, trivial⟩
      ⟨by show reg dm .r14 = X.pool + BitVec.ofInt 64 0; rw [h14', Trace.add_ofInt_zero], trivial⟩
      trivial trivial trivial
  have hL256 : ∀ (dm : MachineData), dm.dmem = M2 →
      (Env.ofMachine dm [(X.pool, poolBytes)]).load 0 256 8 = BitVec.ofNat 64 0 := fun dm hdm ↦
    eval_load (by show WordAt dm.dmem _ _ _; rw [hdm]; exact hJ2.entry)
  have hL384 : ∀ (dm : MachineData), dm.dmem = M2 →
      (Env.ofMachine dm [(X.pool, poolBytes)]).load 0 384 8 = BitVec.ofNat 64 0 := fun dm hdm ↦
    eval_load (by show WordAt dm.dmem _ _ _; rw [hdm]; exact hJ2.exited)
  obtain ⟨hax4, hmem4, h14_4, hk4⟩ := join0Facts
  refine walk_then hp wJoin0 (hwfP st3.data rfl) ⟨trivial, trivial⟩ (hpc3.trans hret1)
    (hmP st3.data hr14_3) ⟨fun st4 h4 ↦ ?_, trivial⟩
  obtain ⟨hm4, -, hpc4⟩ := h4
  have hd4 : st4.data.dmem = M2 := hm4.dmem_eq_ro (hwfP st3.data rfl) hmem4
  have hk4' : ∀ r ∈ [Reg64.rsp, .r12, .rbx, .rbp], reg st4.data r = reg st3.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hk4 hr
  have hrax4 : reg st4.data .rax = BitVec.ofNat 64 0 := (hm4.regs _ _ hax4).trans (hL256 _ rfl)
  have hr14_4 : reg st4.data .r14 = X.pool :=
    (hm4.regs _ _ h14_4).trans (by show X.pool + BitVec.ofInt 64 0 = X.pool; rw [Trace.add_ofInt_zero])
  -- `CLOSED` set (111).
  obtain ⟨hmem5, h14_5, hwi5, hk5⟩ := closeFacts
  have hwf4 := hwfP st4.data hd4
  refine walk_then hp wClose hwf4 ⟨trivial, trivial, trivial, trivial⟩ hpc4 (hmP st4.data hr14_4)
    ⟨fun st5 h5 ↦ ?_, fun st5 h5 ↦ ?_, fun st5 h5 ↦ ?_, trivial⟩
  rotate_left
  · obtain ⟨-, ⟨hc1, -⟩, -⟩ := h5
    change CmpOp.apply .eq .W64 ((Env.ofMachine st4.data [(X.pool, poolBytes)]).load 0 384 8)
      (BinOp.apply .bzhi .W64 (reg st4.data .rax) (BinOp.apply .merge .W8
        (BinOp.apply .or .W64 (reg st4.data .rax) (reg st4.data .r12)) (BitVec.ofNat 64 63))) = false at hc1
    rw [hrax4, hL384 _ hd4, (hk4' .r12 (by simp)).trans hr12_3] at hc1
    exact absurd hc1 (by decide)
  · obtain ⟨-, ⟨hc1, -⟩, -⟩ := h5
    change CmpOp.apply .eq .W64 (reg st4.data .rax) ((Env.ofMachine st4.data [(X.pool, poolBytes)]).load 0 256 8)
      = false at hc1
    rw [hrax4, hL256 _ hd4] at hc1
    exact absurd hc1 (by decide)
  obtain ⟨hm5, -, hpc5⟩ := h5
  set M5 := st5.data.dmem with hM5
  have hd5o : ∀ q, ¬ InRange X.pool poolBytes q → M5.get? q = M2.get? q := fun q hq ↦ by
    rw [get?_of_unwritten hm5 hwf4 hwi5 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq hin]
    show st4.data.dmem.get? q = _
    rw [hd4]
  have hd5p : ∀ i < poolBytes, (i < 256 ∨ 264 ≤ i) →
      M5.get? (X.pool + BitVec.ofNat 64 i) = M2.get? (X.pool + BitVec.ofNat 64 i) := fun i hi hi' ↦ by
    rw [region_byte hm5 (r := 0) rfl hi (by rw [hmem5]; simp only [findWrite]; split <;> first | rfl | omega)]
    show st4.data.dmem.get? _ = _
    rw [hd4]
  have hk25 : Kept M2 M5 := fun q hq ↦ hm5.kept_ro hwf4 q (by show (st4.data.dmem.get? q).isSome; rw [hd4]; exact hq)
  have hk5' : ∀ r ∈ [Reg64.rsp, .rbx, .rbp], reg st5.data r = reg st4.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hk5 hr
  have hr14_5 : reg st5.data .r14 = X.pool :=
    (hm5.regs _ _ h14_5).trans (by show X.pool + BitVec.ofInt 64 0 = X.pool; rw [Trace.add_ofInt_zero])
  have hrbx5 : reg st5.data .rbx = X.pool + BitVec.ofInt 64 536 :=
    (hk5' .rbx (by simp)).trans ((hk4' .rbx (by simp)).trans hrbx3)
  have hrbp5 : reg st5.data .rbp = BitVec.ofNat 64 0 :=
    (hk5' .rbp (by simp)).trans ((hk4' .rbp (by simp)).trans hrbp3)
  have hrsp5 : reg st5.data .rsp = X.fb + 8#64 :=
    (hk5' .rsp (by simp)).trans ((hk4' .rsp (by simp)).trans hrsp3')
  have hPW5 : ∀ {o n v : Nat}, 264 ≤ o → o + n ≤ poolBytes → WordAt M2 (X.pool + BitVec.ofNat 64 o) n v →
      WordAt M5 (X.pool + BitVec.ofNat 64 o) n v := fun {o n v} h1' h2' hw' ↦ hw'.of_agree fun j hj ↦ by
    rw [add_off]
    exact hd5p _ (by omega) (.inr (by omega))
  have hgpcM5 : NoPanic M5 := hJ2.noPanic.of_agree fun i hi ↦
    hd5o _ fun hp' ↦ hGnp i hi (.inl hp')
  -- The locks' release (127).
  let env5 : Env := { Env.ofMachine st5.data [(X.pool, poolBytes), (addrOf globalPanicCountLabel, 8)] with
    roRegions := [1] }
  have h12 : Apart X.pool poolBytes (addrOf globalPanicCountLabel) 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hGnp i hi (.inl hin)
  have hwf5 : env5.WFRo := by
    refine Env.wf_of_ro (env := env5) ⟨⟨fun i hi ↦ hk25 _ (hJ2.mapped i hi), hJ2.nw⟩, ⟨hgpcM5.1, hgnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne e1 e2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp e1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp e2).1
    have hr0 : r = 0 := by simp only [env5, List.mem_singleton] at hr; omega
    subst hr0
    obtain rfl : r' = 1 := by omega
    cases e1; cases e2
    exact h12
  have hLg : env5.load 1 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt M5 (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
                  rw [BitVec.add_zero]; exact hgpcM5)
  have hL544 : env5.load 0 544 4 = BitVec.ofNat 64 0 := eval_load (hPW5 (by decide) (by decide) hJ2.panicFutex)
  have hL548 : env5.load 0 548 1 = BitVec.ofNat 64 0 := eval_load (hPW5 (by decide) (by decide) hJ2.panicPoison)
  have hL536 : env5.load 0 536 4 = BitVec.ofNat 64 1 := eval_load (hPW5 (by decide) (by decide) hJ2.lock)
  have hL552 : env5.load 0 552 8 = BitVec.ofNat 64 0 := eval_load (hPW5 (by decide) (by decide) hJ2.payload)
  have hm5' : Match env5 unlockS st5.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩
      ⟨by show reg st5.data .r14 = X.pool + BitVec.ofInt 64 0; rw [hr14_5, Trace.add_ofInt_zero],
        by show reg st5.data .rbx = X.pool + BitVec.ofInt 64 536; exact hrbx5, trivial⟩
      ⟨rfl, trivial⟩ trivial trivial
  have c_g : gpcU.eval env5 = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env5.load 1 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env5.load 1 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLg]; decide
  have c_pp : ppU.eval env5 = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env5.load 0 548 1))
      (UnOp.apply (.zext .W8) .W32 (env5.load 0 548 1))) (BitVec.ofNat 64 0)) = false
    rw [hL548]; decide
  have c_pl : plU.eval env5 = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env5.load 0 544 4) = true
    rw [hL544]; decide
  have c_l2 : l2U.eval env5 = false := by
    show CmpOp.apply .eq .W32 (env5.load 0 536 4) (BitVec.ofNat 64 2) = false
    rw [hL536]; decide
  have c_np : npU.eval env5 = true := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env5.load 0 552 8) (env5.load 0 552 8))
      (BitVec.ofNat 64 0) = true
    rw [hL552]; decide
  have c_wp : wpU.eval env5 = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st5.data .rbp) (reg st5.data .rbp))
      (BitVec.ofNat 64 0)) = false
    rw [hrbp5]; decide
  refine walk_cases hp wUnlock hwf5
    (fun lf hlf ↦ retOk_of_isAt (unlockLeaves _ wUnlock lf hlf).1) hpc5 hm5' fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  rcases (unlockLeaves _ wUnlock lf hlf).2 with ⟨hst6, hmem6, hwi6, hk6⟩ | ⟨c, hc, hcin⟩
  swap
  · have hev := mem_of_allOf hcs6 hcin
    simp only [unlockBad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c_g] at hev; cases hev
    · rw [c_pp] at hev; cases hev
    · rw [c_pl] at hev; cases hev
    · rw [c_l2] at hev; cases hev
    · rw [c_np] at hev; cases hev
    · rw [c_wp] at hev; cases hev
  rw [hst6] at hpc6
  -- At `IN_TASK`'s clear (351).
  set M6 := st6.data.dmem with hM6
  have hb0 : env5.regions[0]? = some (X.pool, poolBytes) := rfl
  have hd6o : ∀ q, ¬ InRange X.pool poolBytes q → M6.get? q = M5.get? q := fun q hq ↦
    get?_of_unwritten hm6 hwf5 hwi6 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hq hin
  have hd6p : ∀ i < poolBytes, ¬ JoinOff i →
      M6.get? (X.pool + BitVec.ofNat 64 i) = M5.get? (X.pool + BitVec.ofNat 64 i) := fun i hi hj ↦ by
    unfold JoinOff at hj
    exact region_byte hm6 hb0 hi (by
      rw [hmem6]
      simp only [findWrite, true_and, show ¬ (536 ≤ i ∧ i < 536 + 4) by omega,
        show ¬ (544 ≤ i ∧ i < 544 + 4) by omega, show ¬ (552 ≤ i ∧ i < 552 + 8) by omega, ite_false])
  have hk26 : Kept M2 M6 := fun q hq ↦ hm6.kept_ro hwf5 q (hk25 q hq)
  have hw6 : ∀ {o n : Nat}, o + n ≤ poolBytes → wroteAt 0 o n (.lit 0) lf.S.mem = true →
      WordAt M6 (X.pool + BitVec.ofNat 64 o) n 0 := fun ho hw' ↦
    wordAt_of_bytesAt_n (x := BitVec.ofNat 64 0) (hm6.bytesAt_write hb0 ho (wroteAt_get hw'))
      (Nat.pow_pos (by decide))
  have h26o : ∀ q, ¬ InRange X.pool poolBytes q → M6.get? q = M2.get? q := fun q hq ↦
    (hd6o q hq).trans (hd5o q hq)
  have hnpf : ∀ q, InRange X.fb 184 q → ¬ InRange X.pool poolBytes q := fun q hq hin ↦
    fb_not_reads h hS hq (.inl (.inl hin))
  have harr6 : ∀ q, InRange X.wp (workerBytes * X.T) q → M6.get? q = X.m0.dmem.get? q := fun q hq ↦ by
    have hnp : ¬ InRange X.pool poolBytes q := fun hin ↦
      not_inRange_of_apart PP.workers hpnw (ProverX64V3Clmul.Runtime.PoolAt.array hpa0).2 hq hin
    have hm' := RX.Pre.mapped_at (ProverX64V3Clmul.Runtime.PoolAt.array hpa0).1 hq
    rw [h26o q hnp, hkDr q (.inl (.inr (.inl hq))) hm' fun hc ↦ hnp (counter_pool hc),
      hlo q (.inl (hnS q (.inl (.inr (.inl hq)))))]
    exact hA.arr q hq
  have hrsp6 : rspOf st6.data = X.fb + 8#64 := by
    show reg st6.data .rsp = _
    rw [reg_of_keepsAll (fun r v h ↦ hm6.regs r v h) hk6 (List.mem_singleton_self _)]
    exact hrsp5
  refine .done _ (.inl ⟨σ', lines', hpc6, hrsp6, hm6.df.trans (hm5.df.trans (hm4.df.trans hdf3)), ?_, ?_, ?_, ?_,
    harr6, fun q hq ↦ ?_⟩)
  · refine inv2.writes h hk26 fun q hq ↦ h26o q fun hin ↦ hq (.inr (.inr (.inr ⟨hT, .inl hin⟩)))
  · exact hA.frame.of_agree fun q hq ↦ (h26o q (hnpf q (frameBytes_fb hFnw hq))).trans ((hkDf q hq).trans (hfr1 q hq))
  · refine fun j hj ↦ bytesAt_fb (fun i hi ↦ ?_) hA.itSlot j hj
    have hi8 : i < 8 := by simpa using hi
    have hq : InRange X.fb 184 (X.fb + BitVec.ofNat 64 (24 + i)) := inRange_add_lt (by omega)
    have hle : X.fb.toNat + 8 ≤ (X.fb + BitVec.ofNat 64 (24 + i)).toNat := by rw [toNat_add (by omega)]; omega
    exact (h26o _ (hnpf _ hq)).trans ((hkDb _ hq hle).trans (hlo _ (.inr hle)))
  · refine PoolAt.of_join hpa0 (fun q hq ↦ hk26 q (hsv3.2 q (hk1 q (hk0 q hq)))) (fun i hi hpub hjoin ↦ ?_)
      (fun q hq ↦ harr6 q hq) (fun q hq ↦ ?_) (hw6 (by decide) (by rw [hmem6]; decide))
      (hw6 (by decide) (by rw [hmem6]; decide)) (hw6 (by decide) (by rw [hmem6]; decide))
    · unfold PubOff at hpub
      unfold JoinOff at hjoin
      rw [hd6p i hi (by unfold JoinOff; omega), hd5p i hi (by omega),
        hkDr _ (hPm i hi) ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa0).1 i hi) (not_counter hpnw hi (by omega)),
        hlo _ (.inl (hnS _ (hPm i hi)))]
      exact hA.pool i hi (by unfold PubOff; omega)
    · have hr : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q := by
        rcases hq with hq | hq | hq
        · exact .inr (.inl hq)
        · exact .inr (.inr (.inl hq))
        · exact .inr (.inr (.inr (.inr hq)))
      have hnp : ¬ PoolMem X.pool X.wp X.T X.m0.dmem q := fun hp' ↦ PP.not_statics hp' hq
      have hm' : (X.m0.dmem.get? q).isSome := by
        rcases hq with hq | hq | hq
        · exact RX.Pre.mapped_at (ProverX64V3Clmul.Runtime.TopologyAt.mapped h.ready.1) hq
        · exact RX.Pre.mapped_at (ProverX64V3Clmul.Runtime.PoolAt.staticMapped hpa0) hq
        · exact RX.Pre.mapped_at (ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa0).1 hq
      rw [h26o q fun hin ↦ hnp (.inl hin), hkDr q hr hm' fun hc ↦ hnp (.inl (counter_pool hc))]
      exact inv1.reads h hr hnp hm'
  · exact (h26o q fun hin ↦ (h.reads (.inl (.inl hin))).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩).trans
      (hwin2 q hq)

/-- **The pool's path**: from `POOL`'s test (68) with two tasks and two threads, the lock, the wake loop,
`drain` and the join, to `IN_TASK`'s clear (351), or a stop. -/
theorem pool_path (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) (hN : 2 ≤ ntask X.cap)
    {Smc Sw : Nat} (hrepl : ReplSpec Smc) (hd : DrainSpecRaceFree rt (replStack Smc) X.cell X.sc.off)
    (hSd : replStack Smc + drainFrame + 176 ≤ X.S) (hwake : FutexWakeSpec Sw) (hSw : Sw + 176 ≤ X.S)
    {σ1 : RtState} {st : MachineState} (hA : AtGo 68 k rt X σ1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ' lc, AtDone k rt X σ' lc st') ∨ AtStop st') st :=
  Eventually.bind (pool_lock hp h hS hT hA) fun _ ⟨h1, h15⟩ ↦
    Eventually.bind (pool_wake hp h hS hT hSw hwake h1 h15) fun _ h2 ↦
      pool_drain hp h hS hT hN hrepl hd hSd h2

end

end ProverX64V3Clmul.Ntt.ReplicateFn
