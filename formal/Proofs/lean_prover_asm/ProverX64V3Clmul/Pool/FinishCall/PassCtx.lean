module

public import ProverX64V3Clmul.Pool.FinishCall.SiteG
public import ProverX64V3Clmul.Pool.FinishCall.PassLock

/-!
# What a dispatch of `segments::run` needs of the runtime, the pool and its thread (x86-64)

`SiteG.PassCtx`: what a dispatch uses of the memory `F.d` where its site starts. `FinPre.ctx` (`FinCtx`) gives it at `finish`'s `L567`;
`PassCtx.move` carries it to a later memory, the site `F.move` (the runtime's state, the scratches' lines, the memory there), so that all
sites dispatch by the same lemmas.

`SiteG.Near`: a memory of a pass before its claims run, against `F.d`: it differs only on `run`'s stack and frame, `IN_TASK` and, with two threads or
more, the `Pool`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (Scratches)

public section

/-- A mapped byte that the runtime does not own, in no scratch, is none of the runtime's memory. -/
theorem notRt_of_free {σ : RtState} {T : Nat} {sc : Scratches} {d : DataMem} {q : BitVec 64} {rs : List (BitVec 64 × Nat)}
    (hm : (d.get? q).isSome) (ho : ¬ σ.own q) (hr : ¬ ProverAsm.Statement.Commit.X64.InRegions (sc.regions T ++ rs) q) : ¬ RtMem σ T sc.lines d q := by
  rintro (h | h | ⟨i, hi, h⟩)
  · exact ho h
  · rw [Option.isNone_iff_eq_none.mp h] at hm
    exact absurd hm (by simp)
  · obtain ⟨r, hr', hin⟩ := inScratch_regions (sc := sc) hi (.inr h)
    exact hr ⟨r, List.mem_append_left _ hr', hin⟩

end

namespace SiteG

@[expose] public section

variable [Kraken.Labels] (F : SiteG)

/-- `run`'s frame and stack. -/
structure CtxStack : Prop where
  frame : FrameFit F.S F.R
  align : F.R.toNat % 16 = 0
  sd : F.Sd + drainFrame + 232 ≤ F.S
  low : ∀ q, FinishCall.stk F.R F.S q → scratchRet F.m0 F.S0 q

/-- **What a pass's dispatch needs** of the memory where the pass starts: the pool's precondition for a function that gives no region (`ex`, for some
vtable off the runtime's memory; `EntryOk.vtable` gives it for a job's), the thread's words, `IN_TASK`'s byte, and the statics, `WORKER_ID` and the threads' own
words `Still`. At `finish` all of it follows from `FinPre` (`FinPre.ctx`). -/
structure PassCtx (rt : Runtime) : Prop where
  stack : F.CtxStack
  rtp : RtPre rt F.S0 F.σ F.m0
  scr : TlsScratch F.σ F.T F.tbs F.off F.lines F.d ∧ ∀ q, ProverAsm.Statement.Commit.X64.InRegions (F.sc.regions F.T) q → ¬ scratchRet F.m0 F.S0 q
  ex : 2 ≤ F.T → ∃ vt, EntryOk rt F.S0 F.σ F.T F.p F.wp F.cell F.sc [] vt F.m0
  topo : TopologyAt F.T F.d
  cellW : WordAt F.d F.cell 8 0
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  poolNw : NoWrap (addrOf poolLabel) poolStaticBytes
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  tlt : F.T < 2 ^ 64
  itM : (F.d.get? F.it).isSome
  itOff : OffRt F.σ F.T F.tbs F.off F.lines F.it
  itStk : ¬ FinishCall.stk F.R F.S F.it
  stat : ∀ {q}, Statics q ∨ InRange F.cell 8 q → F.Still q
  ro : 2 ≤ F.T → ∀ {q}, ThreadRo q → F.Still q

/-- What a pass writes before its claims run: `run`'s stack and frame, `IN_TASK`, the `Pool`. -/
def NearW (q : BitVec 64) : Prop := stk F.R F.S q ∨ InRange F.it 1 q ∨ (2 ≤ F.T ∧ InRange F.p poolBytes q)

/-- **A memory of a pass before its claims run.** -/
structure Near (d : DataMem) : Prop where
  kept : Kept F.d d
  same : SameOutside F.d d F.NearW

/-- The bytes that the window up to `drain`'s call writes: the return slot, the generation, `Pool::entry`. -/
def WinW (q : BitVec 64) : Prop :=
  InRange (F.R - 8#64) 8 q ∨ InRange F.p 8 q ∨ InRange (F.p + BitVec.ofNat 64 256) 8 q

end

public section

variable [Kraken.Labels] {F : SiteG} {rt : Runtime} {d d' : DataMem}

/-! ## The runtime and the stack -/

theorem PassCtx.live (h : F.PassCtx rt) : LiveApart F.σ F.d := h.rtp.2.2.1

theorem PassCtx.tls (h : F.PassCtx rt) : TlsScratch F.σ F.T F.tbs F.off F.lines F.d := h.scr.1

/-- The frame and the stack below it: data memory, off the runtime. -/
theorem PassCtx.stk_off (h : F.PassCtx rt) {q : BitVec 64} (hq : stk F.R F.S q) :
    (F.d.get? q).isSome ∧ OffRt F.σ F.T F.tbs F.off F.lines q := by
  have hs := h.stack.low q hq
  refine ⟨BarFix.mapped h.rtp.1.2.2 hs, h.rtp.2.2.2.1 q hs, fun l hl i hi hin ↦ ?_, fun i hi hin ↦ ?_⟩
  · have e := BarFix.one hin
    exact h.rtp.2.2.2.2.2 l hl i hi (by rw [e]; exact hs)
  · exact h.scr.2 q (inScratch_regions (sc := F.sc) hi hin) hs

/-! ## The bytes -/

theorem Near.trans (h : F.Near d) (hk : Kept d d') (hs : SameOutside d d' F.NearW) : F.Near d' :=
  ⟨fun q hq ↦ hk q (h.kept q hq), fun q hq ↦ (hs q hq).trans (h.same q hq)⟩

theorem Still.not_near {q : BitVec 64} (h : F.Still q) : ¬ F.NearW q := fun hn ↦
  hn.elim h.stk fun hn ↦ hn.elim h.it fun hn ↦ (h.pool hn.1).1 ⟨hn.1, .inl hn.2⟩

theorem Near.still (N : F.Near d) {q : BitVec 64} (h : F.Still q) : d.get? q = F.d.get? q := N.same q h.not_near

/-- A word of `Still` bytes. -/
theorem Near.word (N : F.Near d) {a : BitVec 64} {n v : Nat} (hq : ∀ i < n, F.Still (a + BitVec.ofNat 64 i)) (hw : WordAt F.d a n v) :
    WordAt d a n v := hw.of_agree fun i hi ↦ N.still (hq i hi)

theorem PassCtx.poolPre (h : F.PassCtx rt) (hT : 2 ≤ F.T) : PoolPre F.p F.wp F.T F.it F.cell F.σ F.d := (h.ex hT).choose_spec.ready.1.2.1 hT

/-- What the pass writes before its claims is none of the runtime's memory, of its GOT slots or of a scratch, and is data memory at `L567`. -/
theorem PassCtx.near_off (h : F.PassCtx rt) {q : BitVec 64} (hq : F.NearW q) : (F.d.get? q).isSome ∧ OffRt F.σ F.T F.tbs F.off F.lines q := by
  rcases hq with hq | hq | ⟨hT, hq⟩
  · exact h.stk_off hq
  · have e : F.it = q := (BarFix.one hq).symm
    exact e ▸ ⟨h.itM, h.itOff⟩
  · obtain ⟨_, E⟩ := h.ex hT
    have hp : PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q := .inl (.inl ⟨hT, .inl hq⟩)
    obtain ⟨-, h2, h3, h4⟩ := E.shared.2.2.2.1 q hp
    exact ⟨E.poolBytes_mapped hT hp, h2, h3, fun i hi hin ↦ h4
      ⟨_, List.mem_append_left _ (inScratch_regions (sc := F.sc) hi hin).choose_spec.1, (inScratch_regions (sc := F.sc) hi hin).choose_spec.2⟩⟩

theorem PassCtx.rtAt (h : F.PassCtx rt) : RtAt rt F.σ F.d := ⟨h.rtp.2.1, h.rtp.2.2.1, h.rtp.2.2.2.2.1⟩

/-- **The runtime's state is kept.** -/
theorem Near.rtAt (h : F.PassCtx rt) (N : F.Near d) : RtAt rt F.σ d :=
  RtAt.of_same h.rtAt N.kept N.same (fun _ hq ↦ (h.near_off hq).2.1) fun l hl i hi hq ↦ (h.near_off hq).2.2.1 l hl i hi (BarFix.self _)

/-- **The workers' scratches are kept.** -/
theorem Near.tls (h : F.PassCtx rt) (N : F.Near d) : TlsScratch F.σ F.T F.tbs F.off F.lines d := fun i hi ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.tls i hi
  exact ⟨scratchAt_keep h1 (fun q hq ↦ N.same q fun hn ↦ (h.near_off hn).2.2.2 i hi (.inl hq))
      fun q hq ↦ N.kept q (live_mapped h.live (h2 (linePos hq)) hq), h2, h3, h4, h5, fun q hq ↦ ⟨N.kept q (h6 q hq).1, (h6 q hq).2⟩, h7⟩

theorem Near.topo (h : F.PassCtx rt) (N : F.Near d) : TopologyAt F.T d :=
  TopologyAt.of_agree h.topo fun _ hi ↦ N.still (h.stat (.inl (.inl (inRange_ofLt hi))))

theorem Near.rtMem (N : F.Near d) {q : BitVec 64} (hq : RtMem F.σ F.T F.lines d q) : RtMem F.σ F.T F.lines F.d q := by
  rcases hq with hq | hq | hq
  · exact .inl hq
  · refine .inr (.inl ?_)
    cases e : F.d.get? q with
    | none => rfl
    | some _ =>
      have := N.kept q (by rw [e]; rfl)
      rw [Option.isNone_iff_eq_none.mp hq] at this
      exact absurd this (by simp)
  · exact .inr (.inr hq)

/-- `T` is below `2 ^ 59`: with two threads or more the workers' array is a live block of `24 T` bytes, below `2 ^ 63`. -/
theorem PassCtx.T59 (h : F.PassCtx rt) : F.T < 2 ^ 59 := by
  rcases Nat.lt_or_ge F.T 2 with hT | hT
  · omega
  · have hl := (h.ex hT).choose_spec.ready.1.2.2.2.2.2.2.1 hT
    have := (h.live.2.2 _ hl.2.1).2.2.2.1
    unfold workerBytes at this
    omega


/-- A byte of the `Pool` or of its workers' array is none of the runtime's memory, of the stack's or of `IN_TASK`'s. -/
theorem PassCtx.pool_clean (h : F.PassCtx rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : PoolMem F.p F.wp F.T F.d q) :
    ¬ RtMem F.σ F.T F.lines F.d q ∧ ¬ stk F.R F.S q ∧ ¬ InRange F.it 1 q := by
  obtain ⟨_, E⟩ := h.ex hT
  obtain ⟨h1, h2, -, h4⟩ := E.shared.2.2.2.1 q (.inl (.inl hq))
  exact ⟨notRt_of_free (sc := F.sc) (E.poolBytes_mapped hT (.inl (.inl hq))) h2 h4, fun hs ↦ h1 (h.stack.low q hs),
    fun hi ↦ (h.poolPre hT).itApart (BarFix.one hi ▸ hq)⟩

/-! ## Places -/

theorem PassCtx.sitePlace (h : F.PassCtx rt) (hT : 2 ≤ F.T) : SitePlace F.S F.R F.p where
  frame := h.stack.frame
  pool q hq := by
    have hm : PoolMem F.p F.wp F.T F.d q := ⟨hT, .inl hq⟩
    exact ⟨(h.pool_clean hT hm).2.1, (h.poolPre hT).not_statics hm⟩
  stat q hq := (h.stat (.inl hq)).stk
  poolNw := h.poolNw
  panicNw := h.panicNw

/-- `drain`'s stack and the return slot are in `run`'s stack. -/
theorem PassCtx.drain_stk (h : F.PassCtx rt) {m : MachineData} (hrsp : rspOf m = F.R - 8#64) {q : BitVec 64}
    (hq : scratchRet m (F.Sd + drainFrame) q) : stk F.R F.S q := by
  have h1 := h.stack.sd
  refine wakeSt_stk h.stack.frame (Sw := F.Sd + drainFrame) (by omega) ?_
  unfold scratchRet at hq
  rwa [hrsp] at hq

/-- They are below the frame's first word. -/
theorem PassCtx.drain_below (h : F.PassCtx rt) {m : MachineData} (hrsp : rspOf m = F.R - 8#64) {q : BitVec 64}
    (hq : scratchRet m (F.Sd + drainFrame) q) : q.toNat < F.R.toNat := by
  have h1 := h.stack.sd
  have hlo := h.stack.frame.lo
  have hhi := h.stack.frame.hi
  have e := h.stack.frame.wakeSt_toNat (Sw := F.Sd + drainFrame) (by omega)
  unfold scratchRet at hq
  rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at hq
  omega

theorem PassCtx.frame_byte (h : F.PassCtx rt) {o : Nat} (ho : o < 2448) :
    (F.R + BitVec.ofNat 64 o).toNat = F.R.toNat + o ∧ stk F.R F.S (F.R + BitVec.ofNat 64 o) := by
  refine ⟨h.stack.frame.off_toNat ho, ?_⟩
  have := h.stack.frame.frame_stk (i := o + 8) (by omega)
  rwa [fr_add] at this

theorem PassCtx.pool_nw (h : F.PassCtx rt) (hT : 2 ≤ F.T) : NoWrap F.p poolBytes := (PoolAt.bytes (h.poolPre hT).pool).2

theorem PassCtx.arr_not_pool (h : F.PassCtx rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : InRange F.wp (workerBytes * F.T) q) : ¬ InRange F.p poolBytes q :=
  not_inRange_of_apart (h.poolPre hT).workers (h.pool_nw hT) (PoolAt.array (h.poolPre hT).pool).2 hq

omit [Kraken.Labels] in
/-- A `Pool` word at offsets that the window does not write. -/
theorem win_pool (hnw : NoWrap F.p poolBytes) (hret : ∀ q, InRange F.p poolBytes q → ¬ InRange (F.R - 8#64) 8 q) {i : Nat} (hi : i < poolBytes)
    (h8 : 8 ≤ i) (he : i < 256 ∨ 264 ≤ i) : ¬ F.WinW (F.p + BitVec.ofNat 64 i) := by
  have e : (F.p + BitVec.ofNat 64 i).toNat = F.p.toNat + i := toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)
  have e2 : (F.p + BitVec.ofNat 64 256).toNat = F.p.toNat + 256 := toNat_add_ofNat _ _ (by unfold NoWrap poolBytes at hnw; omega)
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi
  rintro (hq | hq | hq)
  · exact hret _ (inRange_ofLt (by unfold poolBytes; omega)) hq
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at hq
    omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e, e2] at hq
    omega

/-- A byte of the pool or of its threads is none of the runtime's memory, of the stack's or of `IN_TASK`'s. -/
theorem PassCtx.poolBytes_clean (h : F.PassCtx rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q) :
    ¬ RtMem F.σ F.T F.lines F.d q ∧ ¬ stk F.R F.S q := by
  obtain ⟨_, E⟩ := h.ex hT
  obtain ⟨h1, h2, -, h4⟩ := E.shared.2.2.2.1 q hq
  exact ⟨notRt_of_free (sc := F.sc) (E.poolBytes_mapped hT hq) h2 h4, fun hs ↦ h1 (h.stack.low q hs)⟩

/-- What the pool's threads may write at any time. -/
theorem lateFree_pool (h : F.PassCtx rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : LateFree F.σ F.wp F.T F.tbs q) :
    PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q ∧ (PoolMem F.p F.wp F.T F.d q ∨ LateMem F.σ F.T F.tbs q) := by
  rcases hq with (hq | ⟨i, h0, hi, hq⟩) | ⟨i, h0, hi, hq⟩
  · exact ⟨.inr (.inr ⟨hT, hq⟩), .inr (.inl hq)⟩
  · exact ⟨.inr (.inl ⟨i, hi, .inr hq⟩), .inr (.inr ⟨i, h0, hi, hq⟩)⟩
  · have hm : PoolMem F.p F.wp F.T F.d q := ⟨hT, .inr (.inl (inRange_sub hq (by
      have := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at this
      exact this) (by have := h.T59; unfold workerBytes; omega)))⟩
    exact ⟨.inl (.inl hm), .inl hm⟩

omit [Kraken.Labels] in
/-- An offset of the `Pool` in one of its words. -/
theorem pool_in (hnw : NoWrap F.p poolBytes) {o n i : Nat} (hi : i < poolBytes) (hon : o + n ≤ poolBytes) (hn : 0 < n) :
    InRange (F.p + BitVec.ofNat 64 o) n (F.p + BitVec.ofNat 64 i) ↔ o ≤ i ∧ i < o + n := by
  unfold NoWrap poolBytes at *
  have e1 : (F.p + BitVec.ofNat 64 i).toNat = F.p.toNat + i := toNat_add_ofNat _ _ (by omega)
  have e2 : (F.p + BitVec.ofNat 64 o).toNat = F.p.toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1, e2]
  omega


/-! ## A later memory -/

section
variable {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {d1 : DataMem}

/-- **A `Still` byte is `Still` later.** -/
theorem Still.move {q : BitVec 64} (hq : F.Still q) (hr : RtReach F.T F.p F.wp F.σ F.lines F.d σ1 l1 d1) : (F.move σ1 l1 d1).Still q where
  m := hr.kept q hq.notRt hq.m
  off := ⟨fun ho ↦ hq.notRt (hr.own q ho), hq.off.2.1, fun i hi hin ↦ hin.elim (fun h ↦ hq.off.2.2 i hi (.inl h)) fun h ↦ hq.notRt (hr.newLines i hi q h)⟩
  stk := hq.stk
  it := hq.it
  pool hT := ⟨fun hm ↦ (poolMem_since (sc := F.sc) (m := F.m0) hT (hr.pool hT).1 hm).elim (hq.pool hT).1 fun h ↦ (hq.pool hT).2 (.inl h),
    fun hl ↦ (hq.pool hT).2 (lateMem_same hr.threads hl)⟩

/-- **`PassCtx` at a later memory**: the runtime and the pool since (`RtReach`), the runtime's state and the scratches there, and the statics,
`WORKER_ID` and the threads' own words as before. -/
theorem PassCtx.move (h : F.PassCtx rt) (hr : RtReach F.T F.p F.wp F.σ F.lines F.d σ1 l1 d1) (hrt : RtAt rt σ1 d1)
    (htls : TlsScratch σ1 F.T F.tbs F.off l1 d1)
    (hs : ∀ q, Statics q ∨ InRange F.cell 8 q ∨ (2 ≤ F.T ∧ ThreadRo q) → d1.get? q = F.d.get? q) : (F.move σ1 l1 d1).PassCtx rt := by
  have hlow : ∀ q, scratchRet F.m0 F.S0 q → ¬ RtMem F.σ F.T F.lines F.d q := fun q hq ↦ by
    rintro (h' | h' | ⟨i, hi, h'⟩)
    · exact h.rtp.2.2.2.1 q hq h'
    · have := BarFix.mapped h.rtp.1.2.2 hq
      rw [Option.isNone_iff_eq_none.mp h'] at this
      exact absurd this (by simp)
    · exact h.scr.2 q (inScratch_regions (sc := F.sc) hi (.inr h')) hq
  have hit : ¬ RtMem F.σ F.T F.lines F.d F.it := offRt_not_rtMem h.itOff h.itM
  have hrtp : RtPre rt F.S0 σ1 { F.m0 with dmem := d1 } := by
    refine ⟨⟨h.rtp.1.1, h.rtp.1.2.1, fun i hi ↦ ?_⟩, hrt.1, hrt.2.1, fun q hq ho ↦ hlow q hq (hr.own q ho), hrt.2.2, h.rtp.2.2.2.2.2⟩
    have hin : scratchRet F.m0 F.S0 (rspOf F.m0 - BitVec.ofNat 64 F.S0 + BitVec.ofNat 64 i) := inRange_ofLt hi
    exact hr.kept _ (hlow _ hin) (h.rtp.1.2.2 i hi)
  have hscr : ∀ q, ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions { F.sc with lines := l1 } F.T) q → ¬ scratchRet F.m0 F.S0 q := by
    rintro q ⟨r, hr', hin⟩ hsr
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact h.scr.2 q (inScratch_regions (sc := F.sc) hi (.inl hin)) hsr
    · rw [List.mem_singleton.1 hr'] at hin
      exact hlow q hsr (hr.newLines i hi q hin)
  have hent : 2 ≤ F.T → ∃ vt, EntryOk rt F.S0 σ1 F.T F.p F.wp F.cell { F.sc with lines := l1 } [] vt { F.m0 with dmem := d1 } := fun hT ↦ by
    obtain ⟨vt, E⟩ := h.ex hT
    have hready : ProverAsm.Statement.Commit.X64.PoolReady σ1 F.T F.p F.wp F.cell { F.sc with lines := l1 } d1 :=
      poolReady_of_since E (fun hT ↦ (hr.pool hT).1) hr.threads (fun b hb hn _ ↦ hr.keep b hb hn) htls (fun hT ↦ (hr.pool hT).2) fun q hq _ ↦ hs q (by
        rcases hq with hq | hq | hq | hq
        · exact .inl (.inl hq)
        · exact .inl (.inr (.inl hq))
        · exact .inr (.inl hq)
        · exact .inl (.inr (.inr hq)))
    refine ⟨vt, E.later hT (hr.pool hT).1 (fun b hb hn _ ↦ hr.keep b hb hn) (fun q hq ↦ hs q (.inr (.inr ⟨hT, hq⟩))) hrtp hready (fun _ hq ↦ hq) hscr
      (fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil) (fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil) fun q hq ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := E.vt q hq
    have hn := notRt_of_free (sc := F.sc) h1 h2 h4
    refine ⟨hr.kept q hn h1, fun ho ↦ hn (hr.own q ho), h3, ?_⟩
    rintro ⟨r, hr', hin⟩
    rw [List.append_nil] at hr'
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact h4 ⟨_, List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩), hin⟩
    · rw [List.mem_singleton.1 hr'] at hin
      exact hn (hr.newLines i hi q hin)
  exact
  { stack := ⟨h.stack.frame, h.stack.align, h.stack.sd, h.stack.low⟩
    rtp := hrtp
    scr := ⟨htls, hscr⟩
    ex := hent
    topo := TopologyAt.of_agree h.topo fun _ hi ↦ hs _ (.inl (.inl (inRange_ofLt hi)))
    cellW := h.cellW.of_agree fun _ hi ↦ hs _ (.inr (.inl (inRange_ofLt hi)))
    topoNw := h.topoNw
    poolNw := h.poolNw
    panicNw := h.panicNw
    tlt := h.tlt
    itM := hr.kept _ hit h.itM
    itOff := ⟨fun ho ↦ hit (hr.own _ ho), h.itOff.2.1, fun i hi hin ↦ hin.elim (fun h' ↦ h.itOff.2.2 i hi (.inl h')) fun h' ↦ hit (hr.newLines i hi _ h')⟩
    itStk := h.itStk
    stat := fun hq ↦ (h.stat hq).move hr
    ro := fun hT _ hq ↦ (h.ro hT hq).move hr }

end

end

end SiteG

end ProverX64V3Clmul.Pool.FinishCall
