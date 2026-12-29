module

public import ProverX64V3Clmul.Pool.FinishCall.AfterPasses
public import ProverX64V3Clmul.Runtime.EntryLater
public import ProverAsm.Runtime.FirstDispatch

/-!
# The pool at `RowSet::append`'s call in `finish` (x86-64)

`Here` is what is known at `RowSet::append`'s entry: `L731`'s memory (`After`), and what the code from there to the call
did (`CallMem`). This module shows that the bytes that `RowSet::append` reads are as after the passes
(`Here.firm2`) or as at `L567` (`Here.firm0`), that the runtime's and the workers' scratches' state holds there
(`Here.rtPre`, `Here.tls`), and that the pool is ready for each of its dispatches (`Here.entry`): with two threads or
more it asks `EntryOk`, which comes from the one at `L567` by `EntryOk.later`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (Tbl InLive not_own_of_live)

public section

namespace FinG

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ2 σ' : RtState} {l2 : Nat → BitVec 64 × Nat} {m2 d1 dS : DataMem}
  {hh : VecHdr} {pp : BitVec 64} {m1 : MachineData}

/-- **At `RowSet::append`'s entry** `m1`: `L731`'s memory `m2`, `IN_TASK` cleared (`d1`), the call site's memory `dS`, the
runtime at `σ'`, the parts at `pp`. -/
structure Here (F : FinG) (rt : Runtime) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 d1 dS : DataMem) (σ' : RtState)
    (hh : VecHdr) (pp : BitVec 64) (m1 : MachineData) : Prop where
  after : F.After rt σ2 l2 m2
  k1 : Kept m2 d1
  s1 : SameOutside m2 d1 (InRange F.it 1)
  z1 : WordAt d1 F.it 1 0
  cm : CallMem rt (F.C σ2 m2) F.rows pp d1 σ' hh dS m1

/-- A byte of `L567`'s memory that neither the runtime nor `steps`' block has. -/
@[expose] def Old (F : FinG) (q : BitVec 64) : Prop :=
  ¬ RtMem F.σ F.T F.lines F.d q ∧ ¬ InRegions (F.h0.block 200) q

theorem Firm.old {q : BitVec 64} (h : F.Firm q) : F.Old q := ⟨h.notRt, h.steps⟩

section
variable (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m1)
include H

theorem Here.pre : F.FinPre rt := H.after.pre

theorem Here.not_born {q : BitVec 64} (h : F.Old q) : ¬ ((F.C σ2 m2).at d1).Born q := H.after.not_born h.1 h.2 H.k1

theorem Here.fix : SFix rt ((F.C σ2 m2).at d1) := H.after.restPre.fixAt H.k1 H.s1

theorem Here.mapped {q : BitVec 64} (h : F.Old q) : (m1.dmem.get? q).isSome :=
  H.cm.kept q (H.cm.sm.kept q (H.not_born h) (H.k1 q (H.after.mapped h.1)))

/-- The return slot is the stack's. -/
theorem Here.ret_stk {q : BitVec 64} (h : InRange (F.R - 8#64) 8 q) : stk F.R F.S q :=
  wakeSt_stk H.pre.stack.frame le_rfl (wakeSt_of_ret H.pre.stack.frame le_rfl h)

/-- `RowSet::append`'s stack is `run`'s. -/
theorem Here.scr_stk {q : BitVec 64} (h : scratchRet m1 (F.Sap + 224) q) : stk F.R F.S q := by
  have e : rspOf m1 = F.R - 8#64 := H.cm.rsp
  unfold scratchRet at h
  rw [e] at h
  exact wakeSt_stk H.pre.stack.frame (by have := H.pre.stack.sap; omega) h

/-- A byte that `finish` writes neither for `steps`, nor on its stack, nor in `IN_TASK`, is as after the passes. -/
theorem Here.same {q : BitVec 64} (h : F.Old q) (hv : ¬ InRange F.sv 24 q) (hs : ¬ stk F.R F.S q) :
    m1.dmem.get? q = d1.get? q := by
  refine (H.cm.same q fun hr ↦ hs (H.ret_stk hr)).trans (H.cm.sm.same q ?_)
  rintro (hb | hb | hb)
  · exact H.not_born h hb
  · exact hv hb
  · exact hs (wakeSt_stk H.pre.stack.frame le_rfl hb)

theorem Here.same2 {q : BitVec 64} (h : F.Old q) (hv : ¬ InRange F.sv 24 q) (hs : ¬ stk F.R F.S q)
    (hi : ¬ InRange F.it 1 q) : m1.dmem.get? q = m2.get? q := (H.same h hv hs).trans (H.s1 q hi)

/-- **A `Firm` byte is as after the passes.** -/
theorem Here.firm2 {q : BitVec 64} (h : F.Firm q) : m1.dmem.get? q = m2.get? q := H.same2 h.old h.sv h.stk h.it

/-- **A `Firm` byte that no pass writes is as at `L567`.** -/
theorem Here.firm0 {q : BitVec 64} (h : F.Firm q ∧ ¬ F.PassW q) : m1.dmem.get? q = F.d.get? q :=
  (H.firm2 h.1).trans (H.after.same q h.1.toStill h.2)

theorem Here.word {a : BitVec 64} {n v : Nat} (h : ∀ i < n, F.Firm (a + BitVec.ofNat 64 i) ∧
    ¬ F.PassW (a + BitVec.ofNat 64 i)) (hw : WordAt F.d a n v) : WordAt m1.dmem a n v :=
  hw.of_agree fun i hi ↦ H.firm0 (h i hi)

theorem Here.not_own {q : BitVec 64} (h : F.Old q) : ¬ σ'.own q := fun ho ↦ H.not_born h (H.cm.sm.own q ho)

theorem Here.not_live {q : BitVec 64} (h : F.Old q) (hl : ¬ InLive F.σ q) : ¬ InLive σ' q := by
  rintro ⟨b, hb, hin⟩
  rcases H.cm.sm.liveIn b hb with h2 | hn
  · by_cases h0 : b ∈ F.σ.live
    · exact hl ⟨b, h0, hin⟩
    · exact h.1 (H.after.reach.newLive b h2 h0 q hin)
  · have := hn _ hin
    rw [addr_of_sub'] at this
    exact H.not_born h this

omit H in
/-- A block that is live at `L567`, no line and none of `steps`', is `Old`. -/
theorem FinPre.blk_old (h : F.FinPre rt) {b : BitVec 64 × Nat} (hb : b ∈ F.σ.live)
    (hn : ∀ i < F.T, b ≠ lineBlock (F.lines i)) (hs : b ∉ F.h0.block 200) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    F.Old q :=
  ⟨live_not_rtMem h.live h.tls hb hn hq, fun ⟨s, hs', hin⟩ ↦
    hs (live_eq h.live hb (h.steps.blk s hs').1 hq hin ▸ hs')⟩

/-- Such a block is still live. -/
theorem Here.blk_live {b : BitVec 64 × Nat} (hb : b ∈ F.σ.live) (hn : ∀ i < F.T, b ≠ lineBlock (F.lines i))
    (hs : b ∉ F.h0.block 200) : b ∈ σ'.live := H.cm.sm.live b (H.after.reach.keep b hb hn) hs

omit H in
/-- A mapped byte in no live block that is not the runtime's is `Old`. -/
theorem FinPre.free_old (h : F.FinPre rt) {q : BitVec 64} (hm : (F.d.get? q).isSome) (ho : ¬ F.σ.own q)
    (hl : ¬ InLive F.σ q) : F.Old q :=
  ⟨free_not_rtMem h.tls hm ho hl, fun ⟨s, hs, hin⟩ ↦ hl ⟨s, (h.steps.blk s hs).1, hin⟩⟩

/-- `RowSet::append`'s call into the runtime: its stack, the runtime's state. -/
theorem Here.rtPre : RtPre rt (F.Sap + 224) σ' m1 :=
  H.cm.sm.callPre H.fix H.cm.rsp H.cm.kept H.cm.same
    (show F.Sap + 224 ≤ F.S by have := H.pre.stack.sap; omega)

/-! ## The scratches -/

/-- A line after the passes is of the runtime's memory at `L567`. -/
theorem Here.line_rt {i : Nat} (hi : i < F.T) {q : BitVec 64} (h : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 q) :
    RtMem F.σ F.T F.lines F.d q := H.after.reach.newLines i hi q h

theorem Here.line_not_steps {i : Nat} (hi : i < F.T) (hp : 0 < (l2 i).2) : lineBlock (l2 i) ∉ F.h0.block 200 := fun hm ↦ by
  have hq : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 (lineBlock (l2 i)).1 :=
    inRange_first (show 0 < lineBytes * (l2 i).2 from Nat.mul_pos (by decide) hp)
  exact H.pre.steps_notRt ⟨_, hm, hq⟩ (H.line_rt hi hq)

theorem Here.line_live {i : Nat} (hi : i < F.T) (hp : 0 < (l2 i).2) : lineBlock (l2 i) ∈ σ'.live :=
  H.cm.sm.live _ ((H.after.tls i hi).2.1 hp) (H.line_not_steps hi hp)

omit H in
theorem FinPre.cell_old (h : F.FinPre rt) {i : Nat} (hi : i < F.T) {q : BitVec 64}
    (hq : InRange (scratchCell (F.tbs i) F.off) scratchCellBytes q) : F.Old q := by
  obtain ⟨hsc, -, -, hown, -, -, hnl⟩ := h.tls i hi
  exact h.free_old (BarFix.mapped hsc.2.2.2.2.2.2.2.2.1 hq) (hown q hq).1 fun ⟨b, hb, hin⟩ ↦ hnl q (.inl hq) b hb hin

omit H in
theorem FinPre.cell_stk (h : F.FinPre rt) {i : Nat} (hi : i < F.T) {q : BitVec 64}
    (hq : InRange (scratchCell (F.tbs i) F.off) scratchCellBytes q) : ¬ stk F.R F.S q := fun hs ↦
  (h.stk_off hs).2.2.2 i hi (.inl hq)

/-- A worker's cell is as after the passes. -/
theorem Here.cell2 {i : Nat} (hi : i < F.T) {q : BitVec 64}
    (hq : InRange (scratchCell (F.tbs i) F.off) scratchCellBytes q) : m1.dmem.get? q = m2.get? q :=
  H.same2 (H.pre.cell_old hi hq) (fun hv ↦ (H.pre.steps.svOff q hv).1.off.2.2 i hi (.inl hq)) (H.pre.cell_stk hi hq)
    fun h1 ↦ H.pre.pool.itOff.2.2 i hi (.inl (BarFix.one h1 ▸ hq))

/-- **The workers' scratches at the call.** -/
theorem Here.tls : TlsScratch σ' F.T F.tbs F.off l2 m1.dmem := fun i hi ↦ by
  obtain ⟨hsc, -, hdis, hown, htl, hw, -⟩ := H.after.tls i hi
  obtain ⟨-, -, -, -, -, hw0, hnl0⟩ := H.pre.tls i hi
  have wOld : ∀ {q}, ThreadWord F.tbs i q → F.Old q := fun {q} hq ↦
    H.pre.free_old (hw0 q hq).1 (hw0 q hq).2.1 fun ⟨b, hb, hin⟩ ↦ hnl0 q (.inr hq) b hb hin
  refine ⟨scratchAt_keep hsc (fun q hq ↦ H.cell2 hi hq) fun q hq ↦ ?_, fun hp ↦ H.line_live hi hp, hdis, fun q hq ↦
    ⟨H.not_own (H.pre.cell_old hi hq), (hown q hq).2⟩, (congrFun H.cm.sm.threads.1 i).trans htl, fun q hq ↦
    ⟨H.mapped (wOld hq), H.not_own (wOld hq), (hw q hq).2.2⟩, fun q hq b hb hin ↦ ?_⟩
  · exact live_mapped H.rtPre.2.2.1 (H.line_live hi (linePos hq)) hq
  · refine H.not_live (hq.elim (H.pre.cell_old hi) wOld) ?_ ⟨b, hb, hin⟩
    exact fun ⟨b, hb, hin⟩ ↦ hnl0 q hq b hb hin

/-! ## The pool -/

omit H in
/-- **A byte that the pool's code uses at `L567`** is none that `finish` writes itself. -/
theorem FinPre.clean (h : F.FinPre rt) {q : BitVec 64} (hm : (F.d.get? q).isSome) (hs : ¬ scratchRet F.m0 F.S0 q)
    (ho : ¬ F.σ.own q) (hl : ¬ ProverAsm.Statement.Commit.X64.InRegions (F.sc.regions F.T) q)
    (hr : ¬ ProverAsm.Statement.Commit.X64.InRegions F.rs0 q) :
    F.Old q ∧ ¬ InRange F.sv 24 q ∧ ¬ stk F.R F.S q ∧ ¬ InRange F.it 1 q := by
  refine ⟨⟨?_, fun ⟨s, hs', hin⟩ ↦ hr ⟨s, ?_, hin⟩⟩, fun h' ↦ hr ⟨_, List.mem_cons_self, h'⟩,
    fun h' ↦ hs (h.stack.low q h'), fun h' ↦ hr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h'⟩⟩
  · rintro (h' | h' | ⟨i, hi, h'⟩)
    · exact ho h'
    · rw [Option.isNone_iff_eq_none.mp h'] at hm
      exact absurd hm (by simp)
    · exact hl (inScratch_regions (sc := F.sc) hi (.inr h'))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hs')))

omit H in
theorem FinPre.pool_clean (h : F.FinPre rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : PoolMem F.p F.wp F.T F.d q) :
    F.Old q ∧ ¬ InRange F.sv 24 q ∧ ¬ stk F.R F.S q ∧ ¬ InRange F.it 1 q := by
  have E := h.pool.entry .xor
  obtain ⟨h1, h2, -, h4⟩ := E.shared.2.2.2.1 q (.inl (.inl hq))
  exact h.clean (E.poolBytes_mapped hT (.inl (.inl hq))) h1 h2 (fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hin⟩)
    fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hin⟩

/-- **The words that only the threads read are as at `L567`.** -/
theorem Here.ro (hT : 2 ≤ F.T) {q : BitVec 64} (hq : ThreadRo q) : m1.dmem.get? q = F.d.get? q := by
  have E := H.pre.pool.entry .xor
  obtain ⟨h1, h2, h3, h4, h5⟩ := E.shared.2.2.2.2.1 hT q hq
  have hm := (E.shared.2.2.2.2.2 hT).1 q (.inr hq)
  obtain ⟨c1, c2, c3, c4⟩ := H.pre.clean hm h1 h2 h4 fun ⟨r, hr, hin⟩ ↦ absurd (h5 r hr hin) List.not_mem_nil
  refine (H.same2 c1 c2 c3 c4).trans (H.after.same q ⟨hm, ⟨h2, h3, fun i hi hin ↦ h4 (inScratch_regions (sc := F.sc) hi hin)⟩,
    c3, c4, fun hT ↦ (E.ready.2.2.2 hT).2.2 q hq⟩ (H.pre.pool.roPass hT q hq))

/-- **From `L567` to the call**, for the pool. -/
theorem Here.since (hT : 2 ≤ F.T) : CallSince F.T F.p F.wp F.rs0 F.σ F.lines F.d σ' l2 m1.dmem := by
  have born : ∀ {q}, ((F.C σ2 m2).at d1).Born q → Loose σ2 F.T l2 F.rs0 m2 q := by
    rintro q (h | h | ⟨r, hr, h⟩)
    · exact .inl (.inl h)
    · refine .inl (.inr (.inl ?_))
      cases e : m2.get? q with
      | none => rfl
      | some _ =>
        have := H.k1 q (by rw [e]; rfl)
        have h' : (d1.get? q).isNone := h
        rw [Option.isNone_iff_eq_none.mp h'] at this
        exact absurd this (by simp)
    · exact .inr ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))), h⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hanw, -, -⟩ := ((H.pre.pool.entry .xor).ready.1.2.1 hT).pool
  refine (callSince_mono (H.after.reach.pool hT).1).trans (.of_agree (fun q hn hm ↦ ?_) (fun q hq ↦ born (H.cm.sm.own q hq))
    (fun w hw _ h ↦ .inl (.inr (.inr ⟨w, hw, h⟩))) H.cm.sm.threads hanw fun q hq ↦ ?_)
  · exact H.cm.kept q (H.cm.sm.kept q (fun hb ↦ hn (born hb)) (H.k1 q hm))
  · have hq' : PoolMem F.p F.wp F.T F.d q := ⟨hT, hq.elim (fun h ↦ .inl (BarFix.sub h (show poolWorkers + 8 ≤ poolBytes by
      decide) (by decide))) (fun h ↦ .inr (.inl h))⟩
    obtain ⟨c1, c2, c3, c4⟩ := H.pre.pool_clean hT hq'
    exact H.same2 c1 c2 c3 c4

theorem Here.idle (hT : 2 ≤ F.T) : PoolIdle F.p F.wp F.T m1.dmem :=
  (H.after.reach.pool hT).2.of_agree fun i hi ↦ by
    obtain ⟨c1, c2, c3, c4⟩ := H.pre.pool_clean hT ⟨hT, .inl (inRange_ofLt hi)⟩
    exact H.same2 c1 c2 c3 c4

theorem Here.threads : SameThreads F.σ σ' := H.after.reach.threads.trans H.cm.sm.threads

omit H in
theorem FinPre.stat (h : F.FinPre rt) {q : BitVec 64} (hq : Statics q ∨ InRange F.cell 8 q) :
    F.Firm q ∧ ¬ F.PassW q :=
  h.bytes.reads q (.inr (.inr (.inr (.inr (hq.imp_right .inl)))))

/-- **The pool is ready at the call.** -/
theorem Here.ready : ProverAsm.Statement.Commit.X64.PoolReady σ' F.T F.p F.wp F.cell { F.sc with lines := l2 } m1.dmem :=
  poolReady_of_since (H.pre.pool.entry .xor) (fun hT ↦ H.since hT) H.threads
    (fun b hb hn hr ↦ H.blk_live hb hn fun hs ↦ hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_left _ hs))))) H.tls (fun hT ↦ H.idle hT) fun q hq _ ↦ H.firm0 (H.pre.stat (by
        rcases hq with hq | hq | hq | hq
        · exact .inl (.inl hq)
        · exact .inl (.inr (.inl hq))
        · exact .inr hq
        · exact .inl (.inr (.inr hq))))

omit H in
theorem FinPre.vt_firm (h : F.FinPre rt) (tb : Tbl) {q : BitVec 64}
    (hq : InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) : F.Firm q ∧ ¬ F.PassW q :=
  h.bytes.reads q (.inr (.inr (.inl ⟨tb, hq⟩)))

/-- The parts' array is of the bytes that `finish` may have been handed out. -/
theorem Here.pp_born (hL : F.L ≠ 0) {q : BitVec 64} (hq : InRange pp (24 * F.L) q) : ((F.C σ2 m2).at d1).Born q := by
  have := (H.cm.parts hL).born _ hq
  rwa [addr_of_sub'] at this

omit H in
/-- A region of the callee's is one of the caller's, or the parts' array. -/
theorem mem_regs {r : BitVec 64 × Nat} (hr : r ∈ (F.callG m2 l2 σ' pp).regs) :
    r ∈ F.rs0 ∨ (F.L ≠ 0 ∧ r = (pp, 24 * F.L)) := by
  have hr' : r ∈ (F.rows, 192) :: (F.it, 1) :: (F.A.sfBlks ++ F.A.Bp pp F.L) := hr
  rcases List.mem_cons.1 hr' with rfl | hr
  · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
  have big : r ∈ F.A.sfBlks ++ F.A.Bs → r ∈ F.rs0 := fun hr ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
  rcases List.mem_append.1 hr with hr | hr
  · exact .inl (big (List.mem_append_left _ hr))
  · unfold ASrc.Bp at hr
    rcases List.mem_append.1 hr with hr | hr
    · by_cases hL : F.L = 0
      · simp [hL] at hr
      · simp only [hL, ↓reduceIte, List.mem_singleton] at hr
        exact .inr ⟨hL, hr⟩
    · exact .inl (big (List.mem_append_right _ hr))

omit H in
theorem regs_cases {q : BitVec 64} (h : ProverAsm.Statement.Commit.X64.InRegions (F.callG m2 l2 σ' pp).regs q) :
    ProverAsm.Statement.Commit.X64.InRegions F.rs0 q ∨ (F.L ≠ 0 ∧ InRange pp (24 * F.L) q) := by
  obtain ⟨r, hr, hin⟩ := h
  rcases mem_regs hr with hr | ⟨hL, rfl⟩
  · exact .inl ⟨r, hr, hin⟩
  · exact .inr ⟨hL, hin⟩

/-- **A byte of the callee's regions is one that the runtime could hand out at `L567`, or one of the caller's regions.** -/
theorem Here.regs_loose {q : BitVec 64} (hq : ProverAsm.Statement.Commit.X64.InRegions (F.callG m2 l2 σ' pp).regs q) :
    Loose F.σ F.T F.lines F.rs0 F.d q := by
  rcases regs_cases hq with hr | ⟨hL, hin⟩
  · exact .inr hr
  · rcases H.pp_born hL hin with hb | hb | ⟨s, hs, hb⟩
    · exact .inl (H.after.reach.own q hb)
    · refine .inl (Classical.byContradiction fun hn ↦ ?_)
      have := H.k1 q (H.after.mapped hn)
      have hb' : (d1.get? q).isNone := hb
      rw [Option.isNone_iff_eq_none.mp hb'] at this
      exact absurd this (by simp)
    · exact .inr ⟨s, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hs))),
        hb⟩

/-- **`EntryOk` at the call**, for the dispatch of each table: the regions that `RowSet::append` writes or gives back are
the caller's, or the parts' array, which is new. -/
theorem Here.entry (hT : 2 ≤ F.T) (tb : Tbl) : EntryOk rt (F.Sap + 224) σ' F.T F.p F.wp F.cell ⟨F.tbs, F.off, l2⟩
    (F.callG m2 l2 σ' pp).regs tb.vt m1 := by
  have h := H.pre
  have E := h.pool.entry tb
  refine E.later hT (H.since hT) (fun b hb hn hr ↦ H.blk_live hb hn fun hs ↦ hr (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hs))))) (fun q hq ↦ H.ro hT hq) H.rtPre H.ready
    (fun q hq ↦ h.stack.low q (H.scr_stk hq)) ?_ ?_ ?_ ?_
  · rintro q ⟨r, hr, hin⟩ hs
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h.cell_stk hi hin (H.scr_stk hs)
    · rw [List.mem_singleton.1 hr] at hin
      exact h.stk_old (H.scr_stk hs) (H.line_rt hi hin)
  · exact fun q hq ↦ H.regs_loose hq
  · intro q hq
    rcases regs_cases hq with hr | ⟨hL, hin⟩
    · exact ⟨fun hs ↦ (E.given q hr).1 (h.stack.low q (H.scr_stk hs)), (E.given q hr).2⟩
    · refine ⟨fun hs ↦ H.fix.lowOk q (H.scr_stk hs) (H.pp_born hL hin), fun l hl i hi hq1 ↦ ?_⟩
      have := H.rtPre.2.2.2.2.1.2.1 _ (H.cm.parts hL).live l hl i hi
      rw [BarFix.one hq1] at this
      exact this hin
  · intro q hq
    obtain ⟨f, -⟩ := h.vt_firm tb hq
    refine ⟨H.mapped f.old, H.not_own f.old, fun hs ↦ f.stk (H.scr_stk hs), ?_⟩
    rintro ⟨r, hr, hin⟩
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
      have hi := List.mem_range.1 hi
      rcases List.mem_cons.1 hr with rfl | hr
      · exact f.off.2.2 i hi (.inl hin)
      · rw [List.mem_singleton.1 hr] at hin
        exact f.notRt (H.line_rt hi hin)
    · rcases regs_cases ⟨r, hr, hin⟩ with ⟨r, hr, hin⟩ | ⟨hL, hin⟩
      · exact (E.vt q hq).2.2.2 ⟨r, List.mem_append_right _ hr, hin⟩
      · exact H.not_born f.old (H.pp_born hL hin)

end

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall
