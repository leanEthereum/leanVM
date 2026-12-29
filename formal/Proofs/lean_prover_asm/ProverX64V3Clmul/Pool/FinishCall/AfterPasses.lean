module

public import ProverX64V3Clmul.Pool.FinishCall.Passes
public import ProverX64V3Clmul.Pool.FinishCall.ToCall

/-!
# Memory after `finish`'s two passes (x86-64)

What the passes' posts (`FixOut`, `CntOut`) keep of `L567`'s memory, at `L731`: a `Still` byte stays data memory, and
holds what it held unless a pass writes it by its own effect (`After.same`). So `L731`'s memory meets what the code from
there to `RowSet::append`'s call takes (`After.restPre`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (Tbl InLive not_own_of_live)

public section

namespace FinG

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ1 σ2 : RtState} {l1 l2 : Nat → BitVec 64 × Nat} {m1 m2 : DataMem}
  {b : BitVec 64}

/-- **What is known at `L731`**, memory `m2`, the runtime at `σ2`, the lines `l2`: what holds at `L567`, the runtime and the
pool since, the frame's words, and the `Still` bytes that no pass writes. -/
structure After (F : FinG) (rt : Runtime) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) : Prop where
  pre : F.FinPre rt
  reach : RtReach F.T F.p F.wp F.σ F.lines F.d σ2 l2 m2
  rt : RtAt rt σ2 m2
  tls : TlsScratch σ2 F.T F.tbs F.off l2 m2
  frame : FWords F.R F.d m2
  same : ∀ q, F.Still q → ¬ F.PassW q → m2.get? q = F.d.get? q

theorem FinPre.live (h : F.FinPre rt) : LiveApart F.σ F.d := (h.pool.entry .xor).rt.2.2.1

theorem FinPre.tls (h : F.FinPre rt) : TlsScratch F.σ F.T F.tbs F.off F.lines F.d := (h.pool.entry .xor).ready.1.2.2.2.1

/-- A `Still` byte is none that the passes' other writes may touch, in either pass. -/
theorem FixOut.not_fixG (h1 : F.FixOut rt σ1 l1 m1) {q : BitVec 64} (hq : F.Still q) :
    ¬ F.FixG F.σ F.lines F.d q ∧ ¬ F.FixG σ1 l1 m1 q :=
  ⟨hq.not_fixG id (fun _ ↦ .inl) id, hq.not_fixG h1.reach.rtMem
    (fun hT hm ↦ (poolMem_since (sc := F.sc) (m := F.m0) hT (h1.reach.pool hT).1 hm).imp_right .inl)
    (lateMem_same h1.reach.threads)⟩

/-- **`L731` after both passes.** -/
theorem After.of_passes (h : F.FinPre rt) (h1 : F.FixOut rt σ1 l1 m1) (h2 : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) :
    F.After rt σ2 l2 m2 where
  pre := h
  reach := h1.reach.trans h2.reach h.live h.tls
  rt := h2.rt
  tls := h2.tls
  frame := h1.frame.trans h2.frame
  same q hq hp := by
    obtain ⟨g0, g1⟩ := h1.not_fixG hq
    exact (h2.same q (not_or.mpr ⟨g1, fun ⟨j, hj, hs⟩ ↦ hp (.inr ⟨j, hj, hs⟩)⟩)).trans
      ((h1.bytes q g0).2 fun k hk hs ↦ hp (.inl ⟨k, hk, hs⟩))

section
variable (A : F.After rt σ2 l2 m2)
include A

/-- A byte off the runtime's memory stays data memory. -/
theorem After.mapped {q : BitVec 64} (hr : ¬ RtMem F.σ F.T F.lines F.d q) : (m2.get? q).isSome :=
  A.reach.kept q hr (mapped_of_not_rtMem hr)

/-- A word of `Still` bytes that no pass writes. -/
theorem After.word {a : BitVec 64} {n v : Nat}
    (hq : ∀ i < n, F.Still (a + BitVec.ofNat 64 i) ∧ ¬ F.PassW (a + BitVec.ofNat 64 i)) (hw : WordAt F.d a n v) :
    WordAt m2 a n v := hw.of_agree fun i hi ↦ A.same _ (hq i hi).1 (hq i hi).2

omit A in
/-- The frame and the stack below it: data memory, off the runtime. -/
theorem FinPre.stk_off (h : F.FinPre rt) {q : BitVec 64} (hq : stk F.R F.S q) :
    (F.d.get? q).isSome ∧ OffRt F.σ F.T F.tbs F.off F.lines q := by
  have E := h.pool.entry .xor
  have hs := h.stack.low q hq
  refine ⟨BarFix.mapped E.rt.1.2.2 hs, E.rt.2.2.2.1 q hs, fun l hl i hi hin ↦ ?_, fun i hi hin ↦ ?_⟩
  · have e := BarFix.one hin
    exact E.rt.2.2.2.2.2 l hl i hi (by rw [e]; exact hs)
  · exact E.scr q (inScratch_regions (sc := F.sc) hi hin) hs

omit A in
theorem FinPre.stk_old (h : F.FinPre rt) {q : BitVec 64} (hq : stk F.R F.S q) :
    ¬ RtMem F.σ F.T F.lines F.d q := offRt_not_rtMem (h.stk_off hq).2 (h.stk_off hq).1

/-! ## What the code from `L731` takes -/

omit A in
/-- A block of `steps` holds no byte of the runtime's memory. -/
theorem FinPre.steps_notRt (h : F.FinPre rt) {q : BitVec 64} (hq : InRegions (F.h0.block 200) q) :
    ¬ RtMem F.σ F.T F.lines F.d q := (h.steps.stepsOff q hq).1.notRt

/-- A byte of `L567`'s memory that is neither the runtime's nor in `steps`' block is no byte that a later block may be
made of. -/
theorem After.not_born {q : BitVec 64} (hr : ¬ RtMem F.σ F.T F.lines F.d q) (hs : ¬ InRegions (F.h0.block 200) q)
    {d1 : DataMem} (hk : Kept m2 d1) : ¬ ((F.C σ2 m2).at d1).Born q := by
  rintro (ho | hu | hb)
  · exact hr (A.reach.own q ho)
  · have := hk q (A.mapped hr)
    have hu' : (d1.get? q).isNone := hu
    rw [Option.isNone_iff_eq_none.mp hu'] at this
    exact absurd this (by simp)
  · exact hs hb

omit A in
theorem FinPre.stk_steps (h : F.FinPre rt) {q : BitVec 64} (hq : stk F.R F.S q) :
    ¬ InRegions (F.h0.block 200) q := fun hb ↦ (h.steps.stepsOff q hb).1.stk hq

/-- A `Firm` byte is none that the steps loop may change. -/
theorem After.not_chg {q : BitVec 64} (hq : F.Firm q) : ¬ (F.C σ2 m2).Chg q := by
  rintro (hb | hs | hw)
  · exact A.not_born hq.notRt hq.steps (fun _ h ↦ h) hb
  · exact hq.sv hs
  · exact hq.stk (wakeSt_stk A.pre.stack.frame le_rfl hw)

omit A in
theorem FinPre.out (h : F.FinPre rt) {q : BitVec 64} (hq : InRange F.base (584 * F.L) q) :
    F.Firm q ∧ ¬ F.PassW q :=
  h.bytes.reads q (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))

omit A in
theorem FinPre.out_in (h : F.FinPre rt) {j o i : Nat} (hj : j < F.L) (ho : o + i < 584) :
    InRange F.base (584 * F.L) (outA F.base j + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [outA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact inRange_add (by have := h.steps.outNw; omega) (by omega)

/-- A word of an output. -/
theorem After.outW {j o v : Nat} (hj : j < F.L) (ho : o + 8 ≤ 584)
    (hw : WordAt F.d (outA F.base j + BitVec.ofNat 64 o) 8 v) : WordAt m2 (outA F.base j + BitVec.ofNat 64 o) 8 v :=
  A.word (fun i hi ↦ have h := A.pre.out (A.pre.out_in hj (show o + i < 584 by omega)); ⟨h.1.toStill, h.2⟩) hw

theorem After.sfix : SFix rt (F.C σ2 m2) := by
  have h := A.pre
  have hS := h.stack
  have hP := h.steps
  have hF := hS.frame
  have hout : ∀ {q}, InRange F.base (584 * F.L) q → F.Firm q := fun hq ↦ (h.out hq).1
  exact
  { frame := hF
    sr := hS.sr
    sm := hS.sm
    lowOk := fun q hq ↦ A.not_born (h.stk_old hq) (h.stk_steps hq) (fun _ h ↦ h)
    got := fun l hl i hi hin ↦ (h.stk_off hin).2.2.1 l hl i hi (BarFix.self _)
    wSv := A.frame.word (o := 272) (by decide) hS.wSv
    wEnd := A.frame.word (o := 104) (by decide) hS.wEnd
    o64 := by have := hP.outNw; show 584 * F.L < 2 ^ 64; omega
    outNw := Nat.le_of_lt hP.outNw
    outOff := fun q hq ↦ ⟨A.not_chg (hout hq), (hout hq).stk⟩
    outLn := fun j hj ↦ A.outW (o := 568) hj (by decide) (hP.outLn j hj)
    outNl := fun j hj ↦ A.outW (o := 576) hj (by decide) (hP.outNl j hj)
    src := fun j hj ↦ ⟨hP.lnNw j hj, fun q hq ↦ ⟨A.not_chg (hP.lanes j hj q hq).1, (hP.lanes j hj q hq).1.stk⟩⟩
    svNw := hP.svNw
    svOff := fun q hq ↦ ⟨A.not_born (hP.svOff q hq).1.notRt (hP.svOff q hq).2.2 (fun _ h ↦ h), (hP.svOff q hq).1.stk⟩
    svGot := fun l hl i hi hin ↦ (hP.svOff _ hin).1.off.2.1 l hl i hi (BarFix.self _)
    B0len := hP.B0len
    rt0 := A.rt
    stkM := fun q hq ↦ A.mapped (h.stk_old hq)
    outM := fun i hi ↦ A.mapped (hout (inRange_add (by have := hP.outNw; omega) hi)).notRt
    srcM := fun j hj i hi ↦ A.mapped (hP.lanes j hj _ (inRange_add (by have := hP.lnNw j hj; unfold NoWrap at this; omega) hi)).1.notRt
    blk0 := fun b hb ↦
      have hl := A.reach.keep b (hP.blk b hb).1 (hP.blk b hb).2
      ⟨hl, (A.rt.2.1.2.2 b hl).1, (A.rt.2.1.2.2 b hl).2.1⟩ }

omit A in
/-- `IN_TASK` is off the stack: it is among the regions of the function that dispatches. -/
theorem FinPre.it_stk (h : F.FinPre rt) : ¬ stk F.R F.S F.it := fun hs ↦
  ((h.pool.entry .xor).given F.it ⟨(F.it, 1), List.mem_cons_of_mem _ List.mem_cons_self, BarFix.self _⟩).1
    (h.stack.low _ hs)

omit A in
theorem FinPre.it_notRt (h : F.FinPre rt) : ¬ RtMem F.σ F.T F.lines F.d F.it :=
  offRt_not_rtMem h.pool.itOff h.pool.itM

omit A in
theorem FinPre.it_steps (h : F.FinPre rt) : ¬ InRegions (F.h0.block 200) F.it := fun hb ↦
  (h.steps.stepsOff _ hb).1.it (BarFix.self _)

/-- The stack is in no live block at `L731`: a new block is of the runtime's memory. -/
theorem After.stk_live {q : BitVec 64} (hq : stk F.R F.S q) : ¬ InLive σ2 q := by
  rintro ⟨b, hb, hin⟩
  by_cases h0 : b ∈ F.σ.live
  · exact A.pre.stack.noLive q hq ⟨b, h0, hin⟩
  · exact A.pre.stk_old hq (A.reach.newLive b hb h0 q hin)

/-- **`L731`'s memory meets what the code from there to the call takes.** -/
theorem After.restPre : RestPre rt (F.C σ2 m2) F.it F.Sa F.rows := by
  have h := A.pre
  have hS := h.stack
  have hP := h.steps
  have svW : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt F.d (F.sv + BitVec.ofNat 64 o) 8 v →
      WordAt m2 (F.sv + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ A.word (fun i hi ↦ by
    have := hP.svOff (F.sv + BitVec.ofNat 64 o + BitVec.ofNat 64 i) (by
      rw [add_ofNat_add_ofNat]; exact inRange_add (by decide) (by omega))
    exact ⟨this.1, this.2.1⟩) hw
  refine ⟨A.sfix, ⟨A.frame.word (o := 16) (by decide) hS.wL, A.frame.word (o := 24) (by decide) hS.wBase,
      A.frame.word (o := 984) (by decide) hS.wMask, hS.L55, hS.sa⟩, ⟨?_, A.mapped h.it_notRt, h.pool.itOff.2.1⟩, ?_,
    ⟨?_, svW (o := 8) (by decide) hP.hdr.2.1, svW (o := 16) (by decide) hP.hdr.2.2.1, hP.hdr.2.2.2⟩, hP.cap63, ?_,
    hP.blen, A.frame.word (o := 992) (by decide) hS.wRows, hP.outNw, fun q hq ↦ A.stk_live hq⟩
  · rintro q (hq | hq | ⟨j, hj, hq⟩ | hq | hq) rfl
    · exact h.it_stk hq
    · exact (h.out hq).1.it (BarFix.self _)
    · exact (hP.lanes j hj _ hq).1.it (BarFix.self _)
    · exact (hP.svOff _ hq).1.it (BarFix.self _)
    · exact A.not_born h.it_notRt h.it_steps (fun _ h ↦ h) hq
  · unfold NoWrap
    have := F.it.isLt
    omega
  · have := svW (o := 0) (by decide) (by rw [BitVec.add_zero]; exact hP.hdr.1)
    rwa [BitVec.add_zero] at this
  · intro i hi
    have hi' : i < F.B0.length := hi
    have hcap : F.h0.cap ≠ 0 := fun h0 ↦ by
      have := hP.blen
      have : F.h0.cap.toNat = 0 := by rw [h0]; rfl
      omega
    have hq : InRegions (F.h0.block 200) (F.h0.ptr + BitVec.ofNat 64 i) := by
      refine ⟨(F.h0.ptr, 200 * F.h0.cap.toNat), ?_, ?_⟩
      · unfold VecHdr.block
        simp only [hcap, ↓reduceIte, List.mem_singleton]
      · have := hP.blen
        have := hP.cap63
        exact inRange_add (by omega) (by omega)
    exact (A.same _ (hP.stepsOff _ hq).1 (hP.stepsOff _ hq).2).trans (hP.bytes i hi)

end

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall
