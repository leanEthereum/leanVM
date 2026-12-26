module

public import ProverX64V3Clmul.Mle.EvalPar.Packed
public import ProverX64V3Clmul.Mle.FillTab.Mid

/-!
# `mle_eval_par`'s run between its entry and its return (x86-64)

From the entry `m0` to a later state `m`, the runtime at `σc` and the workers' scratches holding
`linesc`, the run keeps `Mid`, as `fill_eq_table`'s does (`FillTab.Mid`), with `mle_eval_par`'s frame
(`312` bytes from `fb m0`) and its result's `24` bytes at RDI:

- its effect a `Frame` from `m0` that writes the stack, the result, the dispatch's bytes (`Disp.W`)
  and the bytes the runtime owned or that were unmapped at `m0` (`Born`: what `low`, `high` and the
  slots are made of), and gives the runtime the dispatch's bytes and `Born`;
- the live blocks of `m0` of at least one byte live, but the scratches' lines;
- the scratches' lines in the memory the runtime could change at `m0` (`RtMem`);
- the dispatch's shared memory (`DispAt`), its workers' array as at `m0`;
- the frame's saved words (`Saves`).

The C library may unmap its own pages and what it is given, so a byte stays mapped where it is mapped, not
the runtime's and not shared at `m0` (`Mid.kept_at`, `Mid.kept_atW`).

`Base` is what the lemmas read of the entry: the runtime's precondition with `S` bytes of stack, at
least `stackNeed Sc`; the dispatch's shared memory, none of it on the stack; the result an `Area`.
`MleEvalParPre.base` gives it.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym.Cfg (RtPostFree freePre_live)
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area Born Gf gf_iff mleDisp DispParts)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono scratch_iff inRange_num)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of eq_add_of_inRange)

@[expose] public section

variable [Kraken.Labels]

/-- What the run may write: the stack, the result, the dispatch's bytes and `Born`. -/
def Wf (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat) (m0 : MachineData)
    (q : BitVec 64) : Prop :=
  scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q ∨ X.W lines m0.dmem q ∨ Born σ m0 q

/-- The frame's saved words: the return address as at `m0`, the six pushes. -/
structure Saves (m0 : MachineData) (d : DataMem) : Prop where
  ret : ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  push : ∀ j < 6, WordAt d (fb m0 + BitVec.ofNat 64 (256 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat

/-- **The run's state at `m`** from the entry `m0`, the runtime at `σc`, the scratches `linesc`. -/
structure Mid (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (m0 : MachineData) (σc : RtState) (linesc : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  frame : Frame rt σ σc (Wf S σ X lines m0) (Gf σ X lines m0) m0 m
  live : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σc.live
  newLines : ∀ i < X.T, ∀ q, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q →
    Gf σ X lines m0 q
  disp : DispAt X σc linesc m.dmem
  since : 2 ≤ X.T → CallSince X.T X.p X.wp [] σ lines m0.dmem σc linesc m.dmem
  saves : Saves m0 m.dmem
  hole : HoleKept m0 m

/-- **What the run's lemmas read of the entry.** -/
structure Base (rt : Runtime) (S Sc : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (m0 : MachineData) : Prop where
  rt : RtPre rt S σ m0
  hS : stackNeed Sc ≤ S
  disp : DispAt X σ lines m0.dmem
  stack : ∀ q, scratchRet m0 S q → ¬ X.Shared lines m0.dmem q
  out : Area S σ X lines m0 (reg m0 .rdi) 24
  /-- With two threads, the pool ready for the dispatch. -/
  there : 2 ≤ X.T → X.There σ lines m0.dmem

end

/-! ## The entry's geometry -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}

theorem Base.geo (h : Base rt S Sc σ X lines m0) :
    stackNeed Sc ≤ S ∧ S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧
      (fb m0).toNat = (rspOf m0).toNat - 304 ∧
      (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h.rt
  have hS := h.hS
  unfold stackNeed at hS
  exact ⟨h.hS, h1, h2, Calib.stackBelow_toNat (by omega), toNat_sub_of h1⟩

theorem Base.scratchRet_iff (h : Base rt S Sc σ X lines m0) {q : BitVec 64} :
    scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨-, h1, h2, -, h6⟩ := h.geo
  unfold scratchRet
  rw [Runtime.inRange_iff (by rw [h6]; omega), h6]
  omega

theorem Base.scratch_iff' (h : Base rt S Sc σ X lines m0) {q : BitVec 64} :
    scratch m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := by
  obtain ⟨-, h1, -, -, -⟩ := h.geo
  exact scratch_iff h1

/-- The frame's region is the stack's. -/
theorem Base.fb_scratch (h : Base rt S Sc σ X lines m0) {q : BitVec 64} (hq : InRange (fb m0) 312 q) :
    scratchRet m0 S q := by
  obtain ⟨hS, h1, h2, h5, -⟩ := h.geo
  unfold stackNeed at hS
  rw [Runtime.inRange_iff (by rw [h5]; omega), h5] at hq
  rw [h.scratchRet_iff]
  omega

/-- The frame's region below the return address is scratch. -/
theorem Base.fb_scratch' (h : Base rt S Sc σ X lines m0) {q : BitVec 64} (hq : InRange (fb m0) 304 q) :
    scratch m0 S q := by
  obtain ⟨hS, h1, h2, h5, -⟩ := h.geo
  unfold stackNeed at hS
  rw [Runtime.inRange_iff (by rw [h5]; omega), h5] at hq
  rw [h.scratch_iff']
  omega

theorem Base.fb_noWrap (h : Base rt S Sc σ X lines m0) : NoWrap (fb m0) 312 := by
  obtain ⟨hS, h1, h2, h5, -⟩ := h.geo
  unfold stackNeed at hS
  unfold NoWrap
  omega

theorem Base.fb_mapped (h : Base rt S Sc σ X lines m0) : Mapped m0.dmem (fb m0) 312 := by
  obtain ⟨hS, h1, h2, h5, h6⟩ := h.geo
  unfold stackNeed at hS
  exact EqTabSer.Mapped.sub h.rt.1.2.2 (by rw [h5, h6]; omega) (by rw [h5, h6]; omega) (by rw [h6]; omega)

/-- A byte of the stack: mapped, not the runtime's, not shared, off the GOT. -/
theorem Base.stack_byte (h : Base rt S Sc σ X lines m0) {q : BitVec 64} (hq : scratchRet m0 S q) :
    (m0.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ X.Shared lines m0.dmem q ∧ GotApart q 1 := by
  obtain ⟨⟨-, -, hmap⟩, -, -, hown, -, hgoff⟩ := h.rt
  refine ⟨?_, hown q hq, h.stack q hq, fun l hl i hi hin ↦ ?_⟩
  · have := hmap _ hq
    unfold scratchRet InRange at hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · exact hgoff l hl i hi (by rw [FillTab.eq_of_inRange_one hin]; exact hq)

/-- A `Born` byte is none of `m0`'s scratches' lines. -/
theorem Base.born_not_line (h : Base rt S Sc σ X lines m0) {q : BitVec 64} (hb : Born σ m0 q) :
    ¬ ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q :=
  fun hl ↦ hb.elim (h.disp.own q (.inl (.inr (.inr hl)))).1
    (KeccakGkr.not_isNone_of_isSome (h.disp.mapped q (.inl (.inr (.inr hl)))))

/-- A `Born` byte is not on the stack. -/
theorem Base.born_not_stack (h : Base rt S Sc σ X lines m0) {q : BitVec 64} (hb : Born σ m0 q) :
    ¬ scratchRet m0 S q := fun hs ↦ by
  obtain ⟨h1, h2, -, -⟩ := h.stack_byte hs
  exact hb.elim h2 (KeccakGkr.not_isNone_of_isSome h1)

/-- A byte of `Gf` (a scratch's line at `m0` or `Born`) is not on the stack. -/
theorem Base.gf_not_stack (h : Base rt S Sc σ X lines m0) {q : BitVec 64} (hg : Gf σ X lines m0 q) :
    ¬ scratchRet m0 S q := fun hs ↦
  hg.elim (fun hl ↦ h.stack q hs (.inl (.inr (.inr hl)))) fun hb ↦ h.born_not_stack hb hs

/-- A `Born` byte is not shared at `m0`. -/
theorem Base.born_not_shared (h : Base rt S Sc σ X lines m0) {q : BitVec 64} (hb : Born σ m0 q) :
    ¬ X.Shared lines m0.dmem q := fun hs ↦
  hb.elim (h.disp.own q hs).1 (KeccakGkr.not_isNone_of_isSome (h.disp.mapped q hs))

/-- A `Born` byte is not the result's. -/
theorem Base.born_not_out (h : Base rt S Sc σ X lines m0) {q : BitVec 64} (hb : Born σ m0 q) :
    ¬ InRange (reg m0 .rdi) 24 q := fun hq ↦ by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  exact hb.elim (h.out.2.2.2.2 j hj).1 (KeccakGkr.not_isNone_of_isSome (h.out.1 j hj))

/-- The callees' stack of `T ≤ S - 304` bytes, below the frame, is the entry's. -/
theorem Base.callee_scratchRet (h : Base rt S Sc σ X lines m0) {m : MachineData}
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + 304 ≤ S) {q : BitVec 64}
    (hq : scratchRet m T q) : scratchRet m0 S q ∧ (q.toNat < (fb m0).toNat + 8 → scratch m0 S q) := by
  obtain ⟨-, h1, h2, h5, -⟩ := h.geo
  rw [KeccakGkr.scratchRet_iff (by rw [hrsp, h5]; omega) (by rw [hrsp, h5]; omega), hrsp, h5] at hq
  rw [h.scratchRet_iff, h.scratch_iff', h5]
  omega

end

/-! ## `Mid`'s consequences -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {m m' : MachineData}

/-- `Mid` reads only memory. -/
theorem Mid.congr (h : Mid rt S σ X lines m0 σc linesc m) (hd : m'.dmem = m.dmem) :
    Mid rt S σ X lines m0 σc linesc m' :=
  ⟨h.frame.congr hd, h.live, h.newLines, hd ▸ h.disp, fun hT ↦ by rw [hd]; exact h.since hT,
    hd ▸ h.saves, fun q hq hn ↦ by rw [hd]; exact h.hole q hq hn⟩

/-- **A byte off the runtime's state at `m0`** (mapped, not owned, not written by the dispatch) stays
mapped: the runtime may unmap only its own and the scratches' old lines. -/
theorem Mid.kept_atW (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) (hs : ¬ X.W lines m0.dmem q) : (m.dmem.get? q).isSome :=
  h.frame.kept_at hm ho fun hg ↦ hg.elim (fun hl ↦ hs (.inr (.inr hl))) fun hb ↦
    hb.elim ho (KeccakGkr.not_isNone_of_isSome hm)

/-- `Mid.kept_atW` for a byte not shared at `m0`. -/
theorem Mid.kept_at (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) (hs : ¬ X.Shared lines m0.dmem q) :
    (m.dmem.get? q).isSome :=
  h.kept_atW hm ho fun hw ↦ hs (.inl hw)

/-- An area of the entry stays mapped. -/
theorem Mid.area_mapped (h : Mid rt S σ X lines m0 σc linesc m) {a : BitVec 64} {n : Nat}
    (ha : Area S σ X lines m0 a n) : Mapped m.dmem a n := fun _ hi ↦
  h.kept_at (ha.off hi).1 (ha.off hi).2.1 (ha.off hi).2.2

/-- A read-only area of the entry stays mapped. -/
theorem Mid.areaRo_mapped (h : Mid rt S σ X lines m0 σc linesc m) {a : BitVec 64} {n : Nat}
    (ha : FillTab.AreaRo S σ X lines m0 a n) : Mapped m.dmem a n := fun _ hi ↦
  h.kept_atW (ha.off hi).1 (ha.off hi).2.1 (ha.off hi).2.2

/-- A byte unmapped at `m` is one that the runtime could change at `m0`. -/
theorem Mid.gf_of_none (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64} (hn : (m.dmem.get? q).isNone) :
    Gf σ X lines m0 q := by
  rcases h.frame.none_at hn with (h' | h') | h'
  · exact .inr (.inl h')
  · exact h'
  · exact .inr (.inr h')

/-- The workers' entries at `m`, in terms of `m0`'s. -/
theorem Mid.started (h : Mid rt S σ X lines m0 σc linesc m) (hT : 2 ≤ X.T) : X.Started m0.dmem m.dmem :=
  .of_since (h.since hT) ((h.since hT).threads.2.symm.trans h.disp.thr)

/-- A byte off the runtime's state at `m0` (mapped, not owned, not shared) is in no scratch's
lines at `m`. -/
theorem Mid.not_line (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) (hs : ¬ X.Shared lines m0.dmem q) :
    ¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q := by
  rintro ⟨i, hi, hin⟩
  rcases h.newLines i hi q hin with h' | h' | h'
  · exact hs (.inl (.inr (.inr h')))
  · exact ho h'
  · exact KeccakGkr.not_isNone_of_isSome hm h'

/-- **Shared at `m`, shared at `m0`**: but for the scratches' new lines. -/
theorem Mid.shared (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64}
    (hq : X.Shared linesc m.dmem q) :
    X.Shared lines m0.dmem q ∨ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q := by
  rcases FillTab.Disp.shared_since h.started hq with (h1 | h1 | h1) | h1
  · exact .inl (.inl (.inl h1))
  · exact .inl (.inl (.inr (.inl h1)))
  · exact .inr h1
  · exact .inl (.inr h1)

theorem Mid.not_shared (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) (hs : ¬ X.Shared lines m0.dmem q) :
    ¬ X.Shared linesc m.dmem q := fun hq ↦
  (h.shared hq).elim hs (h.not_line hm ho hs)

theorem Mid.not_own (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) (hs : ¬ X.Shared lines m0.dmem q) : ¬ σc.own q :=
  FillTab.Frame.not_own h.frame hm ho fun hg ↦ hg.elim (fun hw ↦ hs (.inl (.inr (.inr hw))))
    fun hb ↦ hb.elim ho (KeccakGkr.not_isNone_of_isSome hm)

/-- `Mid.not_line` from a byte the dispatch does not write at `m0` (`X.W`): only a written byte is a line. -/
theorem Mid.not_lineW (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) (hs : ¬ X.W lines m0.dmem q) :
    ¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q := by
  rintro ⟨i, hi, hin⟩
  rcases h.newLines i hi q hin with h' | h' | h'
  · exact hs (.inr (.inr h'))
  · exact ho h'
  · exact KeccakGkr.not_isNone_of_isSome hm h'

/-- **Not written at `m0`, not written at `m`**, for a byte off the runtime's state at `m0`. -/
theorem Mid.not_W (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) (hs : ¬ X.W lines m0.dmem q) :
    ¬ X.W linesc m.dmem q := fun hq ↦ by
  rcases FillTab.Disp.W_since h.started hq with h1 | h1 | h1
  · exact hs (.inl h1)
  · exact hs (.inr (.inl h1))
  · exact h.not_lineW hm ho hs h1

/-- `Mid.not_own` from a byte the dispatch does not write at `m0` (`X.W`). -/
theorem Mid.not_ownW (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) (hs : ¬ X.W lines m0.dmem q) : ¬ σc.own q :=
  FillTab.Frame.not_own h.frame hm ho fun hg ↦ hg.elim (fun hw ↦ hs (.inr (.inr hw)))
    fun hb ↦ hb.elim ho (KeccakGkr.not_isNone_of_isSome hm)

/-- A byte the run does not write keeps its value from `m0`. -/
theorem Mid.keep (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) (hw : ¬ Wf S σ X lines m0 q) :
    m.dmem.get? q = m0.dmem.get? q :=
  KeccakGkr.Frame.get_eq h.frame ho hw (fun hg ↦ hg.elim
    (fun hl ↦ hw (.inr (.inr (.inl (.inr (.inr hl)))))) fun hb ↦ hw (.inr (.inr (.inr hb)))) hm

/-- The run keeps the words that only the pool's threads' code reads. -/
theorem Mid.keep_ro (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0) (hT : 2 ≤ X.T) {q : BitVec 64} (hq : ThreadRo q) :
    m.dmem.get? q = m0.dmem.get? q := by
  have hs : X.Shared lines m0.dmem q := FillTab.Disp.shared_of_ro hT hq
  refine h.keep (hb0.disp.mapped q hs) (hb0.disp.own q hs).1 fun hw ↦ ?_
  rcases hw with hw | hw | hw | hw
  · exact hb0.stack q (FillTab.scratchRet_of_scratch hw) hs
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hw
    exact (hb0.out.2.2.2.2 j hj).2 hs
  · exact (hb0.there hT).ro_not_W hb0.disp hT hq hw
  · exact hw.elim (hb0.disp.own q hs).1 (KeccakGkr.not_isNone_of_isSome (hb0.disp.mapped q hs))

/-- **The pool ready for a dispatch at a later state of the run.** -/
theorem Mid.there (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0) (hT : 2 ≤ X.T) : X.There σc linesc m.dmem := by
  have h0 := hb0.there hT
  refine h0.next (h0.entryOk hb0.rt hb0.disp hb0.stack (hb0.disp.vtOk hb0.stack)) hT (h.since hT) h.disp h.live fun q hq ↦ h.keep_ro hb0 hT hq

/-- A byte of a block made of `Born` bytes, off the scratches' lines at `m`, is not shared. -/
theorem Mid.born_not_shared (h : Mid rt S σ X lines m0 σc linesc m)
    (hb0 : Base rt S Sc σ X lines m0) {q : BitVec 64} (hb : Born σ m0 q)
    (hl : ¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q) :
    ¬ X.Shared linesc m.dmem q := fun hq ↦
  (h.shared hq).elim (hb0.born_not_shared hb) hl

/-- A byte of the stack at `m0` is mapped, not the runtime's and not shared at `m`. -/
theorem Mid.stack (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    {q : BitVec 64} (hq : scratchRet m0 S q) :
    (m.dmem.get? q).isSome ∧ ¬ σc.own q ∧ ¬ X.Shared linesc m.dmem q ∧ GotApart q 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hb0.stack_byte hq
  exact ⟨h.kept_at h1 h2 h3, h.not_own h1 h2 h3, h.not_shared h1 h2 h3, h4⟩

theorem Mid.fb_mapped (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0) :
    Mapped m.dmem (fb m0) 312 := fun _ hi ↦
  (h.stack hb0 (hb0.fb_scratch (FillTab.inRange_add_of_lt hi))).1

/-- **A live block of `m0`** of at least one byte and none of `m0`'s lines is none of the
scratches' lines at `m`. -/
theorem Mid.live_ne_line (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hpos : 0 < b.2) (hne : ∀ i < X.T, b ≠ lineBlock (lines i)) :
    ∀ i < X.T, b ≠ lineBlock (linesc i) := by
  intro i hi he
  obtain ⟨hown, hdis, hmap⟩ := hb0.rt.2.2.1
  have hin : InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 b.1 := by
    rw [← he]; unfold InRange; simp only [BitVec.sub_self, BitVec.toNat_zero]; exact hpos
  have h0 : b.1 + BitVec.ofNat 64 0 = b.1 := BitVec.add_zero _
  rcases h.newLines i hi _ hin with ⟨j, hj, hl⟩ | ho | hn
  · have hlj : 0 < (lineBlock (lines j)).2 := by unfold InRange at hl; omega
    have hlive : lineBlock (lines j) ∈ σ.live :=
      (hb0.disp.tls j hj).2.1 (by unfold lineBlock lineBytes at hlj; simp at hlj; omega)
    exact live_not_both hb0.rt.2.2.1 hb hlive (hne j hj)
      (by unfold InRange; simp only [BitVec.sub_self, BitVec.toNat_zero]; exact hpos) hl
  · exact hown b hb 0 hpos (by rw [h0]; exact ho)
  · exact KeccakGkr.not_isNone_of_isSome (by have := (hmap b hb).1 0 hpos; rwa [h0] at this) hn

end

/-! ## Across the function's own writes and the runtime's calls -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {m m' : MachineData}

omit [Kraken.Labels] in
/-- `Saves` survives memory that agrees on the pushed words and the return address. -/
theorem Saves.of_agree {d d' : DataMem} (h : Saves m0 d)
    (hag : ∀ q, InRange (fb m0 + BitVec.ofNat 64 256) 56 q → d'.get? q = d.get? q) :
    Saves m0 d' := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ (h.push j hj).of_agree fun i hi ↦ ?_⟩
  · rw [← h.ret j hj]
    refine hag _ ?_
    have e : rspOf m0 + BitVec.ofNat 64 j = fb m0 + BitVec.ofNat 64 256 + BitVec.ofNat 64 (48 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 256 + (48 + j) = 304 + j by omega]
      exact (Calib.frame_add 304 j).symm
    rw [e]
    exact inRange_add (by decide) (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hag _ ?_
    rw [show 256 + 8 * j + i = 256 + (8 * j + i) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact inRange_add (by decide) (by omega)

/-- **`Mid` across the function's own writes** `A`: mapped bytes the run may write, not the runtime's
now, off its GOT and not shared, and none of the saved words. -/
theorem Mid.writes (h : Mid rt S σ X lines m0 σc linesc m) (hk : Kept m.dmem m'.dmem)
    {A : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem A) (hAm : ∀ q, A q → (m.dmem.get? q).isSome)
    (hA : ∀ q, A q → Wf S σ X lines m0 q ∧ ¬ σc.own q ∧ GotApart q 1 ∧ ¬ X.Shared linesc m.dmem q ∧
      ¬ InRange (fb m0 + BitVec.ofNat 64 256) 56 q) :
    Mid rt S σ X lines m0 σc linesc m' := by
  have hrt : RtAt rt σc m.dmem := h.frame.rtAt
  have hf : Frame rt σc σc A (fun _ ↦ False) m m' :=
    ⟨Kept.off hk, rt.inv_frame σc _ _ hrt.1 fun q hq ↦ hs q fun hA' ↦ (hA q hA').2.1 hq,
      LiveApart.of_kept hrt.2.1 hk, fun q hq ↦ hs q fun h' ↦ hq (.inr (.inl h')), fun q hq ↦ .inl hq,
      GotSlots.of_sameOutside hrt.2.2 hs fun l hl i hi hq ↦
        (hA _ hq).2.2.1 l hl i hi (FillTab.inRange_self _), rfl, rfl⟩
  have harr : ∀ q, ¬ A q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ hs q hq
  refine ⟨(h.frame.trans hf).mono (fun q hq ↦ hq.elim id fun hA' ↦ (hA q hA').1) fun q hq ↦
      hq.elim id False.elim, h.live, h.newLines,
    h.disp.of_kept hk fun q hq ↦ harr q fun hA' ↦ (hA q hA').2.2.2.1 hq,
    fun hT ↦ (h.since hT).trans (h.disp.since_write hT hk fun q hq ↦ harr q fun hA' ↦ (hA q hA').2.2.2.1 hq),
    h.saves.of_agree fun q hq ↦ harr q fun hA' ↦ (hA q hA').2.2.2.2 hq,
    h.hole.trans (HoleKept.of_sameOutside hs hAm)⟩

/-- **`Mid` across writes to the frame's first `256` bytes** (the locals and the calls' return
slot, below the saved words). -/
theorem Mid.frame_writes (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (InRange (fb m0) 256)) :
    Mid rt S σ X lines m0 σc linesc m' := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  refine h.writes hk hs (fun q hq ↦ (h.stack hb0 (hb0.fb_scratch (q := q)
    (by unfold InRange at hq ⊢; omega))).1) fun q hq ↦ ?_
  have hq' : InRange (fb m0) 304 q := by unfold InRange at hq ⊢; omega
  have hq0 : scratchRet m0 S q := hb0.fb_scratch (by unfold InRange at hq ⊢; omega)
  obtain ⟨-, h2', h3, h4⟩ := h.stack hb0 hq0
  refine ⟨.inl (hb0.fb_scratch' hq'), h2', h4, h3, fun hin ↦ ?_⟩
  rw [Runtime.inRange_iff (by rw [h5]; omega), h5] at hq
  rw [Runtime.inRange_iff (by rw [toNat_add (by omega), h5]; omega), toNat_add (by omega), h5] at hin
  omega

/-- **The runtime's precondition for a callee** with `T ≤ S - 304` bytes of stack below the frame. -/
theorem Mid.rtPre (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + 304 ≤ S) : RtPre rt T σc m := by
  obtain ⟨-, h1, h2, h5, -⟩ := hb0.geo
  have hst : ∀ q, scratchRet m T q → scratchRet m0 S q := fun q hq ↦
    (hb0.callee_scratchRet hrsp hT hq).1
  refine ⟨⟨by rw [hrsp, h5]; omega, by rw [hrsp, h5]; omega, fun i hi ↦ ?_⟩, h.frame.2.1,
    h.frame.2.2.1, fun q hq ↦ (h.stack hb0 (hst q hq)).2.1, h.frame.2.2.2.2.2.1,
    fun l hl i hi hq ↦ hb0.rt.2.2.2.2.2 l hl i hi (hst _ hq)⟩
  exact (h.stack hb0 (hst _ (inRange_add (by omega) hi))).1

/-- **`Mid` across a runtime call** from `m` (RSP the frame's base) with `T ≤ S - 304` bytes of
stack: its `RtPostFree` to `σc'`, which may unmap what it is given, the hole left alone, the bytes it is
given of `Gf` and not shared, the live blocks of `m0` and the scratches' lines live in `σc'`, each new block
from the runtime's memory or from unmapped memory. -/
theorem Mid.call (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + 304 ≤ S) {σc' : RtState} {G : BitVec 64 → Prop}
    (hpost : RtPostFree rt T σc σc' G m m') (hhk : HoleKept m m')
    (hG : ∀ q, G q → Gf σ X lines m0 q ∧ ¬ X.Shared linesc m.dmem q)
    (hlive : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σc'.live)
    (hll : ∀ i < X.T, 0 < (linesc i).2 → lineBlock (linesc i) ∈ σc'.live)
    (hnew : ∀ b ∈ σc'.live, b ∈ σc.live ∨ ∀ q, InRange b.1 b.2 q → σc.own q ∨ (m.dmem.get? q).isNone) :
    Mid rt S σ X lines m0 σc' linesc m' := by
  have hf := KeccakGkr.Frame.of_postRel hpost fun _ h ↦ h
  obtain ⟨-, h1, h2, h5, -⟩ := hb0.geo
  have hsc : ∀ q, scratch m T q → scratchRet m0 S q ∧ scratch m0 S q ∧ q.toNat < (fb m0).toNat := by
    intro q hq
    have := hb0.callee_scratchRet hrsp hT (FillTab.scratchRet_of_scratch hq)
    rw [scratch_iff (by rw [hrsp, h5]; omega), hrsp] at hq
    exact ⟨this.1, this.2 (by omega), hq.2⟩
  have hkeep : ∀ q, X.Shared linesc m.dmem q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    KeccakGkr.Frame.get_eq hf (h.disp.own q hq).1 (fun hs ↦ (h.stack hb0 (hsc q hs).1).2.2.1 hq)
      (fun hg ↦ (hG q hg).2 hq) (h.disp.mapped q hq)
  have hfr : Frame rt σ σc' (Wf S σ X lines m0) (Gf σ X lines m0) m0 m' :=
    (h.frame.trans hf).mono (fun q hq ↦ hq.elim id fun hs ↦ .inl (hsc q hs).2.1)
      fun q hq ↦ hq.elim id fun hg ↦ (hG q hg).1
  refine ⟨hfr, hlive, h.newLines,
    h.disp.of_frame hf hkeep (fun q hg ↦ (hG q hg).2) (fun i hi q hq hg ↦ by
        obtain ⟨hm, ho, -⟩ := (hb0.disp.tls i hi).2.2.2.2.2.1 q hq
        rcases (hG q hg).1 with ⟨j, hj, hl⟩ | hb
        · exact hb0.disp.thread_not_live hi hq ((hb0.disp.tls j hj).2.1 (FillTab.lines_pos hl)) hl
        · exact hb.elim ho (KeccakGkr.not_isNone_of_isSome hm)) hll hnew,
    fun hT' ↦ FillTab.since_next ((h.since hT').step_to
      (hfr.1.mono fun q hq ↦ .inl (hq.elim .inl FillTab.gf_iff.mp)) (PoolAt.array (h.disp.pool hT').pool).2
      fun q hq ↦ hkeep q (Disp.shared_of_workers hT' hq)) hfr h.newLines,
    h.saves.of_agree fun q hq ↦ ?_, h.hole.trans hhk⟩
  have hq0 : scratchRet m0 S q := by
    rw [hb0.scratchRet_iff]
    rw [Runtime.inRange_iff (by rw [toNat_add (by omega), h5]; omega), toNat_add (by omega), h5] at hq
    omega
  have hst := h.stack hb0 hq0
  refine KeccakGkr.Frame.get_eq hf hst.2.1 (fun hs ↦ ?_) (fun hg ↦ ?_) hst.1
  · have := (hsc q hs).2.2
    rw [Runtime.inRange_iff (by rw [toNat_add (by omega), h5]; omega), toNat_add (by omega), h5] at hq
    omega
  · exact hb0.gf_not_stack (hG q hg).1 hq0

/-- **The frame above the return slot survives a call** from the frame's base: a runtime call's
`RtPostFree`, given only `Gf` bytes. -/
theorem Mid.frame_keep (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + 304 ≤ S) {σc' : RtState} {G : BitVec 64 → Prop}
    (hpost : RtPostFree rt T σc σc' G m m') (hG : ∀ q, G q → Gf σ X lines m0 q) {q : BitVec 64}
    (hq : InRange (fb m0 + 8#64) 304 q) : m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨-, h1, h2, h5, -⟩ := hb0.geo
  rw [Runtime.inRange_iff (by rw [toNat_add (by omega), h5]; omega), show (8#64 : BitVec 64) =
    BitVec.ofNat 64 8 from rfl, toNat_add (by omega), h5] at hq
  have hq0 : scratchRet m0 S q := by rw [hb0.scratchRet_iff]; omega
  have hst := h.stack hb0 hq0
  refine KeccakGkr.Frame.get_eq (KeccakGkr.Frame.of_postRel hpost fun _ h ↦ h) hst.2.1 (fun hs ↦ ?_)
    (fun hg ↦ hb0.gf_not_stack (hG q hg) hq0) hst.1
  rw [scratch_iff (by rw [hrsp, h5]; omega), hrsp, h5] at hs
  omega

end

/-! ## The blocks the run allocates -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {m m' : MachineData}

/-- **A block the run allocated**: live in `σc`, of bytes the runtime could change at `m0` (`Gf`:
`packed_eq`'s `Weights8` may be a scratch's old line), off the scratches' lines `linesc`. -/
structure Blk (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat) (m0 : MachineData)
    (σc : RtState) (linesc : Nat → BitVec 64 × Nat) (a : BitVec 64) (n : Nat) : Prop where
  pos : 0 < n
  live : (a, n) ∈ σc.live
  gf : ∀ i < n, Gf σ X lines m0 (a + BitVec.ofNat 64 i)
  offLines : ∀ i < X.T, ∀ j < n,
    ¬ InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 (a + BitVec.ofNat 64 j)

/-- A byte of `Gf` off the scratches' lines at `m` is not shared there. -/
theorem Mid.gf_not_shared (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    {q : BitVec 64} (hg : Gf σ X lines m0 q)
    (hl : ¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q) :
    ¬ X.Shared linesc m.dmem q := fun hq ↦ by
  rcases Disp.shared_iff.mp hq with hf | hl'
  · replace hf := FillTab.Disp.fixed_since h.started hf
    rcases hg with ⟨i, hi, hin⟩ | hb
    · exact hb0.disp.linesApart i hi q hin hf
    · exact hb0.born_not_shared hb (Disp.shared_iff.mpr (.inl hf))
  · exact hl hl'

/-- A live block of `m0` of at least one byte, none of its lines, is none of the run's blocks. -/
theorem Blk.ne_live {a : BitVec 64} {n : Nat} (hb : Blk σ X lines m0 σc linesc a n)
    (hb0 : Base rt S Sc σ X lines m0) {b : BitVec 64 × Nat} (hl : b ∈ σ.live) (hpos : 0 < b.2)
    (hne : ∀ i < X.T, b ≠ lineBlock (lines i)) : b ≠ (a, n) := by
  rintro rfl
  obtain ⟨hown, -, hmap⟩ := hb0.rt.2.2.1
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rcases hb.gf 0 hb.pos with ⟨j, hj, hin⟩ | h | h
  · have hlj : 0 < (lineBlock (lines j)).2 := by unfold InRange at hin; omega
    have hlive : lineBlock (lines j) ∈ σ.live :=
      (hb0.disp.tls j hj).2.1 (by unfold lineBlock lineBytes at hlj; simp at hlj; omega)
    rw [h0] at hin
    exact live_not_both hb0.rt.2.2.1 hl hlive (hne j hj)
      (by unfold InRange; simp only [BitVec.sub_self, BitVec.toNat_zero]; exact hb.pos) hin
  · exact hown _ hl 0 hpos h
  · exact KeccakGkr.not_isNone_of_isSome (by have := (hmap _ hl).1 0 hpos; exact this) h

omit [Kraken.Labels] in
/-- A scratch's line is none of the run's blocks. -/
theorem Blk.ne_line {a : BitVec 64} {n : Nat} (hb : Blk σ X lines m0 σc linesc a n) {i : Nat}
    (hi : i < X.T) : lineBlock (linesc i) ≠ (a, n) := fun he ↦
  hb.offLines i hi 0 hb.pos (by rw [he]; unfold InRange; simp [hb.pos])

end

public section

variable [Host] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}

/-- **`free` of a block the run allocated**, from the frame's base: `Mid` after, the block no longer
live. -/
theorem free_step (hfree : FreeSpec rt Sc) (hb0 : Base rt S Sc σ X lines m0)
    {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {a : BitVec 64} {n : Nat}
    {st : MachineState} (hmid : Mid rt S σ X lines m0 σc linesc st.data)
    (hb : Blk σ X lines m0 σc linesc a n) (hpc : st.pc = Kraken.label! "free")
    (hrsp : rspOf st.data = fb m0) (hrdi : reg st.data .rdi = a) (hdf : st.data.df = false)
    {R : MachineState → Prop}
    (cont : ∀ st' σc', st'.pc = retOf st.data → rspOf st'.data = fb m0 + 8#64 →
      st'.data.df = false → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      σc'.live = σc.live.erase (a, n) →
      Mid rt S σ X lines m0 σc' linesc st'.data →
      (∀ q, InRange (fb m0 + 8#64) 304 q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, ¬ InRange a n q → (st.data.dmem.get? q).isSome → ¬ σc.own q →
        ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS := hb0.hS
  unfold stackNeed at hS
  have hT : Sc + 304 ≤ S := by omega
  have hla := hmid.frame.2.2.1
  have hoff : ∀ i < n, ¬ scratchRet st.data Sc (reg st.data .rdi + BitVec.ofNat 64 i) := by
    rw [hrdi]
    exact fun i hi hs ↦ hb0.gf_not_stack (hb.gf i hi) (hb0.callee_scratchRet hrsp hT hs).1
  refine Eventually.bind (Spec.apply (hfree σc n) hpc
    ⟨freePre_live (hmid.rtPre hb0 hrsp hT) (by show (reg st.data .rdi, n) ∈ _; rw [hrdi]; exact hb.live) hoff, hdf⟩)
    fun st' ⟨hpc', hrsp', ⟨σ', hp⟩, hdf'⟩ ↦ ?_
  have hhk := hp.2
  rcases hp.1 with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (h0.symm.trans hrdi) (fun he ↦ by
      have := (hla.2.2 _ hb.live).2.2.1; exact this he.symm)
  rw [hrdi] at hpost hlive
  have hG : ∀ q, InRange a n q → Gf σ X lines m0 q ∧ ¬ X.Shared linesc st.data.dmem q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact ⟨hb.gf i hi, hmid.gf_not_shared hb0 (hb.gf i hi)
      fun ⟨j, hj, hin⟩ ↦ hb.offLines j hj i hi hin⟩
  have hmid' := hmid.call hb0 hrsp hT hpost hhk hG
    (fun b hbl hpos hne ↦ by
      rw [hlive]
      exact List.mem_erase_of_ne (hb.ne_live hb0 hbl hpos hne) |>.mpr (hmid.live b hbl hpos hne))
    (fun i hi hpos ↦ by
      rw [hlive]
      exact List.mem_erase_of_ne (hb.ne_line hi) |>.mpr ((hmid.disp.tls i hi).2.1 hpos))
    (fun b hbl ↦ .inl (List.mem_of_mem_erase (hlive ▸ hbl)))
  refine cont st' σ' hpc' (by rw [hrsp', hrsp]) hdf' hpost.1.1 hlive hmid'
    (fun q hq ↦ hmid.frame_keep hb0 hrsp hT hpost (fun q hg ↦ (hG q hg).1) hq) fun q hq hm ho hs ↦ ?_
  refine KeccakGkr.Frame.get_eq (KeccakGkr.Frame.of_postRel hpost fun _ h ↦ h) ho (fun hsc ↦ hs ?_) hq hm
  exact (hb0.callee_scratchRet hrsp hT (FillTab.scratchRet_of_scratch hsc)).1

end

/-! ## Blocks and areas -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}

/-- No bytes at any address are an area. -/
theorem Area.zero' {S : Nat} {σ : RtState} {m : MachineData} (a : BitVec 64) :
    Area S σ X lines m a 0 :=
  ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), by unfold NoWrap; have := a.isLt; omega,
    fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ _ h ↦ by unfold InRange at h; omega,
    fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- **A byte the runtime owns, or unmapped, is in no scratch's line**: the lines are live blocks. -/
theorem _root_.ProverX64V3Clmul.Mle.FillTab.DispAt.fresh_not_line {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {d : DataMem}
    (hD : DispAt X σc linesc d) (hla : LiveApart σc d) {q : BitVec 64}
    (hq : σc.own q ∨ (d.get? q).isNone) :
    ¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q := by
  rintro ⟨i, hi, hin⟩
  have hb := (hD.tls i hi).2.1 (FillTab.lines_pos hin)
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
  rcases hq with ho | hn
  · exact hla.1 _ hb j hj ho
  · exact KeccakGkr.not_isNone_of_isSome ((hla.2.2 _ hb).1 j hj) hn

/-- **A block of `Gf` bytes is apart** from bytes mapped, not the runtime's and not written by the dispatch
at `m0` (`X.W`). -/
theorem gf_apart {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (hnw : NoWrap a n)
    (ha : ∀ i < n, Gf σ X lines m0 (a + BitVec.ofNat 64 i))
    (hb : ∀ j < n', (m0.dmem.get? (b + BitVec.ofNat 64 j)).isSome ∧ ¬ σ.own (b + BitVec.ofNat 64 j) ∧
      ¬ X.W lines m0.dmem (b + BitVec.ofNat 64 j)) :
    Apart a n b n' :=
  EqTabSer.apart_of_out hn hn' hnw fun j hj hin ↦ by
    obtain ⟨i, hi, he⟩ := eq_add_of_inRange hin
    rcases ha i hi with hl | h | h
    · exact (hb j hj).2.2 (he ▸ .inr (.inr hl))
    · exact (hb j hj).2.1 (he ▸ h)
    · exact KeccakGkr.not_isNone_of_isSome (hb j hj).1 (he ▸ h)

omit [Kraken.Labels] in
/-- **A block the run allocated stays one** across a step that keeps it live and makes the new lines
of what the runtime could change. -/
theorem Blk.step {σc σc' : RtState} {linesc linesc' : Nat → BitVec 64 × Nat} {d : DataMem}
    {a : BitVec 64} {n : Nat} (hb : Blk σ X lines m0 σc linesc a n) (hla : LiveApart σc d)
    (hl : (a, n) ∈ σc'.live)
    (hnl : ∀ i < X.T, ∀ q, InRange (lineBlock (linesc' i)).1 (lineBlock (linesc' i)).2 q →
      RtMem σc X.T linesc d q) : Blk σ X lines m0 σc' linesc' a n :=
  ⟨hb.pos, hl, hb.gf, fun i hi j hj hin ↦ by
    rcases hnl i hi _ hin with ho | hn | ⟨i', hi', hl'⟩
    · exact hla.1 _ hb.live j hj ho
    · exact KeccakGkr.not_isNone_of_isSome ((hla.2.2 _ hb.live).1 j hj) hn
    · exact hb.offLines i' hi' j hj hl'⟩

omit [Kraken.Labels] in
/-- A block's byte is not the runtime's and is mapped. -/
theorem Blk.byte {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {d : DataMem} {a : BitVec 64} {n : Nat}
    (hb : Blk σ X lines m0 σc linesc a n) (hla : LiveApart σc d) {q : BitVec 64} (hq : InRange a n q) :
    ¬ σc.own q ∧ (d.get? q).isSome ∧ ¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  exact ⟨hla.1 _ hb.live j hj, (hla.2.2 _ hb.live).1 j hj, fun ⟨i, hi, hl⟩ ↦ hb.offLines i hi j hj hl⟩

/-- **A block's bytes survive a step** that writes none of them and gives the runtime only the
scratches' lines. -/
theorem Blk.keep {σc σc' : RtState} {linesc : Nat → BitVec 64 × Nat} {Wc : BitVec 64 → Prop}
    {m m' : MachineData} {a : BitVec 64} {n : Nat} (hb : Blk σ X lines m0 σc linesc a n)
    (hf : Frame rt σc σc' Wc (fun q ↦ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q) m m')
    (hla : LiveApart σc m.dmem) (hW : ∀ q, InRange a n q → ¬ Wc q) {q : BitVec 64} (hq : InRange a n q) :
    m'.dmem.get? q = m.dmem.get? q :=
  have h := hb.byte hla hq
  KeccakGkr.Frame.get_eq hf h.1 (hW q hq) h.2.2 h.2.1

end

/-! ## The walks from the frame -/

public section

variable [Host] {k : Nat}

omit [Host] in
/-- A walk whose writes are in region `0`'s first `N` bytes, region `0` the frame's, writes no
byte outside them. -/
theorem not_written_below {m0 : MachineData} {env : NativeRustcX64.Sym.Env} {S' : NativeRustcX64.Sym.SState}
    {N : Nat} (hb : env.regions[0]? = some (fb m0, 312))
    (hwr : ∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ N) (hN : N ≤ 312)
    (hfb : (fb m0).toNat + 312 ≤ 2 ^ 64) {a : BitVec 64} (ha : ¬ InRange (fb m0) N a) :
    ¬ NativeRustcX64.Sym.Written env S' a := by
  rintro ⟨w, hw, b, sz, hb', h1, h2⟩
  obtain ⟨hr, hn⟩ := hwr w hw
  rw [hr, hb] at hb'
  cases hb'
  exact ha ((Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)

omit [Host] in
/-- A walk whose writes in region `0`, the frame's, avoid its byte `o`, does not write it. -/
theorem not_written_off {m0 : MachineData} {env : NativeRustcX64.Sym.Env} {S' : NativeRustcX64.Sym.SState}
    (hb : env.regions[0]? = some (fb m0, 312)) {a : BitVec 64}
    {o : Nat} (ha : a.toNat = (fb m0).toNat + o)
    (hwr : ∀ w ∈ S'.mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + 1 ≤ w.off)) :
    ¬ NativeRustcX64.Sym.Written env S' a := by
  rintro ⟨w, hw, b, sz, hb', h1, h2⟩
  obtain ⟨hr, hn⟩ := hwr w hw
  rw [hr, hb] at hb'
  cases hb'
  omega

/-- **A walk from the frame** (`frS`: region `0` the frame's `312` bytes from `fb m0`, RSP its
offset `8`), in the environment of the machine state, with any variables and return address. -/
theorem fr_then {code : List Directive} {jt : List (Nat × Nat)} {cs : List Nat} {i : Nat}
    {lv : List NativeRustcX64.Sym.Leaf} (hp : Placed code k)
    (hw : NativeRustcX64.Sym.run code jt cs i frS = some lv) {m0 : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hrsp : rspOf st.data = fb m0 + 8#64)
    (hmap : Mapped st.data.dmem (fb m0) 312) (hnw : NoWrap (fb m0) 312) (vars : Nat → BitVec 64)
    (ret : BitVec 64) {R : MachineState → Prop}
    (hret : NativeRustcX64.Sym.AllOf (fun lf ↦ lf.stop.RetOk
      (NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 312)] vars ret) k) lv)
    (cont : NativeRustcX64.Sym.AllOf (fun lf ↦ ∀ st', lf.Holds
      (NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 312)] vars ret) k st' →
        Kept st.data.dmem st'.data.dmem →
        (∀ q, ¬ NativeRustcX64.Sym.Written
          (NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 312)] vars ret) lf.S q →
          st'.data.dmem.get? q = st.data.dmem.get? q) →
        Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  have hwf := (NativeRustcX64.Sym.Env.wf_of
    (env := NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 312)] vars ret)
      ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  exact NativeRustcX64.Sym.walk_cases hp hw hwf (fun _ h ↦ NativeRustcX64.Sym.mem_of_allOf hret h) hpc
    (NativeRustcX64.Sym.match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8
      exact hrsp, trivial⟩ trivial trivial trivial) fun lf hlf st' hh ↦
    NativeRustcX64.Sym.mem_of_allOf cont hlf st' hh (hh.1.kept_ro hwf) fun q hq ↦ hh.1.get?_mem0_ro hwf hq

/-- **A walk from the frame with a GOT slot**: region `0` the frame, RSP its offset `8`, region `1`
(read-only) the GOT slot of `l`, holding `l`'s address. -/
theorem got_then (l : Label) {code : List Directive} {jt : List (Nat × Nat)} {cs : List Nat}
    {i : Nat} {lv : List NativeRustcX64.Sym.Leaf} (hp : Placed code k)
    (hw : NativeRustcX64.Sym.run code jt cs i
      ((NativeRustcX64.Sym.initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)]
        (aliases := [(.label (gotLabel l), 1, 0)])).withKnownBytes 1 0 8 (.label l)) = some lv)
    {m0 : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hrsp : rspOf st.data = fb m0 + 8#64)
    (hmap : Mapped st.data.dmem (fb m0) 312) (hnw : NoWrap (fb m0) 312)
    (hgot : WordAt st.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hgnw : NoWrap (gotAddr l) 8) (hap : Apart (fb m0) 312 (gotAddr l) 8)
    (vars : Nat → BitVec 64) (ret : BitVec 64) {R : MachineState → Prop}
    (hret : NativeRustcX64.Sym.AllOf (fun lf ↦ lf.stop.RetOk
      { NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 312), (gotAddr l, 8)] vars ret with
        roRegions := [1] } k) lv)
    (cont : NativeRustcX64.Sym.AllOf (fun lf ↦ ∀ st', lf.Holds
      { NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 312), (gotAddr l, 8)] vars ret with
        roRegions := [1] } k st' → Kept st.data.dmem st'.data.dmem →
        (∀ q, ¬ NativeRustcX64.Sym.Written
          { NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 312), (gotAddr l, 8)] vars ret with
            roRegions := [1] } lf.S q → st'.data.dmem.get? q = st.data.dmem.get? q) →
        Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  let env : NativeRustcX64.Sym.Env :=
    { NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 312), (gotAddr l, 8)] vars ret with
      roRegions := [1] }
  have hwf : env.WFRo := by
    refine NativeRustcX64.Sym.Env.wf_of_ro ⟨⟨hmap, hnw⟩, ⟨hgot.1, hgnw⟩, trivial⟩
      fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, NativeRustcX64.Sym.Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env, NativeRustcX64.Sym.Env.ofMachine, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact hap
  have hm0 : NativeRustcX64.Sym.Match env
      ((NativeRustcX64.Sym.initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)]
        (aliases := [(.label (gotLabel l), 1, 0)])).withKnownBytes 1 0 8 (.label l)) st.data := by
    have h0 := NativeRustcX64.Sym.match_ofMachine_ro (m := st.data)
      (regions := [(fb m0, 312), (gotAddr l, 8)]) (vars := vars) (ret := ret) (ro := [1])
      (sregions := [312, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.label (gotLabel l), 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact hrsp, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label l) fun i hi ↦ ?_
    rw [show env.mem0 = st.data.dmem from rfl, show env.base 1 = gotAddr l from rfl,
      Nat.zero_add, hgot.byte hi]
    rw [NativeRustcX64.Sym.eval, NativeRustcX64.Sym.byteOf, Nat.pow_mul]
  exact NativeRustcX64.Sym.walk_cases hp hw hwf (fun _ h ↦ NativeRustcX64.Sym.mem_of_allOf hret h) hpc
    hm0 fun lf hlf st' hh ↦
      NativeRustcX64.Sym.mem_of_allOf cont hlf st' hh (hh.1.kept_ro hwf) fun q hq ↦ hh.1.get?_mem0_ro hwf hq

end

end ProverX64V3Clmul.Mle.EvalPar
