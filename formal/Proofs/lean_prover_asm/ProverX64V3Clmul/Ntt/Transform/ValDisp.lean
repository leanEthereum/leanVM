module

public import ProverX64V3Clmul.Runtime.DispKit.Join
public import ProverAsm.Runtime.DispatchRt
public import ProverX64V3Clmul.Ntt.Transform.ValCore

/-!
# A dispatch the kit runs is a call that dispatches

The kit takes an inline dispatch from its head to its end (`AtDoneK`): memory since the head changed only
where the dispatch writes (`DispW`), in the output's bytes `Bf` and where the runtime could change it, and the
publication, the call (`RtStep`) and the join one after the other (`DispEff`). `atDone_dispatchRt` makes it the
statement's call that dispatches (`DispatchRt`, no block freed) from the head's data to the end's, given the
head's facts (`HeadInv`), the pool ready there (`PoolReady`), `IN_TASK` the dispatcher's (in its block of
thread-local storage), and that the bytes the pool reads are off the dispatch's stack, the bytes a dispatch reads
(`DispatchReads`) off its output (which may hold the workers' `SCRATCH` cells), the cells off `IN_TASK` and the
pool's memory.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (PubBytes Statics poolMem_congr TopologyAt.of_agree RtAt.of_same)

set_option Elab.async false

@[expose] public section

section
variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {σc σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
  {d0 : MachineData} {st : MachineState}

/-- **A dispatch the kit runs is a call that dispatches**, from the head's data `d0` (the runtime at `σc`, the
scratches at `lines`) to the end's, the runtime left at `σ'` and the scratches at `lines'`. -/
theorem atDone_dispatchRt (hI : HeadInv K c σc lines d0)
    (h0 : PoolReady σc c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, lines⟩ d0.dmem)
    (hA : AtDoneK K k c σc lines Bf Val d0 σ' lines' st)
    (hreads : ∀ q, PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem q → ¬ K.Stk c q)
    (hBf : ∀ q, DispatchReads c.X.p c.X.wp c.X.T c.X.cell d0.dmem q → ¬ Bf q)
    (hcell : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
      q ≠ c.X.it ∧ ¬ PoolMem c.X.p c.X.wp c.X.T d0.dmem q)
    (hit : c.X.it = c.X.tbs 0 + addrOf inTaskDtpoffLabel)
    (lineOff : ∀ i < c.X.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q →
      ¬ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) :
    DispatchRt c.rt σc σ' c.X.p c.X.wp c.X.cell c.X.T ⟨c.X.tbs, c.X.off, lines⟩ [] lines' d0 st.data := by
  obtain ⟨hk, hs⟩ := hA.same
  obtain ⟨m, m', -, -, hE⟩ := hA.eff
  obtain ⟨hrt', htls', hln, hlive, hown, hnew⟩ := hE.step
  have hf := hI.fr
  have hPP := h0.2.1
  -- what the runtime could change at the call is what it could at the head
  have rtm : ∀ q, RtMem σc c.X.T lines m.dmem q → RtMem σc c.X.T lines d0.dmem q := by
    rintro q (h1 | h1 | h1)
    · exact .inl h1
    · exact .inr (.inl (isNone_of_kept hE.k1 h1))
    · exact .inr (.inr h1)
  -- a byte the publication, the call and the join leave, off the output and what the runtime could change
  have keep : ∀ q, ¬ PubSet K c d0 q → ¬ Bf q → ¬ RtMem σc c.X.T lines d0.dmem q →
      st.data.dmem.get? q = d0.dmem.get? q := fun q h1 h2 h3 ↦ by
    rw [hE.s3 q h1, hE.s2 q ?_, hE.s1 q h1]
    rintro (h | h | ⟨h2', h⟩ | h | h)
    · exact h1 (.inr (.inl (by have := hf.f16; unfold InRange at h ⊢; omega)))
    · exact h1 (.inr (.inr (.inr h)))
    · exact h1 (.inr (.inr (.inl ⟨h2', .inl h⟩)))
    · exact h2 h
    · exact h3 (rtm q h)
  -- a byte the publication or the join writes: none of the runtime's after the call, no GOT slot's
  have pubOff : ∀ q, PubSet K c d0 q → ¬ σ'.own q ∧ GotApart q 1 := fun q hq ↦ by
    have hsh : (q = c.X.it ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q)) →
        ¬ σc.own q ∧ GotApart q 1 ∧ (d0.dmem.get? q).isSome ∧
          ∀ i < c.X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun h ↦ by
      have hfx : c.X.Fixed d0.dmem q := by
        rcases h with rfl | h
        · exact .inr (.inl (ProverX64V3Clmul.DispKit.inRange_self _))
        · exact .inl h
      exact ⟨(hI.own q (DispPool.shared_of_fixed hfx)).1, (hI.own q (DispPool.shared_of_fixed hfx)).2,
        hI.mapped q (DispPool.shared_of_fixed hfx), fun i hi hl ↦ hI.linesApart i hi q hl hfx⟩
    have hst : K.Stk c q → ¬ σc.own q ∧ GotApart q 1 ∧ (d0.dmem.get? q).isSome ∧
        ∀ i < c.X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun h ↦
      ⟨hI.stkOwn q h, fun l hl i hi hin ↦ by
        obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
        obtain rfl : j = 0 := by omega
        rw [BitVec.add_zero] at he
        exact hI.stkGot l hl i hi (he ▸ h),
        hI.stkMapped q h, fun i hi hl ↦ hI.stackX q h (.inl (.inr (.inr ⟨i, hi, hl⟩)))⟩
    obtain ⟨ho, hg, hm, hl⟩ : ¬ σc.own q ∧ GotApart q 1 ∧ (d0.dmem.get? q).isSome ∧
        ∀ i < c.X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := by
      rcases hq with h | h | h | h
      · exact hsh (.inl h)
      · exact hst (hf.frame_stk h)
      · exact hsh (.inr h)
      · exact hst (hf.out_stack h).1
    refine ⟨fun h' ↦ ?_, hg⟩
    rcases hown q h' with h1 | h1 | ⟨i, hi, h1⟩
    · exact ho h1
    · exact not_isNone_of_isSome hm (isNone_of_kept hE.k1 h1)
    · exact hl i hi h1
  -- a fixed shared byte: none of the runtime's, data memory, off the lines
  have fixOff : ∀ q, c.X.Fixed d0.dmem q → ¬ RtMem σc c.X.T lines d0.dmem q := by
    rintro q hq (h | h | ⟨i, hi, hl⟩)
    · exact (hI.own q (DispPool.shared_of_fixed hq)).1 h
    · exact not_isNone_of_isSome (hI.mapped q (DispPool.shared_of_fixed hq)) h
    · exact hI.linesApart i hi q hl hq
  -- the statics and `WORKER_ID`: kept
  have statKeep : ∀ q, Statics q ∨ InRange c.X.cell 8 q → st.data.dmem.get? q = d0.dmem.get? q := fun q hq ↦ by
    have hdr : DispatchReads c.X.p c.X.wp c.X.T c.X.cell d0.dmem q := by
      rcases hq with (h | h | h) | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inr (.inr (.inl h)))
    have hpr : PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem q := .inl hdr
    have hfx : c.X.Fixed d0.dmem q := .inr (.inr (hq.elim .inl fun h ↦ .inr (.inr h)))
    refine keep q ?_ (hBf q hdr) (fixOff q hfx)
    rintro (rfl | h | ⟨h2, h⟩ | h)
    · rcases hq with h | h
      · exact hI.pub.itStatics h
      · exact hI.pub.itCell h
    · exact hreads _ hpr (hf.frame_stk h)
    · have := (hI.pool h2).statics q h
      rcases hq with (h' | h' | h') | h'
      · exact this.1 (.inl (by unfold InRange topoBytes at *; omega))
      · exact this.1 (.inr (.inl (by unfold InRange poolStaticBytes at *; omega)))
      · exact this.2 h'
      · exact this.1 (.inr (.inr h'))
    · exact hreads _ hpr (hf.out_stack h).1
  -- the pool's memory with one thread: kept
  have pmKeep : ¬ 2 ≤ c.X.T → ∀ q, PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
      st.data.dmem.get? q = d0.dmem.get? q := fun h2 q hq ↦ by
    have hpr : PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem q := .inl (.inl hq)
    refine keep q ?_ (hBf q (.inl hq)) ?_
    · rintro (rfl | h | ⟨h2', -⟩ | h)
      · exact hPP.itApart (hit ▸ hq)
      · exact hreads _ hpr (hf.frame_stk h)
      · exact h2 h2'
      · exact hreads _ hpr (hf.out_stack h).1
    · rintro (h | h | ⟨i, hi, hl⟩)
      · exact hPP.own q hq h
      · exact not_isNone_of_isSome (PoolReady.reads_mapped h0 hpr) h
      · exact lineOff i hi q hl hq
  have arrEq : ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → st.data.dmem.get? q = d0.dmem.get? q := fun q hq ↦ by
    by_cases h2 : 2 ≤ c.X.T
    · exact hE.arr h2 q hq
    · exact pmKeep h2 q (.inr (.inl hq))
  have hpmEq := poolMem_congr (p := c.X.p) arrEq
  have ownPM : ∀ q, PoolMem c.X.p c.X.wp c.X.T d0.dmem q → ¬ σ'.own q := fun q hq ho ↦ by
    rcases hown q ho with h | h | ⟨i, hi, hl⟩
    · exact hPP.own q hq h
    · exact not_isNone_of_isSome (PoolReady.reads_mapped h0 (.inl (.inl hq))) (isNone_of_kept hE.k1 h)
    · exact lineOff i hi q hl hq
  -- a `SCRATCH` cell's byte: none the publication or the join writes
  have cellPub : ∀ i < c.X.T, ∀ j < scratchCellBytes,
      ¬ PubSet K c d0 (scratchCell (c.X.tbs i) c.X.off + BitVec.ofNat 64 j) := fun i hi j hj hq ↦ by
    have hin := inRange_of_lt (scratchCell (c.X.tbs i) c.X.off) hj
    have hpr : PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem
        (scratchCell (c.X.tbs i) c.X.off + BitVec.ofNat 64 j) := .inr ⟨i, hi, hin⟩
    rcases hq with h | h | ⟨-, h⟩ | h
    · exact (hcell i hi _ hin).1 h
    · exact hreads _ hpr (hf.frame_stk h)
    · exact (hcell i hi _ hin).2 h
    · exact hreads _ hpr (hf.out_stack h).1
  obtain ⟨w0, hw0, hlt⟩ := h0.2.2.1
  have hT0 : 0 < c.X.T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := h0.1
    omega
  refine ⟨RtAt.of_same hrt' hE.k3 hE.s3 (fun q hq ↦ (pubOff q hq).1)
      (fun l hl i hi hq ↦ (pubOff _ hq).2 l hl i hi (ProverX64V3Clmul.DispKit.inRange_self _)),
    fun b hb hns _ ↦ hlive b hb fun i hi he ↦ hns (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩),
    ⟨TopologyAt.of_agree h0.1 fun i hi ↦ statKeep _ (.inl (.inl (inRange_of_lt _ hi))), ?_,
      ⟨w0, hw0.of_agree fun i hi ↦ statKeep _ (.inr (inRange_of_lt _ hi)), hlt⟩,
      fun i hi ↦ ⟨(htls' i hi).1.of_sameOutside hE.k3 hE.s3 fun j hj _ ↦ cellPub i hi j hj,
        (htls' i hi).2.1, (htls' i hi).2.2.1, (htls' i hi).2.2.2⟩,
      h0.2.2.2.2.1, h0.2.2.2.2.2.1,
      h0.2.2.2.2.2.2.of_agree hT0 arrEq fun b hb ⟨q, hin, hq⟩ ↦
        hlive b hb fun i hi he ↦ lineOff i hi q (he ▸ hin) hq⟩,
    fun q hq ↦ (hpmEq q).mp hq, fun i hi q hq ↦ .inl (rtm q (hln i hi q hq)),
    fun b hb hnb q hq ↦ .inl (rtm q (hnew b hb hnb q hq)), fun q hq ↦ ?_⟩
  · by_cases h2 : 2 ≤ c.X.T
    · exact PoolPre.of_pool hPP (hE.pool h2) (hE.arr h2) ownPM
    · exact PoolPre.of_agree hPP (fun q hq ↦ hq.elim (pmKeep h2 q) fun h ↦ statKeep q (.inl h)) ownPM
  · rcases hown q hq with h | h | ⟨i, hi, hl⟩
    · exact .inl h
    · exact .inr (.inl (isNone_of_kept hE.k1 h))
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hl⟩)

end

end

/-! ## Across a dispatch that calls no sink -/

@[expose] public section

theorem get_of_wordAt_one {d : DataMem} {a : BitVec 64} (h : ProverAsm.Runtime.WordAt d a 1 0) :
    d.get? a = some 0 := by
  obtain ⟨hm, hw⟩ := h
  have hs := hm 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs
  cases h' : d.get? a with
  | none => rw [h'] at hs; cases hs
  | some b =>
    simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      BitVec.add_zero, h', Option.getD_some, pow_zero, Nat.mul_one, Nat.add_zero] at hw
    exact congrArg some (UInt8.toNat_inj.mp (by simpa using hw))

section
variable [Host] {c : Call} {K : DispSite} {k : Nat} {kc : DispCtx} {σc σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
  {bs : List Nat} {d0 : MachineData} {st : MachineState}

/-- The kit's context is `transform`'s call's: its runtime, its pool and the dispatcher's `IN_TASK`. -/
def Call.KitCtx (c : Call) (kc : DispCtx) : Prop :=
  kc.rt = c.rt ∧ kc.X.T = c.T ∧ kc.X.p = c.pool ∧ kc.X.wp = c.wp ∧
    kc.X.it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel ∧ kc.X.cell = c.cell ∧ kc.X.tbs = c.sc.tbs ∧
    kc.X.off = c.sc.off

/-- **Across a call that dispatches** from `d0` to `d1` (`DispatchRt`, no block freed, no block new and kept:
`NewLiveIn` with none), memory kept but on `transform`'s stack, the pool's memory, `transform`'s writes, the
workers' `SCRATCH` cells and what the runtime could change: the facts so far and the job's heap, at the runtime
the call leaves. -/
theorem Call.DoneAt.step (h : Pre c)
    (hd : c.DoneAt bs σc lines d0) (hJH : c.HeapAt σc lines d0) {d1 : MachineData}
    (hD2 : DispatchRt c.rt σc σ' c.pool c.wp c.cell c.T ⟨c.sc.tbs, c.sc.off, lines⟩ [] lines' d0 d1)
    (hk : Kept d0.dmem d1.dmem)
    (keep : ∀ q, ¬ scratch c.m0 c.S q → ¬ PoolMem c.pool c.wp c.T d0.dmem q → ¬ c.Wr q →
      (∀ i < c.T, ¬ InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) →
      ¬ RtMem σc c.T lines d0.dmem q → d1.dmem.get? q = d0.dmem.get? q)
    (hNL : NewLiveIn σc σ' c.T lines lines' []) :
    c.DoneAt bs σ' lines' d1 ∧ c.HeapAt σ' lines' d1 := by
  obtain ⟨e, hD, hSame, hSO, hK⟩ := hd
  obtain ⟨-, -, hRt, hPR, -, hsJ, hwJ, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, hDRJ, hAdm, hHR, -, hHI, hSOL, hJm, -⟩ := h.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hJoff, -, -⟩ := hAdm
  have hPRc := hD.2.2.1
  have hD' := hD.trans hD2 hK ⟨hRt.2.1, hRt.2.2.1, hRt.2.2.2.2.1⟩ hPR (fun _ h ↦ absurd h List.not_mem_nil)
  have hl0 := hD.1.2.1
  rw [List.nil_append] at hD'
  -- the stack: off the blocks live at the head
  have hlo : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat hRt.1.1
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := hRt.1.1
    unfold NoWrap
    omega
  have nrt0 : ∀ q, scratchRet c.m0 c.S q → ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
    rintro q hq (h1 | h1 | ⟨i, hi, h1⟩)
    · exact (h.safe_stack hq).own h1
    · exact absurd (h.safe_stack hq).mapped (by rw [Option.isNone_iff_eq_none.mp h1]; decide)
    · exact (h.safe_stack hq).scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  have hstk : StackOffLive σc (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) :=
    hSOL.of_dispatchRt hD (by omega) hnw
      (fun i hi ↦ ⟨nrt0 _ (ProverAsm.Commit.X64.inRange_add _ hi), fun ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil⟩)
  -- a byte of a block live at the head: none of the runtime's, data memory, off the stack
  have liveOff : ∀ b ∈ σc.live, ∀ q, InRange b.1 b.2 q →
      ¬ σc.own q ∧ (d0.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 c.S q := by
    intro b hb q hq
    have hl := hl0
    refine ⟨?_, ?_, fun hs' ↦ not_both_of_apart (hstk b hb) (hl.2.2 b hb).2.1 hnw hq hs'⟩
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact hl.1 b hb i hi
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact (hl.2.2 b hb).1 i hi
  -- a `SCRATCH` cell's byte: none the runtime could change at the entry, in no block new at the head
  have cellRt : ∀ i < c.T, ∀ q, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q →
      ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
    intro i hi q hq
    have ht := hPR.2.2.2.1
    rintro (h1 | h1 | ⟨j, hj, h1⟩)
    · exact ((ht i hi).2.2.2 q hq).1 h1
    · obtain ⟨k, hk, rfl⟩ := eq_add_of_inRange hq
      exact not_isNone_of_isSome ((ht i hi).1.2.2.2.2.2.2.2.2.1 k hk) h1
    · by_cases hij : i = j
      · subst hij
        exact ((ht i hi).2.2.2 q hq).2.2 h1
      · exact (ht i hi).2.2.1 j hj hij q (.inl hq) (.inr h1)
  have cellNL : ∀ i < c.T, ∀ q, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q →
      ¬ NewLive c.σ σc c.T c.sc.lines lines q := by
    rintro i hi q hq ⟨b, hb, hnew, -, hin⟩
    rcases hnew with hn | ⟨j, hj, rfl⟩
    · rcases hD.2.2.2.2.2.1 b hb hn q hin with h1 | ⟨_, hr, _⟩
      · exact cellRt i hi q hq h1
      · exact absurd hr List.not_mem_nil
    · exact cellRt i hi q hq (.inr (.inr ⟨j, hj, hin⟩))
  -- the memory the runtime could change at the head, from the entry's
  have rt0 : ∀ q, RtMem σc c.T lines d0.dmem q → RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
    rintro q (h1 | h1 | ⟨i, hi, h1⟩)
    · rcases hD.2.2.2.2.2.2 q h1 with h2 | h2 | ⟨r, hr, hin⟩
      · exact .inl h2
      · exact .inr (.inl h2)
      · have hr' : r ∈ c.sc.blocks c.T := by simpa using hr
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr'
        exact .inr (.inr ⟨i, List.mem_range.mp hi, hin⟩)
    · exact .inr (.inl (isNone_of_kept hK h1))
    · rcases hD.2.2.2.2.1 i hi q h1 with h2 | ⟨_, hr, _⟩
      · exact h2
      · exact absurd hr List.not_mem_nil
  have dm0 : ∀ q, RtMem c.σ c.T c.sc.lines c.m0.dmem q → DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q := by
    rintro q (h1 | h1 | ⟨i, hi, h1⟩)
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h1⟩))))
  -- the pool's memory at the head: none the runtime could change at the entry
  have pmRt : ∀ q, PoolMem c.pool c.wp c.T d0.dmem q → ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
    intro q hq hr
    have hq0 := hD.2.2.2.1 q hq
    obtain ⟨-, hown, -, hsc⟩ := hSA.2.2.2 q (.inl hq0)
    rcases hr with h1 | h1 | ⟨i, hi, h1⟩
    · exact hown h1
    · exact not_isNone_of_isSome (hPR.2.1.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq0) h1
    · exact hsc ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩), h1⟩
  -- a byte the dispatch may write: what code that dispatches may, in no block new at the head
  have inX : ∀ q, (scratch c.m0 c.S q ∨ PoolMem c.pool c.wp c.T d0.dmem q ∨ RtMem σc c.T lines d0.dmem q) →
      DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∧ ¬ NewLive c.σ σc c.T c.sc.lines lines q := by
    intro q hq
    refine ⟨?_, ?_⟩
    · rcases hq with hq | hq | hq
      · exact .inl hq
      · exact .inr (.inr (.inr (.inl (hD.2.2.2.1 q hq))))
      · exact dm0 q (rt0 q hq)
    · rintro ⟨b, hb, hnew, hnl, hin⟩
      obtain ⟨ho, hm, hs'⟩ := liveOff b hb q hin
      rcases hq with hq | hq | hq | hq | ⟨i, hi, hl⟩
      · exact hs' (scratch_ret hq)
      · -- a block new since the entry holds memory the runtime could change then, none of the pool's
        refine pmRt q hq ?_
        rcases hnew with hn | ⟨j, hj, rfl⟩
        · rcases hD.2.2.2.2.2.1 b hb hn q hin with h1 | ⟨_, hr, _⟩
          · exact h1
          · exact absurd hr List.not_mem_nil
        · exact .inr (.inr ⟨j, hj, hin⟩)
      · exact ho hq
      · exact not_isNone_of_isSome hm hq
      · have hpos : 0 < (lines i).2 := by
          have : 0 < (lineBlock (lines i)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
          unfold lineBlock at this
          exact Nat.pos_of_mul_pos_left this
        exact live_not_both hl0 hb ((hPRc.2.2.2.1 i hi).2.1 hpos) (hnl i hi) hin hl
  -- a byte off `transform`'s writes, off what code that dispatches may write or in a block new at the head: kept
  have stOf : ∀ q, ¬ c.Wr q → (¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨
      NewLive c.σ σc c.T c.sc.lines lines q) → d1.dmem.get? q = d0.dmem.get? q := by
    intro q hW hq
    have hn : ∀ P : Prop, (P → DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∧
        ¬ NewLive c.σ σc c.T c.sc.lines lines q) → ¬ P := fun P hP hp ↦ by
      obtain ⟨h1, h2⟩ := hP hp
      rcases hq with hq | hq
      · exact hq h1
      · exact h2 hq
    exact keep q (hn _ fun h' ↦ inX q (.inl h')) (hn _ fun h' ↦ inX q (.inr (.inl h'))) hW
      (fun i hi ↦ hn _ fun hc ↦ ⟨.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hc⟩)))), cellNL i hi q hc⟩)
      (hn _ fun h' ↦ inX q (.inr (.inr h')))
  -- a block new and kept at the end was at the head
  have nlTrans : ∀ q, NewLive c.σ σ' c.T c.sc.lines lines' q → NewLive c.σ σc c.T c.sc.lines lines q := by
    rintro q ⟨b, hb, hold, hnl', hin⟩
    by_cases hbc : b ∈ σc.live ∧ ∀ i < c.T, b ≠ lineBlock (lines i)
    · exact ⟨b, hbc.1, hold, hbc.2, hin⟩
    · exfalso
      have hnew : b ∉ σc.live ∨ ∃ i < c.T, b = lineBlock (lines i) := by
        by_cases h1 : b ∈ σc.live
        · exact .inr (Classical.byContradiction fun hn ↦ hbc ⟨h1, fun i hi he ↦ hn ⟨i, hi, he⟩⟩)
        · exact .inl h1
      rcases hNL b hb hnew with h2 | ⟨i, hi, he⟩
      · exact absurd h2 List.not_mem_nil
      · exact hnl' i hi he
  refine ⟨⟨e, hD', hSame, fun p hp ↦ ?_, fun p hp ↦ hk p (hK p hp)⟩, ?_⟩
  · have hW : ¬ c.Wr p := fun h1 ↦ hp (.inr (.inl h1))
    have hq : ¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 p ∨ NewLive c.σ σc c.T c.sc.lines lines p := by
      by_cases h1 : DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 p
      · exact .inr (nlTrans p (Classical.byContradiction fun h2 ↦ hp (.inl ⟨h1, h2⟩)))
      · exact .inl h1
    rw [stOf p hW hq, hSO p ?_]
    rintro (⟨h1, h2⟩ | h1 | h1)
    · rcases hq with h3 | h3
      · exact h3 h1
      · exact h2 h3
    · exact hW h1
    · exact hp (.inr (.inr h1))
  -- the job's heap: its bytes and its blocks' kept but for `transform`'s writes, which it ignores
  have jEq : ∀ q, c.J q → d1.dmem.get? q = d0.dmem.get? q := fun q hq ↦
    keep q (fun hs' ↦ hsJ q (scratch_ret hs') hq) (fun hpm ↦ hDRJ q (.inl (hD.2.2.2.1 q hpm)) hq)
      (fun hw ↦ hwJ q (wr_tw hw) hq) (fun i hi hc ↦ (hJoff q hq).2.2 i hi (.inl hc))
      fun hr ↦ by
        rcases rt0 q hr with h1 | h1 | ⟨i, hi, h1⟩
        · exact (hJoff q hq).1 h1
        · exact not_isNone_of_isSome (hJm q hq) h1
        · exact (hJoff q hq).2.2 i hi (.inr h1)
  have blkEq : ∀ b ∈ c.H d0.dmem, ∀ q, InRange b.1 b.2 q → ¬ c.Wr q →
      d1.dmem.get? q = d0.dmem.get? q := by
    intro b hb q hq hw
    obtain ⟨hlive, hoff⟩ := hJH.1 b hb
    obtain ⟨ho, hm, hs'⟩ := liveOff b hlive q hq
    refine keep q (fun h1 ↦ hs' (scratch_ret h1)) (fun h1 ↦ hJH.2 b hb q hq h1) hw
      (fun i hi hc ↦ (hoff q hq).2.2 i hi (.inl hc)) ?_
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact ho h1
    · exact not_isNone_of_isSome hm h1
    · exact (hoff q hq).2.2 i hi (.inr h1)
  obtain ⟨dm, hdm⟩ := exists_mix hk c.Wr
  have h1 : c.H dm = c.H d1.dmem := hHI _ _ fun p hp ↦ by
    rw [hdm]
    split
    · next hw => exact absurd (wr_tw hw) hp
    · rfl
  have h2 : c.H d0.dmem = c.H dm := hHR _ _ fun p hp ↦ by
    rw [hdm]
    split
    · rfl
    · next hw =>
      rcases hp with hj | ⟨b, hb, hin⟩
      · exact (jEq p hj).symm
      · exact (blkEq b hb p hin hw).symm
  refine ⟨fun b hb ↦ ?_, fun b hb q hq hpm ↦ ?_⟩
  swap
  · rw [← h1, ← h2] at hb
    exact hJH.2 b hb q hq (hD2.2.2.2.1 q hpm)
  rw [← h1, ← h2] at hb
  obtain ⟨hlive, hoff⟩ := hJH.1 b hb
  have nrtB : ∀ q, InRange b.1 b.2 q → ¬ RtMem σc c.T lines d0.dmem q := by
    rintro q hq (h3 | h3 | ⟨i, hi, h3⟩)
    · exact (hoff q hq).1 h3
    · exact not_isNone_of_isSome (liveOff b hlive q hq).2.1 h3
    · exact (hoff q hq).2.2 i hi (.inr h3)
  refine ⟨hD2.2.1 b hlive (fun hbm ↦ ?_) (fun h3 ↦ absurd h3 List.not_mem_nil), fun q hq ↦ ⟨fun ho ↦ ?_,
    (hoff q hq).2.1, fun i hi hs' ↦ ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hbm
    have hpos : 0 < (lineBlock (lines i)).2 := (hl0.2.2 _ hlive).2.2.2.2.1
    exact (hoff _ (inRange_of_lt _ hpos)).2.2 i (List.mem_range.mp hi) (.inr (inRange_of_lt _ hpos))
  · rcases hD2.2.2.2.2.2.2 q ho with h3 | h3 | ⟨r, hr, hin⟩
    · exact nrtB q hq (.inl h3)
    · exact nrtB q hq (.inr (.inl h3))
    · have hr' : r ∈ ({ tbs := c.sc.tbs, off := c.sc.off, lines := lines } : Scratches).blocks c.T := by
        simpa using hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr'
      exact nrtB q hq (.inr (.inr ⟨i, List.mem_range.mp hi, hin⟩))
  · rcases hs' with h3 | h3
    · exact (hoff q hq).2.2 i hi (.inl h3)
    · rcases hD2.2.2.2.2.1 i hi q h3 with h4 | ⟨_, hr, _⟩
      · exact nrtB q hq h4
      · exact absurd hr List.not_mem_nil

/-- **The dispatch's stack within `transform`'s**: a byte of the kit's call's stack is `transform`'s stack or, in
the frame and none the dispatch itself writes (`DispW`), `transform`'s return address. -/
def Call.KitStk (c : Call) (K : DispSite) (kc : DispCtx) (d0 : MachineData) : Prop :=
  ∀ q, K.Stk kc q → scratch c.m0 c.S q ∨ (scratchRet c.m0 c.S q ∧ InRange kc.base K.fsz q ∧ ¬ DispW K kc d0 q)

theorem Call.KitStk.ret {d0 : MachineData} (h : c.KitStk K kc d0) {q : BitVec 64} (hq : K.Stk kc q) :
    scratchRet c.m0 c.S q :=
  (h q hq).elim scratch_ret (·.1)

/-- **A dispatch the kit runs is a call that dispatches** (`DispatchRt` from the head to the end), its call's
stack in `transform`'s and its output's bytes `Bf` none the dispatch reads at the entry (`hBf0`). -/
theorem Call.kit_dispatchRt (h : Pre c) (hkc : c.KitCtx kc)
    (hd : c.DoneAt bs σc lines d0) (hI : HeadInv K kc σc lines d0)
    (hA : AtDoneK K k kc σc lines Bf Val d0 σ' lines' st) (hStk : c.KitStk K kc d0)
    (hBf0 : ∀ q, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q → ¬ Bf q) :
    DispatchRt c.rt σc σ' c.pool c.wp c.cell c.T ⟨c.sc.tbs, c.sc.off, lines⟩ [] lines' d0 st.data := by
  obtain ⟨krt, ⟨kT, kp, kwp, kit, kcell, kw0, ktbs, koff⟩, kb, klo, kS⟩ := kc
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hkc
  have ⟨_, hD, _⟩ := hd
  obtain ⟨-, -, -, hPR0, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hScP, -, -, hIDP, -, -, -, hSA, -⟩ := h.pre
  have hPRc := hD.2.2.1
  refine atDone_dispatchRt hI hPRc hA (fun q hq ↦ ?_) (fun q h1 hb ↦ ?_) (fun i hi q hq ↦ ?_) rfl
    (fun i hi q hl hpm ↦ ?_)
  · rcases hq with h1 | ⟨i, hi, h1⟩
    · have h1' : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := h1.imp_left (hD.2.2.2.1 q)
      exact fun hs' ↦ (hSA.2.2.2 q h1').1 (hStk.ret hs')
    · have h1' : InRegions (c.sc.regions c.T) q :=
        ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h1⟩
      exact fun hs' ↦ hIDP.2.1 q h1' (hStk.ret hs')
  · exact hBf0 q (h1.imp_left (hD.2.2.2.1 q)) hb
  · have hreg : InRegions (c.sc.regions c.T) q :=
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
    refine ⟨fun he ↦ hScP q hreg ⟨(c.sc.tbs 0 + addrOf inTaskDtpoffLabel, 1),
      List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self),
      by rw [he]; exact ProverX64V3Clmul.DispKit.inRange_self _⟩, fun hpm ↦ ?_⟩
    exact (hSA.2.2.2 q (.inl (hD.2.2.2.1 q hpm))).2.2.2 ⟨_, List.mem_append_left _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩), hq⟩
  · -- a line at the head holds memory the runtime could change at the entry, none of the pool's
    have hq0 := hD.2.2.2.1 q hpm
    obtain ⟨-, hown, -, hsc⟩ := hSA.2.2.2 q (.inl hq0)
    rcases hD.2.2.2.2.1 i hi q hl with h1 | ⟨_, hr, _⟩
    · rcases h1 with h1 | h1 | ⟨j, hj, h1⟩
      · exact hown h1
      · exact not_isNone_of_isSome (hPR0.2.1.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq0) h1
      · exact hsc ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
          List.mem_cons_of_mem _ List.mem_cons_self⟩), h1⟩
    · exact absurd hr List.not_mem_nil

/-- **Across a dispatch the kit runs that calls no sink** (its job's claims keep the live blocks: no block new
and kept, `NewLiveIn` with none), its call's stack in `transform`'s and its output among `transform`'s writes and
the workers' `SCRATCH` cells: the facts so far and the job's heap, at the runtime the dispatch leaves. -/
theorem Call.DoneAt.kit (h : Pre c) (hkc : c.KitCtx kc)
    (hd : c.DoneAt bs σc lines d0) (hJH : c.HeapAt σc lines d0) (hI : HeadInv K kc σc lines d0)
    (hA : AtDoneK K k kc σc lines Bf Val d0 σ' lines' st) (hStk : c.KitStk K kc d0)
    (hBf : ∀ q, Bf q → c.Wr q ∨ ∃ i < c.T, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q)
    (hNL : NewLiveIn σc σ' c.T lines lines' []) :
    c.DoneAt bs σ' lines' st.data ∧ c.HeapAt σ' lines' st.data := by
  have hD2 := c.kit_dispatchRt h hkc hd hI hA hStk fun q h1' hb ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
    rcases hBf q hb with hw | ⟨i, hi, hc⟩
    · exact (h.safe_wr hw).reads h1'
    · exact (hSA.2.2.2 q h1').2.2.2 ⟨_, List.mem_append_left _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩), hc⟩
  obtain ⟨krt, ⟨kT, kp, kwp, kit, kcell, kw0, ktbs, koff⟩, kb, klo, kS⟩ := kc
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hkc
  set kc : DispCtx := ⟨c.rt, ⟨c.T, c.pool, c.wp, c.sc.tbs 0 + addrOf inTaskDtpoffLabel, c.cell, kw0, c.sc.tbs,
    c.sc.off⟩, kb, klo, kS⟩ with hkc
  obtain ⟨hk, -⟩ := hA.same
  obtain ⟨m, m', -, -, hE⟩ := hA.eff
  have hf := hI.fr
  -- what the runtime could change at the call, at the head
  have rtm : ∀ q, RtMem σc c.T lines m.dmem q → RtMem σc c.T lines d0.dmem q := by
    rintro q (h1 | h1 | h1)
    · exact .inl h1
    · exact .inr (.inl (isNone_of_kept hE.k1 h1))
    · exact .inr (.inr h1)
  have itEq : st.data.dmem.get? (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) =
      d0.dmem.get? (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
    rw [hE.it, get_of_wordAt_one hI.pub.inTask]
  -- a byte off the call's stack, the pool's memory, the output and the runtime's: kept
  refine hd.step h hJH hD2 hk (fun q hs h2 hw hc h4 ↦ ?_) hNL
  by_cases h0 : q = c.sc.tbs 0 + addrOf inTaskDtpoffLabel
  · rw [h0]
    exact itEq
  have h3 : ¬ Bf q := fun hb ↦ (hBf q hb).elim hw fun ⟨i, hi, hc'⟩ ↦ hc i hi hc'
  by_cases h1 : K.Stk kc q
  · -- the return address: a frame byte the dispatch does not write
    obtain ⟨-, hfr, hdw⟩ := (hStk q h1).resolve_left hs
    rw [hE.f3 q hdw hfr, hE.s2 q ?_, hE.f1 q hdw hfr]
    rintro (h' | h' | ⟨h2', h'⟩ | h' | h')
    · exact hdw (.inr (.inl h'))
    · exact hdw (.inr (.inr (.inr (.inr h'))))
    · exact hdw (.inr (.inr (.inr (.inl ⟨h2', .inl h'⟩))))
    · exact h3 h'
    · exact h4 (rtm q h')
  have hP : ¬ PubSet K kc d0 q := by
    rintro (h | h | ⟨-, h⟩ | h)
    · exact h0 h
    · exact h1 (hf.frame_stk h)
    · exact h2 h
    · exact h1 (hf.out_stack h).1
  rw [hE.s3 q hP, hE.s2 q ?_, hE.s1 q hP]
  rintro (h | h | ⟨-, h⟩ | h | h)
  · exact h1 (hf.frame_stk (by have := hf.f16; unfold InRange at h ⊢; omega))
  · exact h1 (hf.out_stack h).1
  · exact h2 (.inl h)
  · exact h3 h
  · exact h4 (rtm q h)

/-- **Across a call into code that dispatches** (`DispatchPostAt`, as `replicate`'s), whose stack is in
`transform`'s, whose writes `W` and whose stated memory `e` differ from the head's only in `transform`'s writes,
no block new and kept (`NewLiveIn` with none): the facts so far and the job's heap, at the runtime it leaves. -/
theorem Call.DoneAt.dispatchPost (h : Pre c)
    (hd : c.DoneAt bs σc lines d0) (hJH : c.HeapAt σc lines d0) {S' : Nat} {W : BitVec 64 → Prop}
    {e : DataMem} {d1 : MachineData}
    (hP : DispatchPostAt c.rt S' σc σ' c.pool c.wp c.cell c.T ⟨c.sc.tbs, c.sc.off, lines⟩ W e lines' d0 d1)
    (hk : Kept d0.dmem d1.dmem) (he : ∀ q, ¬ c.Wr q → e.get? q = d0.dmem.get? q) (hW : ∀ q, W q → c.Wr q)
    (hStk : ∀ q, scratch d0 S' q → scratch c.m0 c.S q) (hNL : NewLiveIn σc σ' c.T lines lines' []) :
    c.DoneAt bs σ' lines' d1 ∧ c.HeapAt σ' lines' d1 := by
  refine hd.step h hJH hP.1 hk (fun q hs hpm hw hc hr ↦ ?_) hNL
  rw [hP.2.2.2 q ?_, he q hw]
  rintro (⟨hdm, -⟩ | h1)
  · rcases hdm with h1 | h1 | h1 | h1 | ⟨i, hi, h1⟩ | h1 | h1
    · exact hs (hStk q h1)
    · exact hr (.inl h1)
    · exact hr (.inr (.inl h1))
    · exact hpm h1
    · rcases h1 with h1 | h1
      · exact hc i hi h1
      · exact hr (.inr (.inr ⟨i, hi, h1⟩))
    · exact hr (.inl h1)
    · exact hr (.inr (.inl h1))
  · exact hw (hW q h1)

end

end

end ProverX64V3Clmul.Ntt.Transform
