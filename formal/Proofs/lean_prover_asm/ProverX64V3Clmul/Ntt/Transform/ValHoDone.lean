module

public import ProverX64V3Clmul.Ntt.Transform.ValDisp

/-!
# Across a dispatch that calls the sink

`Call.DoneAt.sink`: `Call.DoneAt.step` for a call that dispatches and calls the sink. The call hands the sink the
blocks `bs'` and may keep new blocks (the sink's allocations, in the job's heap). Its memory is stated against a
memory `e` that is the sink's calls on `bs'` from the entry up to `Same` (`sinkRun`): `e` and the end's memory agree
but on `transform`'s writes, on `transform`'s stack, the pool's memory and the workers' `SCRATCH` cells at the head,
and on the memory the runtime could change at the head outside the blocks the call left new and kept (`NewLive`,
whose contents are `e`'s). The job's heap at the end is given: in place (`JobHeap`) and off the pool's memory.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit

set_option Elab.async false

@[expose] public section

section
variable [Host] {c : Call} {σc σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {bs : List Nat}
  {d0 : MachineData}

/-- **Across a call that dispatches and calls the sink**, from the head's data `d0` (the facts so far at `σc` and
`lines`) to `d1` (`DispatchRt`, no block freed): with `e` the sink's calls on the blocks `bs'` from the entry up to
`Same`, `d1` agreeing with `e` on each byte off `transform`'s writes and off what code that dispatches may write
outside the blocks new and kept since the entry, and off `transform`'s stack, the pool's memory and the `SCRATCH`
cells at the head and the memory the runtime could change at the head outside the blocks new and kept;
the job's heap at `d1` in place and off the pool's memory: the facts with the blocks `bs'` at `σ'` and `lines'`. -/
theorem Call.DoneAt.sink (h : Pre c) (hd : c.DoneAt bs σc lines d0) {d1 : MachineData}
    (hD2 : DispatchRt c.rt σc σ' c.pool c.wp c.cell c.T ⟨c.sc.tbs, c.sc.off, lines⟩ [] lines' d0 d1)
    (hk : Kept d0.dmem d1.dmem) {bs' : List Nat} {e : DataMem}
    (hSame : c.j.Same e (sinkRun c.j.eff c.a.N c.a.start c.a.numNtts c.kL c.a.lane bs' c.m0.dmem))
    (hag : ∀ q, q ≠ c.sc.tbs 0 + addrOf inTaskDtpoffLabel → ¬ c.Wr q → (¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨
      NewLive c.σ σ' c.T c.sc.lines lines' q) → ¬ scratch c.m0 c.S q → ¬ PoolMem c.pool c.wp c.T d0.dmem q →
      (∀ i < c.T, ¬ InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) →
      (RtMem σc c.T lines d0.dmem q → NewLive σc σ' c.T lines lines' q) → d1.dmem.get? q = e.get? q)
    (hJH' : JobHeap σ' c.T c.sc.tbs c.sc.off lines' c.H d1.dmem)
    (hHP : ∀ b ∈ c.H d1.dmem, ∀ q, InRange b.1 b.2 q → ¬ PoolMem c.pool c.wp c.T d1.dmem q) :
    c.DoneAt bs' σ' lines' d1 ∧ c.HeapAt σ' lines' d1 := by
  obtain ⟨-, hD, -, -, hK⟩ := hd
  obtain ⟨-, -, hRt, hPR, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, -, -, -, -, -, hSOL, -, -⟩ := h.pre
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
  -- a byte the dispatches so far may have written: what code that dispatches may, in no block new at the head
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
      · refine pmRt q hq ?_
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
        exact live_not_both hl0 hb ((hD.2.2.1.2.2.2.1 i hi).2.1 hpos) (hnl i hi) hin hl
  -- a byte off `transform`'s writes, off what code that dispatches may write or in a block new and kept: `e`'s
  have agree : ∀ q, q ≠ c.sc.tbs 0 + addrOf inTaskDtpoffLabel → ¬ c.Wr q → (¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨
      NewLive c.σ σ' c.T c.sc.lines lines' q) → d1.dmem.get? q = e.get? q := by
    intro q hit hW hq
    have hq0 := hq
    rcases hq with hq | ⟨b, hb, hold, hnl', hin⟩
    · refine hag q hit hW hq0 (fun h' ↦ hq (.inl h')) (fun h' ↦ hq (.inr (.inr (.inr (.inl (hD.2.2.2.1 q h'))))))
        (fun i hi hc ↦ hq (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hc⟩)))))) fun hr ↦ absurd (dm0 q (rt0 q hr)) hq
    · by_cases hbc : b ∈ σc.live ∧ ∀ i < c.T, b ≠ lineBlock (lines i)
      · -- a block new at the head: none of the bytes the dispatches so far may have written
        have hN : NewLive c.σ σc c.T c.sc.lines lines q := ⟨b, hbc.1, hold, hbc.2, hin⟩
        exact hag q hit hW hq0 (fun h' ↦ (inX q (.inl h')).2 hN) (fun h' ↦ (inX q (.inr (.inl h'))).2 hN)
          (fun i hi hc ↦ cellNL i hi q hc hN) fun hr ↦ absurd hN (inX q (.inr (.inr hr))).2
      · -- a block new since the head: memory the runtime could change at the head
        have hnew : b ∉ σc.live ∨ ∃ i < c.T, b = lineBlock (lines i) := by
          by_cases h1 : b ∈ σc.live
          · exact .inr (Classical.byContradiction fun hn ↦ hbc ⟨h1, fun i hi he ↦ hn ⟨i, hi, he⟩⟩)
          · exact .inl h1
        have hN : NewLive σc σ' c.T lines lines' q := ⟨b, hb, hnew, hnl', hin⟩
        have hr : RtMem σc c.T lines d0.dmem q := by
          rcases hnew with hn | ⟨i, hi, rfl⟩
          · rcases hD2.2.2.2.2.2.1 b hb hn q hin with h1 | ⟨_, hr, _⟩
            · exact h1
            · exact absurd hr List.not_mem_nil
          · exact .inr (.inr ⟨i, hi, hin⟩)
        have hr0 := rt0 q hr
        exact hag q hit hW hq0 (fun h' ↦ nrt0 q (scratch_ret h') hr0) (fun h' ↦ pmRt q h' hr0)
          (fun i hi hc ↦ cellRt i hi q hc hr0) fun _ ↦ hN
  refine ⟨⟨e, hD', hSame, fun p hp ↦ ?_, fun p hp ↦ hk p (hK p hp)⟩, hJH', hHP⟩
  have hW : ¬ c.Wr p := fun h1 ↦ hp (.inr (.inl h1))
  refine agree p (fun h1 ↦ hp (.inr (.inr h1))) hW ?_
  by_cases h1 : DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 p
  · exact .inr (Classical.byContradiction fun h2 ↦ hp (.inl ⟨h1, h2⟩))
  · exact .inl h1

end

end

end ProverX64V3Clmul.Ntt.Transform
