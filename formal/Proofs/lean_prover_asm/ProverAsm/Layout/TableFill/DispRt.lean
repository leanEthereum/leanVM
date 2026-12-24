module

public import ProverX64V3Clmul.Runtime.DispKit.Join
public import ProverAsm.Runtime.DispatchRt

/-!
# A dispatch the kit runs is a call that dispatches

`atDone_dispatchRt`: from the kit's end (`AtDoneK`), given the head's facts (`HeadInv`) and the pool ready there
(`PoolReady`), the statement's call that dispatches (`DispatchRt`, no block freed) from the head's data to the end's.

JOIN: a copy of `ProverX64V3Clmul.Ntt.Transform.atDone_dispatchRt` and of `PoolReady.reads_mapped`,
`PoolOffLive.of_new` (`ProverAsm.Runtime.DispatchRt`) on a-transformexit 0766718fe5; the union keeps one.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (PubBytes Statics poolMem_congr TopologyAt.of_agree RtAt.of_same)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The bytes the pool reads are data memory** where it is ready for a dispatch. -/
theorem poolReady_reads_mapped {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {d : DataMem}
    (h : PoolReady σ T p wp cell sc d) {q : BitVec 64} (hq : PoolReads p wp T cell sc.tbs sc.off d q) :
    (d.get? q).isSome := by
  obtain ⟨htopo, hpool, ⟨w0, hw0, -⟩, htls, -⟩ := h
  have hm : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n → InRange a n q → (d.get? q).isSome := fun hm hin => by
    have := hm _ hin
    rwa [eq_add_off] at this
  rcases hq with h | h | h | h | h | ⟨i, hi, h⟩
  · exact hpool.pool.2.2.2.2.2.2.2.2.2.2.2.1 q h
  · exact hm (ProverX64V3Clmul.Runtime.TopologyAt.mapped htopo) h
  · exact hm (ProverX64V3Clmul.Runtime.PoolAt.staticMapped hpool.pool) h
  · exact hm hw0.1 h
  · exact hm (ProverX64V3Clmul.Runtime.PoolAt.noPanic hpool.pool).1 h
  · exact hm (htls i hi).1.2.2.2.2.2.2.2.2.1 h

/-- **The pool's memory stays off the live blocks** (`PoolOffLive`) from `σ` to `σ'`: a block live at `σ'`
was live at `σ`, or each of its bytes in the pool's memory was the runtime's or unmapped at `σ`; the pool's
memory is neither (`PoolPre.own`, `PoolAt`'s mapping), so a block the runtime hands out (`malloc`'s, from its
memory or the unmapped) holds none of it. -/
theorem poolOffLive_of_new {p wp : BitVec 64} {T : Nat} {σ σ' : RtState} {d d' : DataMem}
    (h : PoolOffLive p wp T σ d) (hown : ∀ q, PoolMem p wp T d q → ¬ σ.own q)
    (hmap : ∀ q, PoolMem p wp T d q → (d.get? q).isSome)
    (hpm : ∀ q, PoolMem p wp T d' q → PoolMem p wp T d q)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, PoolMem p wp T d q → InRange b.1 b.2 q →
      σ.own q ∨ (d.get? q).isNone) :
    PoolOffLive p wp T σ' d' := fun q hq b hb hin ↦ by
  have hq := hpm q hq
  by_cases hb0 : b ∈ σ.live
  · exact h q hq b hb0 hin
  rcases hnew b hb hb0 q hq hin with ho | hu
  · exact hown q hq ho
  · have := hmap q hq
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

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
    (hreads : ∀ q, PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem q → ¬ K.Stk c q ∧ ¬ Bf q)
    (hcell : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
      q ≠ c.X.it ∧ ¬ PoolMem c.X.p c.X.wp c.X.T d0.dmem q)
    (hit : c.X.it = c.X.tbs 0 + addrOf inTaskDtpoffLabel) :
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
  -- a line's byte is none of the pool's memory and none of the fixed shared bytes
  have lineOff : ∀ i < c.X.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q →
      ¬ PoolMem c.X.p c.X.wp c.X.T d0.dmem q := fun i hi q hin hq ↦ by
    have hpos : 0 < (lines i).2 := by
      have : 0 < (lineBlock (lines i)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hin
      unfold lineBlock at this
      exact Nat.pos_of_mul_pos_left this
    exact h0.2.2.2.2 q hq _ ((h0.2.2.2.1 i hi).2.1 hpos) hin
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
        · exact .inr (.inl (inRange_self _))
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
    have hpr : PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem q := by
      rcases hq with (h | h | h) | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inl h)))
    have hfx : c.X.Fixed d0.dmem q := .inr (.inr (hq.elim .inl fun h ↦ .inr (.inr h)))
    refine keep q ?_ (hreads q hpr).2 (fixOff q hfx)
    rintro (rfl | h | ⟨h2, h⟩ | h)
    · rcases hq with h | h
      · exact hI.pub.itStatics h
      · exact hI.pub.itCell h
    · exact (hreads _ hpr).1 (hf.frame_stk h)
    · have := (hI.pool h2).statics q h
      rcases hq with (h' | h' | h') | h'
      · exact this.1 (.inl (by unfold InRange topoBytes at *; omega))
      · exact this.1 (.inr (.inl (by unfold InRange poolStaticBytes at *; omega)))
      · exact this.2 h'
      · exact this.1 (.inr (.inr h'))
    · exact (hreads _ hpr).1 (hf.out_stack h).1
  -- the pool's memory with one thread: kept
  have pmKeep : ¬ 2 ≤ c.X.T → ∀ q, PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
      st.data.dmem.get? q = d0.dmem.get? q := fun h2 q hq ↦ by
    have hpr : PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem q := .inl hq
    refine keep q ?_ (hreads q hpr).2 ?_
    · rintro (rfl | h | ⟨h2', -⟩ | h)
      · exact hPP.itApart (hit ▸ hq)
      · exact (hreads _ hpr).1 (hf.frame_stk h)
      · exact h2 h2'
      · exact (hreads _ hpr).1 (hf.out_stack h).1
    · rintro (h | h | ⟨i, hi, hl⟩)
      · exact hPP.own q hq h
      · exact not_isNone_of_isSome (poolReady_reads_mapped h0 hpr) h
      · exact lineOff i hi q hl hq
  have arrEq : ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → st.data.dmem.get? q = d0.dmem.get? q := fun q hq ↦ by
    by_cases h2 : 2 ≤ c.X.T
    · exact hE.arr h2 q hq
    · exact pmKeep h2 q (.inr (.inl hq))
  have hpmEq := poolMem_congr (p := c.X.p) arrEq
  have ownPM : ∀ q, PoolMem c.X.p c.X.wp c.X.T d0.dmem q → ¬ σ'.own q := fun q hq ho ↦ by
    rcases hown q ho with h | h | ⟨i, hi, hl⟩
    · exact hPP.own q hq h
    · exact not_isNone_of_isSome (poolReady_reads_mapped h0 (.inl hq)) (isNone_of_kept hE.k1 h)
    · exact lineOff i hi q hl hq
  -- a `SCRATCH` cell's byte: none the publication or the join writes
  have cellPub : ∀ i < c.X.T, ∀ j < scratchCellBytes,
      ¬ PubSet K c d0 (scratchCell (c.X.tbs i) c.X.off + BitVec.ofNat 64 j) := fun i hi j hj hq ↦ by
    have hin := inRange_of_lt (scratchCell (c.X.tbs i) c.X.off) hj
    have hpr : PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem
        (scratchCell (c.X.tbs i) c.X.off + BitVec.ofNat 64 j) := .inr (.inr (.inr (.inr (.inr ⟨i, hi, hin⟩))))
    rcases hq with h | h | ⟨-, h⟩ | h
    · exact (hcell i hi _ hin).1 h
    · exact (hreads _ hpr).1 (hf.frame_stk h)
    · exact (hcell i hi _ hin).2 h
    · exact (hreads _ hpr).1 (hf.out_stack h).1
  obtain ⟨w0, hw0, hlt⟩ := h0.2.2.1
  refine ⟨RtAt.of_same hrt' hE.k3 hE.s3 (fun q hq ↦ (pubOff q hq).1)
      (fun l hl i hi hq ↦ (pubOff _ hq).2 l hl i hi (inRange_self _)),
    fun b hb hns _ ↦ hlive b hb fun i hi he ↦ hns (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩),
    ⟨TopologyAt.of_agree h0.1 fun i hi ↦ statKeep _ (.inl (.inl (inRange_of_lt _ hi))), ?_,
      ⟨w0, hw0.of_agree fun i hi ↦ statKeep _ (.inr (inRange_of_lt _ hi)), hlt⟩,
      fun i hi ↦ ⟨(htls' i hi).1.of_sameOutside hE.k3 hE.s3 fun j hj _ ↦ cellPub i hi j hj,
        (htls' i hi).2.1, (htls' i hi).2.2.1, (htls' i hi).2.2.2⟩,
      poolOffLive_of_new h0.2.2.2.2 hPP.own (fun q hq ↦ poolReady_reads_mapped h0 (.inl hq))
        (fun q hq ↦ (hpmEq q).mp hq) fun b hb hnb q hq hin ↦ ?_⟩,
    fun q hq ↦ (hpmEq q).mp hq, fun i hi q hq ↦ .inl (rtm q (hln i hi q hq)),
    fun b hb hnb q hq ↦ .inl (rtm q (hnew b hb hnb q hq)), fun q hq ↦ ?_⟩
  · by_cases h2 : 2 ≤ c.X.T
    · exact PoolPre.of_pool hPP (hE.pool h2) (hE.arr h2) ownPM
    · exact PoolPre.of_agree hPP (fun q hq ↦ hq.elim (pmKeep h2 q) fun h ↦ statKeep q (.inl h)) ownPM
  · rcases hnew b hb hnb q hin with h | h | ⟨i, hi, hl⟩
    · exact .inl h
    · exact .inr (isNone_of_kept hE.k1 h)
    · exact absurd hq (lineOff i hi q hl)
  · rcases hown q hq with h | h | ⟨i, hi, hl⟩
    · exact .inl h
    · exact .inr (.inl (isNone_of_kept hE.k1 h))
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hl⟩)

end

end

end ProverAsm.Layout.TableFill
