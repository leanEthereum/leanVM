module

public import ProverX64V3Clmul.Mle.MleEval.Ret
public import ProverX64V3Clmul.Mle.MleEval.PathA
public import ProverX64V3Clmul.Mle.MleEval.Rows
public import ProverX64V3Clmul.Runtime.Live

/-!
# `mle_eval`'s run with three or more coordinates: the bookkeeping

With three or more coordinates `mle_eval` calls `packed_eq`, which may dispatch (`fill_eq_table`),
then `malloc`, `fold_ladder` and `free`. `CRun` is the run's state at `m` from the entry `m0`, as
`FillTab.Mid` is `fill_eq_table`'s: a `Frame` from the entry that writes the stack, the result, the
dispatch's bytes and bytes the runtime owned or that were unmapped (`WC`), and gives the runtime the
old scratch lines and those bytes (`FillTab.Gf`); the live blocks of a byte kept but the old
lines; the new lines made of the memory the runtime could change; the dispatch's state
(`DispAt`) with the lines `Lc`; the workers' array as `CallSince` says.

- `CRun.step`: a later call or walk, whose writes and gifts miss the dispatch's shared bytes.
- `CRun.agree_area`: a region of the entry apart from the result is the entry's.
- `CRun.post`: `mle_eval_par`'s return (`MleEvalParPost`) at the end, no block left newly live.
- `mleValue_ge3`, `rowVal_eq`: the value, rows of `dot_base` against `packed_eq`'s weights folded
  by `fold_ladder`.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime hiding Disp
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPost mleRegions mleValue)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt DispParts mleDisp Born Gf)

@[expose] public section

/-- What the run from the entry `m0` may write: the stack, the result, the dispatch's bytes, and
bytes the runtime owned or that were unmapped at the entry (`Born`: `malloc`'s blocks). -/
def WC [Kraken.Labels] (S : Nat) (σ : RtState) (X : Disp) (L0 : Nat → BitVec 64 × Nat) (m0 : MachineData)
    (q : BitVec 64) : Prop :=
  scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q ∨ X.W L0 m0.dmem q ∨ Born σ m0 q

/-- **The run's state at `m`** from the entry `m0`, the runtime at `σc`, the scratches' lines `Lc`. -/
structure CRun [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (L0 : Nat → BitVec 64 × Nat) (m0 : MachineData) (σc : RtState) (Lc : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop where
  frame : Frame rt σ σc (WC S σ X L0 m0) (Gf σ X L0 m0) m0 m
  live : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (L0 i)) → b ∈ σc.live
  newLines : ∀ i < X.T, ∀ q, InRange (lineBlock (Lc i)).1 (lineBlock (Lc i)).2 q →
    RtMem σ X.T L0 m0.dmem q
  disp : DispAt X σc Lc m.dmem
  since : 2 ≤ X.T → CallSince X.T X.p X.wp [] σ L0 m0.dmem σc Lc m.dmem
  hole : HoleKept m0 m

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc σc' : RtState} {X : Disp}
  {L0 Lc : Nat → BitVec 64 × Nat} {m0 m m' : MachineData}

/-- The workers' entries at `m`, in terms of `m0`'s. -/
theorem CRun.started (C : CRun rt S σ X L0 m0 σc Lc m) (hT : 2 ≤ X.T) : X.Started m0.dmem m.dmem :=
  .of_since (C.since hT) ((C.since hT).threads.2.symm.trans C.disp.thr)

/-- A byte the runtime owns, or unmapped, during the run was the runtime's, unmapped or an old line
at the entry. -/
theorem CRun.gf (C : CRun rt S σ X L0 m0 σc Lc m) {q : BitVec 64}
    (h : σc.own q ∨ (m.dmem.get? q).isNone) : Gf σ X L0 m0 q := by
  rcases h with h | h
  · rcases C.frame.2.2.2.2.1 q h with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact h
  · rcases C.frame.none_at h with (h | h) | h
    · exact .inr (.inl h)
    · exact h
    · exact .inr (.inr h)

/-- The old lines and `Born` are among the run's writes. -/
theorem wc_of_gf {q : BitVec 64} (h : Gf σ X L0 m0 q) : WC S σ X L0 m0 q := by
  rcases h with h | h
  · exact .inr (.inr (.inl (.inr (.inr h))))
  · exact .inr (.inr (.inr h))

/-- **A byte mapped at the entry**, not the runtime's and not written by the dispatch, stays mapped. -/
theorem CRun.kept_at (C : CRun rt S σ X L0 m0 σc Lc m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ X.W L0 m0.dmem q) : (m.dmem.get? q).isSome :=
  KeccakGkr.Frame.kept_at C.frame hm ho fun hg ↦ hg.elim (fun hl ↦ hs (.inr (.inr hl))) fun hb ↦
    hb.elim ho (KeccakGkr.not_isNone_of_isSome hm)

/-- An area of the entry stays mapped. -/
theorem CRun.area_kept (C : CRun rt S σ X L0 m0 σc Lc m) {a : BitVec 64} {n : Nat}
    (hA : FillTab.Area S σ X L0 m0 a n) {i : Nat} (hi : i < n) : (m.dmem.get? (a + BitVec.ofNat 64 i)).isSome :=
  C.kept_at (hA.1 i hi) (hA.2.2.2.2 i hi).1 fun hw ↦ (hA.2.2.2.2 i hi).2 (.inl hw)

/-- **A later step**: a run from `m` whose writes are the run's, the runtime's or unmapped bytes,
and whose gifts are such bytes, missing the dispatch's shared bytes and the threads' words, which leaves
the hole alone, keeps the scratches' lines live, and takes each new block from the runtime's memory or
unmapped memory. -/
theorem CRun.step (C : CRun rt S σ X L0 m0 σc Lc m) {W G : BitVec 64 → Prop}
    (F : Frame rt σc σc' W G m m') (hhk : HoleKept m m')
    (hW : ∀ q, W q → WC S σ X L0 m0 q ∨ σc.own q ∨ (m.dmem.get? q).isNone)
    (hG : ∀ q, G q → Gf σ X L0 m0 q ∨ σc.own q ∨ (m.dmem.get? q).isNone)
    (hsh : ∀ q, X.Shared Lc m.dmem q → ¬ W q ∧ ¬ G q)
    (hlive : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (L0 i)) → b ∈ σc'.live)
    (hlines : ∀ i < X.T, 0 < (Lc i).2 → lineBlock (Lc i) ∈ σc'.live)
    (hth : ∀ i < X.T, ∀ q, ThreadWord X.tbs i q → ¬ G q)
    (hnew : ∀ b ∈ σc'.live, b ∈ σc.live ∨ ∀ q, InRange b.1 b.2 q → σc.own q ∨ (m.dmem.get? q).isNone) :
    CRun rt S σ X L0 m0 σc' Lc m' := by
  have hag : ∀ q, X.Shared Lc m.dmem q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    KeccakGkr.Frame.get_eq F (C.disp.own q hq).1 (hsh q hq).1 (hsh q hq).2 (C.disp.mapped q hq)
  have hfr : Frame rt σ σc' (WC S σ X L0 m0) (Gf σ X L0 m0) m0 m' :=
    (C.frame.trans F).mono (fun q hq ↦ hq.elim id fun hq ↦ (hW q hq).elim id fun h ↦ wc_of_gf (C.gf h))
      fun q hq ↦ hq.elim id fun hq ↦ (hG q hq).elim id C.gf
  exact ⟨hfr, hlive, C.newLines, C.disp.of_frame F hag (fun q hg hs ↦ (hsh q hs).2 hg) hth hlines hnew,
    fun hT ↦ FillTab.since_next ((C.since hT).step_to
      (hfr.1.mono fun q hq ↦ .inl (hq.elim .inl FillTab.gf_iff.mp)) (ProverX64V3Clmul.Runtime.PoolAt.array (C.disp.pool hT).pool).2
      fun q hq ↦ hag q (Disp.shared_of_workers hT hq)) hfr
      fun i hi q hq ↦ FillTab.gf_iff.mpr (C.newLines i hi q hq), C.hole.trans hhk⟩

/-- **A region of the entry, apart from the result, is the entry's** during the run. -/
theorem CRun.agree_area (C : CRun rt S σ X L0 m0 σc Lc m) {a : BitVec 64} {n : Nat}
    (hA : FillTab.Area S σ X L0 m0 a n) (hrdi : ∀ i < n, ¬ InRange (reg m0 .rdi) 24 (a + BitVec.ofNat 64 i))
    {i : Nat} (hi : i < n) : m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  obtain ⟨hm, -, hst, -, hos⟩ := hA
  obtain ⟨ho, hs⟩ := hos i hi
  have hmi := hm i hi
  refine KeccakGkr.Frame.get_eq C.frame ho (fun hw ↦ ?_) (fun hg ↦ ?_) hmi
  · rcases hw with hw | hw | hw | hw | hw
    · exact hst i hi (FillTab.scratchRet_of_scratch hw)
    · exact hrdi i hi hw
    · exact hs (.inl hw)
    · exact ho hw
    · exact KeccakGkr.not_isNone_of_isSome hmi hw
  · rcases hg with hg | hg | hg
    · exact hs (.inl (.inr (.inr hg)))
    · exact ho hg
    · exact KeccakGkr.not_isNone_of_isSome hmi hg

/-- **A read-only area of the entry, apart from the result, is the entry's** during the run: only `¬ X.W`
is needed. -/
theorem CRun.agree_areaRo (C : CRun rt S σ X L0 m0 σc Lc m) {a : BitVec 64} {n : Nat}
    (hA : FillTab.AreaRo S σ X L0 m0 a n) (hrdi : ∀ i < n, ¬ InRange (reg m0 .rdi) 24 (a + BitVec.ofNat 64 i))
    {i : Nat} (hi : i < n) : m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  obtain ⟨hm, -, hst, -, hos⟩ := hA
  obtain ⟨ho, hs⟩ := hos i hi
  have hmi := hm i hi
  refine KeccakGkr.Frame.get_eq C.frame ho (fun hw ↦ ?_) (fun hg ↦ ?_) hmi
  · rcases hw with hw | hw | hw | hw | hw
    · exact hst i hi (FillTab.scratchRet_of_scratch hw)
    · exact hrdi i hi hw
    · exact hs hw
    · exact ho hw
    · exact KeccakGkr.not_isNone_of_isSome hmi hw
  · rcases hg with hg | hg | hg
    · exact hs (.inr (.inr hg))
    · exact ho hg
    · exact KeccakGkr.not_isNone_of_isSome hmi hg

/-- **A new line's byte is memory the runtime could change** at the entry: a byte the runtime
owned or that was unmapped, or one the dispatch writes that is no fixed shared byte. -/
theorem rtMem_of_newLine {σ' : RtState} {d d' : DataMem} (hD : DispAt X σ' Lc d')
    (hsi : 2 ≤ X.T → CallSince X.T X.p X.wp [] σ L0 d σ' Lc d') {i : Nat}
    (hi : i < X.T) {q : BitVec 64} (hq : InRange (lineBlock (Lc i)).1 (lineBlock (Lc i)).2 q)
    (h : σ.own q ∨ (d.get? q).isNone ∨ X.W L0 d q) : RtMem σ X.T L0 d q := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact ((hsi h.1).lines i hi q hq).rtMem
  · exact absurd (.inr (.inl h)) (hD.linesApart i hi q hq)
  · exact .inr (.inr h)

/-- The entry's stack and return address are mapped. -/
theorem stack_mapped (hrt : RtPre rt S σ m0) {q : BitVec 64} (hq : scratchRet m0 S q) :
    (m0.dmem.get? q).isSome := by
  have := hrt.1.2.2 _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- **The entry's stack stays mapped** during the run. -/
theorem CRun.stack_kept (C : CRun rt S σ X L0 m0 σc Lc m) (hrt : RtPre rt S σ m0)
    (hsh0 : ∀ q, scratchRet m0 S q → ¬ X.Shared L0 m0.dmem q) {q : BitVec 64}
    (hq : scratchRet m0 S q) : (m.dmem.get? q).isSome :=
  C.kept_at (stack_mapped hrt hq) (hrt.2.2.2.1 q hq) fun hw ↦ hsh0 q hq (.inl hw)

/-- **The entry's stack is none of the runtime's** during the run. -/
theorem CRun.stack_own (C : CRun rt S σ X L0 m0 σc Lc m) (hrt : RtPre rt S σ m0)
    (hsh0 : ∀ q, scratchRet m0 S q → ¬ X.Shared L0 m0.dmem q) {q : BitVec 64}
    (hq : scratchRet m0 S q) : ¬ σc.own q := fun ho ↦ by
  have hm := stack_mapped hrt hq
  rcases C.frame.2.2.2.2.1 q ho with h | h | (h | h | h)
  · exact hrt.2.2.2.1 q hq h
  · exact KeccakGkr.not_isNone_of_isSome hm h
  · exact hsh0 q hq (.inl (.inr (.inr h)))
  · exact hrt.2.2.2.1 q hq h
  · exact KeccakGkr.not_isNone_of_isSome hm h

/-- **The dispatch's shared bytes are off the entry's stack** during the run. -/
theorem CRun.shared_off (C : CRun rt S σ X L0 m0 σc Lc m) (hrt : RtPre rt S σ m0)
    (hsh0 : ∀ q, scratchRet m0 S q → ¬ X.Shared L0 m0.dmem q) {q : BitVec 64}
    (hq : X.Shared Lc m.dmem q) : ¬ scratchRet m0 S q := fun hs ↦ by
  rcases Disp.shared_iff.mp hq with hf | ⟨i, hi, hl⟩
  · exact hsh0 q hs (Disp.shared_iff.mpr (.inl (Disp.fixed_since C.started hf)))
  · rcases C.newLines i hi q hl with h | h | ⟨j, hj, h⟩
    · exact hrt.2.2.2.1 q hs h
    · exact KeccakGkr.not_isNone_of_isSome (stack_mapped hrt hs) h
    · exact hsh0 q hs (.inl (.inr (.inr ⟨j, hj, h⟩)))

/-- **The runtime's precondition during the run**, `d` bytes below the entry's RSP with `T'` of its
stack. -/
theorem CRun.rtPre (C : CRun rt S σ X L0 m0 σc Lc m) (hrt : RtPre rt S σ m0)
    (hsh0 : ∀ q, scratchRet m0 S q → ¬ X.Shared L0 m0.dmem q) {T' d : Nat}
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 d) (hT : T' + d ≤ S) : RtPre rt T' σc m :=
  EqTab.RtPre.of_frame_below hrt C.frame hr hT fun q hg hs ↦ by
    rcases hg with h | h | h
    · exact hsh0 q hs (.inl (.inr (.inr h)))
    · exact hrt.2.2.2.1 q hs h
    · exact KeccakGkr.not_isNone_of_isSome (stack_mapped hrt hs) h

/-- **A walk's writes on the entry's stack** keep the run's state. -/
theorem CRun.walk (C : CRun rt S σ X L0 m0 σc Lc m) (hrt : RtPre rt S σ m0)
    (hsh0 : ∀ q, scratchRet m0 S q → ¬ X.Shared L0 m0.dmem q) {Wr : BitVec 64 → Prop}
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem Wr) (hWr : ∀ q, Wr q → scratch m0 S q) :
    CRun rt S σ X L0 m0 σc Lc m' := by
  have F : Frame rt σc σc Wr (fun _ ↦ False) m m' :=
    EqTab.frame_of_rtAt (EqTab.rtAt_of_frame C.frame) hk hs
      (fun q hq ↦ C.stack_own hrt hsh0 (FillTab.scratchRet_of_scratch (hWr q hq)))
      fun l hl i hi hq ↦ hrt.2.2.2.2.2 l hl i hi (FillTab.scratchRet_of_scratch (hWr _ hq))
  exact C.step F (HoleKept.of_sameOutside hs fun q hq ↦
      C.stack_kept hrt hsh0 (FillTab.scratchRet_of_scratch (hWr q hq)))
    (fun q hq ↦ .inl (.inl (hWr q hq))) (fun _ h ↦ h.elim)
    (fun q hq ↦ ⟨fun hw ↦ C.shared_off hrt hsh0 hq (FillTab.scratchRet_of_scratch (hWr q hw)), id⟩)
    C.live (fun i hi hpos ↦ (C.disp.tls i hi).2.1 hpos) (fun _ _ _ _ h ↦ h) fun _ hb ↦ .inl hb

omit [Kraken.Labels] in
/-- The weights read only their block. -/
theorem weightsAt_congr {d d' : DataMem} {wp : BitVec 64} {W8 : Nat}
    (hd : ∀ i < 192 * W8, d'.get? (wp + BitVec.ofNat 64 i) = d.get? (wp + BitVec.ofNat 64 i)) :
    weightsAt d' wp W8 = weightsAt d wp W8 := by
  refine List.map_congr_left fun c hc ↦ ?_
  rw [List.mem_range] at hc
  have hr : ∀ off, off + 8 ≤ 192 * W8 →
      word64 d' (wp + BitVec.ofNat 64 off) = word64 d (wp + BitVec.ofNat 64 off) := fun off h ↦ by
    have hw : wordOf d' (wp + BitVec.ofNat 64 off) 8 = wordOf d (wp + BitVec.ofNat 64 off) 8 :=
      ProverAsm.Runtime.wordOf_congr fun j hj ↦ by
        rw [FillDbl.addr_ofNat_add]; exact hd _ (by omega)
    unfold word64
    rw [hw]
  congr 1 <;> funext q <;> exact hr _ (by have := q.isLt; omega)

/-- **A byte given to the run is none of the dispatch's fixed bytes.** -/
theorem CRun.gf_not_fixed (C : CRun rt S σ X L0 m0 σc Lc m) (hd : DispAt X σ L0 m0.dmem) {q : BitVec 64}
    (hg : Gf σ X L0 m0 q) : ¬ X.Fixed m.dmem q := fun hf ↦ by
  have hf0 : X.Fixed m0.dmem q := Disp.fixed_since C.started hf
  have hsh : X.Shared L0 m0.dmem q := Disp.shared_iff.mpr (.inl hf0)
  rcases hg with ⟨i, hi, hl⟩ | hg | hg
  · exact hd.linesApart i hi q hl hf0
  · exact (hd.own q hsh).1 hg
  · exact KeccakGkr.not_isNone_of_isSome (hd.mapped q hsh) hg

/-- **A byte given to the run is none of the dispatch's shared bytes** but the new lines. -/
theorem CRun.gf_not_shared (C : CRun rt S σ X L0 m0 σc Lc m) (hd : DispAt X σ L0 m0.dmem) {q : BitVec 64}
    (hg : Gf σ X L0 m0 q) (hl : ∀ i < X.T, ¬ InRange (lineBlock (Lc i)).1 (lineBlock (Lc i)).2 q) :
    ¬ X.Shared Lc m.dmem q := fun hs ↦ by
  rcases Disp.shared_iff.mp hs with hf | ⟨i, hi, h⟩
  · exact C.gf_not_fixed hd hg hf
  · exact hl i hi h

/-- **A byte of an area of the entry is none of the dispatch's shared bytes** during the run. -/
theorem CRun.area_not_shared (C : CRun rt S σ X L0 m0 σc Lc m) {a : BitVec 64} {n : Nat}
    (hA : FillTab.Area S σ X L0 m0 a n) {i : Nat} (hi : i < n) : ¬ X.Shared Lc m.dmem (a + BitVec.ofNat 64 i) :=
  fun hs ↦ by
    obtain ⟨ho, hs0⟩ := hA.2.2.2.2 i hi
    rcases Disp.shared_iff.mp hs with hf | ⟨j, hj, h⟩
    · exact hs0 (Disp.shared_iff.mpr (.inl (Disp.fixed_since C.started hf)))
    · rcases C.newLines j hj _ h with h | h | ⟨l, hl, h⟩
      · exact ho h
      · exact KeccakGkr.not_isNone_of_isSome (hA.1 i hi) h
      · exact hs0 (.inl (.inr (.inr ⟨l, hl, h⟩)))

/-- **A byte of an area of the entry is not given to the run.** -/
theorem area_not_gf {a : BitVec 64} {n : Nat} (hA : FillTab.Area S σ X L0 m0 a n) {i : Nat} (hi : i < n) :
    ¬ Gf σ X L0 m0 (a + BitVec.ofNat 64 i) := fun hg ↦ by
  rcases hg with hg | hg | hg
  · exact (hA.2.2.2.2 i hi).2 (.inl (.inr (.inr hg)))
  · exact (hA.2.2.2.2 i hi).1 hg
  · exact KeccakGkr.not_isNone_of_isSome (hA.1 i hi) hg

/-- A read-only area's byte is none of the run's `Gf` bytes. -/
theorem areaRo_not_gf {a : BitVec 64} {n : Nat} (hA : FillTab.AreaRo S σ X L0 m0 a n) {i : Nat} (hi : i < n) :
    ¬ Gf σ X L0 m0 (a + BitVec.ofNat 64 i) := fun hg ↦ by
  rcases hg with hg | hg | hg
  · exact (hA.2.2.2.2 i hi).2 (.inr (.inr hg))
  · exact (hA.2.2.2.2 i hi).1 hg
  · exact KeccakGkr.not_isNone_of_isSome (hA.1 i hi) hg

/-- **A block live at the entry, of a byte and no old line, does not start at a byte given to the run**:
live blocks are apart, the old lines live. -/
theorem live_not_gf (hrt : RtPre rt S σ m0) (hd : DispAt X σ L0 m0.dmem) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hpos : 0 < b.2) (hl : ∀ i < X.T, b ≠ lineBlock (L0 i)) :
    ¬ Gf σ X L0 m0 b.1 := fun hg ↦ by
  have hla := hrt.2.2.1
  have hb0 : InRange b.1 b.2 b.1 := by
    have := FillTab.inRange_add_of_lt (a := b.1) hpos
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  rcases hg with ⟨i, hi, h⟩ | hg | hg
  · have hpi : 0 < (L0 i).2 := by
      unfold InRange lineBlock lineBytes at h; simp only at h
      rcases Nat.eq_zero_or_pos (L0 i).2 with h0 | h0
      · rw [h0] at h; omega
      · exact h0
    have hli := (hd.tls i hi).2.1 hpi
    exact not_both_of_apart (pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) hla.2.1 hb hli (hl i hi))
      (hla.2.2 _ hb).2.1 (hla.2.2 _ hli).2.1 hb0 h
  · have := hla.1 b hb 0 hpos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this hg
  · have := (hla.2.2 b hb).1 0 hpos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact KeccakGkr.not_isNone_of_isSome this hg

/-- **The return**, at the end of the run with no block newly live (every live block of a byte,
`LivePos`): `mle_eval_par`'s (`MleEvalParPost`). -/
theorem CRun.post {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {rs ts ro : List (BitVec 64 × Nat)} {table : List K} {point : List E}
    (hP : DispParts rt S σ T pool wp cell sc rs ts ro m0) (hrdi : (reg m0 .rdi, 24) ∈ rs)
    (C : CRun rt S σ (mleDisp T pool wp cell sc σ.thr) sc.lines m0 σc Lc m) (hpos : LivePos σ)
    (hnl : NewLiveIn σ σc T sc.lines Lc [])
    (hsv : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r) (hdf : m.df = false)
    (hval : BytesAt m.dmem (reg m0 .rdi) (mleValue table point).toBytes) :
    MleEvalParPost rt S σ T pool wp cell sc table point m0 m := by
  have hf := FillTab.Frame.drop_born (C.frame.mono
    (W' := fun q ↦ (scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q ∨
      (mleDisp T pool wp cell sc σ.thr).W sc.lines m0.dmem q) ∨ Born σ m0 q)
    (fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inr (.inr hq))
      · exact .inr hq) fun _ h ↦ h)
  have hin : WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 := by
    have := C.disp.pub.inTask
    rwa [FillTab.mleDisp_it] at this
  exact hP.post hrdi hf (fun q hq ↦ hq) (fun q hq ↦ hq)
    (SavedOff.of hsv (C.frame.1.mono fun _ h ↦ h.elim .inl FillTab.gf_iff.mp)) hdf
    (live_of_pos hpos C.live) C.disp C.since C.newLines
    (fun b hb hc ↦ (hnl b hb hc).resolve_left (by simp)) C.hole hin hval

end

/-! ## The value -/

public section

/-- **With three or more coordinates**, the value is `fold_ladder` of the rows' `dot_base`s
against `packed_eq`'s weights of the first `L = min(|point|, 10)` coordinates. -/
theorem mleValue_ge3 (table : List K) (point : List E) (h3 : 3 ≤ point.length) :
    mleValue table point = ProverAsm.Mle.foldLadder
      (fun h ↦ ProverAsm.Mle.dotBase (ProverAsm.Mle.packedEq 0 (point.take (min point.length 10)))
        fun l ↦ (padA table point.length).getD (h * 2 ^ min point.length 10 + l) 0)
      (2 ^ point.length / 2 ^ min point.length 10) (point.drop (min point.length 10)) := by
  rw [mleValue_eq, ProverAsm.Mle.mleEval.eq_def, ite_eq_right (by omega)]
  have hsz : (padA table point.length).size = 2 ^ point.length := by simp [padA]
  show ProverAsm.Mle.foldLadder _ ((padA table point.length).size / _) _ = _
  rw [hsz]
  rfl

/-- **A row's value is `dot_base` against `packed_eq`'s weights**: the weights at `wp` those of
`r`, the row's `P = 8 W8` words those of `tab`. -/
theorem rowVal_eq {d : DataMem} {wp tp : BitVec 64} {P W8 h : Nat} {r : List E} {tab : Nat → K}
    (hW : weightsAt d wp W8 = ProverAsm.Mle.packedEq 0 r)
    (hk : ∀ c < W8, ∀ q < 8, word64 d (tp + BitVec.ofNat 64 (8 * (h * P + 8 * c + q))) =
      (tab (h * P + 8 * c + q)).lane.toBitVec) :
    rowVal d wp tp P W8 h = ProverAsm.Mle.dotBase (ProverAsm.Mle.packedEq 0 r) fun l ↦ tab (h * P + l) := by
  have hl : (weightsAt d wp W8).length = W8 := by simp [weightsAt]
  unfold rowVal ProverAsm.Mle.dotBase
  rw [← hW, hl]
  congr 3
  unfold ksRow
  refine List.map_congr_left fun c hc ↦ funext fun q ↦ ?_
  rw [hk c (List.mem_range.mp hc) q.val q.isLt, Nat.add_assoc]

end

end ProverX64V3Clmul.Mle.MleEval
