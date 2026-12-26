module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.CallPost
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# The workers' scratches after the pool's setup

The first dispatch sets the pool up (`PoolInitSpec`): it creates the `T - 1` worker threads, each
with its block of thread-local storage, whose `SCRATCH` holds the scratch a thread starts with
(`WorkersFresh`). The dispatcher's own scratch is where its earlier passes left it. Together they
are the workers' scratches that a later dispatch's job names (`TlsScratch`): `tlsScratch_of_poolInit`
proves it from the setup's postcondition, given that the dispatcher's scratch is data memory the
runtime does not own, off the scratch stack and off `POOL` (which the setup writes).

The code writes the `SCRATCH` cells and calls through the GOT, so `drain`'s contract and `PoolReady`
ask that the cells be apart from the runtime's GOT slots (`CellsGot`). It is a condition on the cells'
addresses alone, proved once where the cells are placed; a dispatch keeps it (`CellsGot.of_rtStep`).
After the setup, `cellsGot_of_poolInit` gives it: a worker's cell was the runtime's or unmapped, and
no GOT slot is (`GotSlots`). At the entry, `ProverAsm.EntryChain` gives it from the entry's premises.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- A word survives a change of memory outside `R`, if none of its mapped bytes is in `R`. -/
theorem WordAt.of_sameOutside {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {n v : Nat}
    (h : WordAt d a n v) (hs : SameOutside d d' R)
    (hr : ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome → ¬ R (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v :=
  h.of_agree fun i hi ↦ hs _ (hr i hi (h.1 i hi))

private theorem at_offset {a : BitVec 64} {n i : Nat} (h : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- **A scratch survives a change of memory outside `R`** that keeps the cell's and the lines' bytes mapped, if no
mapped byte of its cell is in `R`. -/
theorem ScratchAt.of_inScratch {d d' : DataMem} {R : BitVec 64 → Prop} {cell : BitVec 64}
    {line : BitVec 64 × Nat} (h : ScratchAt d cell line)
    (hk : ∀ q, InScratch cell line q → (d.get? q).isSome → (d'.get? q).isSome) (hs : SameOutside d d' R)
    (hr : ∀ i < scratchCellBytes,
      (d.get? (cell + BitVec.ofNat 64 i)).isSome → ¬ R (cell + BitVec.ofNat 64 i)) :
    ScratchAt d' cell line := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, ⟨s, h32, hs32⟩, hal, hnw, hmap, hcm, hcnw⟩ := h
  have off : ∀ k n, k + n ≤ scratchCellBytes → ∀ i < n,
      (d.get? (cell + BitVec.ofNat 64 k + BitVec.ofNat 64 i)).isSome →
        ¬ R (cell + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := fun k n hkn i hi hm ↦ by
    rw [add_ofNat_add] at hm ⊢
    exact hr _ (by omega) hm
  have h0' : ∀ i < 8, (d.get? (cell + BitVec.ofNat 64 i)).isSome → ¬ R (cell + BitVec.ofNat 64 i) :=
    fun i hi ↦ hr i (by unfold scratchCellBytes; omega)
  exact ⟨h0.of_sameOutside hs h0', h8.of_sameOutside hs (off 8 8 (by decide)),
    h16.of_sameOutside hs (off 16 8 (by decide)),
    ⟨len, h24.of_sameOutside hs (off 24 8 (by decide)), hlen⟩,
    ⟨s, h32.of_sameOutside hs (off 32 1 (by decide)), hs32⟩, hal, hnw,
    fun i hi ↦ hk _ (.inr (at_offset hi)) (hmap i hi), fun i hi ↦ hk _ (.inl (at_offset hi)) (hcm i hi), hcnw⟩

/-- `ScratchAt.of_inScratch` for a run that states what it keeps with `rtRel Rk`: no byte of the scratch is in `Rk`. -/
theorem ScratchAt.of_sameOutside_rt {d d' : DataMem} {R Rk : BitVec 64 → Prop} {cell : BitVec 64}
    {line : BitVec 64 × Nat} (h : ScratchAt d cell line)
    (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel Rk) d d') (hs : SameOutside d d' R)
    (hr : ∀ i < scratchCellBytes,
      (d.get? (cell + BitVec.ofNat 64 i)).isSome → ¬ R (cell + BitVec.ofNat 64 i))
    (hR : ∀ q, InScratch cell line q → ¬Rk q) : ScratchAt d' cell line :=
  h.of_inScratch (fun q hq hm ↦ hk.getRt (hR q hq) hm) hs hr

/-- `ScratchAt.of_inScratch` for a change that keeps all mapped memory mapped. -/
theorem ScratchAt.of_sameOutside {d d' : DataMem} {R : BitVec 64 → Prop} {cell : BitVec 64}
    {line : BitVec 64 × Nat} (h : ScratchAt d cell line) (hk : Kept d d') (hs : SameOutside d d' R)
    (hr : ∀ i < scratchCellBytes,
      (d.get? (cell + BitVec.ofNat 64 i)).isSome → ¬ R (cell + BitVec.ofNat 64 i)) :
    ScratchAt d' cell line :=
  h.of_inScratch (fun q _ ↦ hk q) hs hr

/-- The scratch a thread starts with holds no lines. -/
theorem not_inScratch_empty_lines {p : BitVec 64} :
    ¬ InRange (lineBlock scratchEmpty).1 (lineBlock scratchEmpty).2 p := by
  simp [InRange, lineBlock, scratchEmpty]

/-- A byte of `n` bytes that hold no byte of a GOT slot is none. -/
theorem GotApart.at_byte [Kraken.Labels] {a q : BitVec 64} {n : Nat} (h : GotApart a n)
    (hq : InRange a n q) : GotApart q 1 := fun l hl i hi hr ↦ by
  have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hr; bv_omega
  exact h l hl i hi (e ▸ hq)

/-- Bytes that are each no byte of a GOT slot hold none. -/
theorem GotApart.of_bytes [Kraken.Labels] {a : BitVec 64} {n : Nat}
    (h : ∀ q, InRange a n q → GotApart q 1) : GotApart a n := fun l hl i hi hr ↦
  h _ hr l hl i hi (by simp [InRange])

/-- **A dispatch keeps the cells apart from the GOT slots**: `CellsGot` speaks of the workers `T`, their
blocks `tbs` and the offset `off` alone, and a dispatch (`RtStep`) runs on the same ones. -/
theorem CellsGot.of_rtStep [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} (h : CellsGot T tbs off)
    (_ : RtStep rt T tbs off σ lines σ' lines' m m') : CellsGot T tbs off := h

/-- A byte that the runtime owns or that is unmapped is no byte of a GOT slot. -/
theorem gotApart_of_ownOrNone [Kraken.Labels] {σ : RtState} {d : DataMem} {q : BitVec 64}
    (hg : GotSlots σ d) (h : σ.own q ∨ (d.get? q).isNone) : GotApart q 1 := by
  intro l hl k hk hr
  have e : gotAddr l + BitVec.ofNat 64 k = q := by unfold InRange at hr; bv_omega
  rcases h with h | h
  · exact (hg.1 l hl).2.2 k hk (e ▸ h)
  · have hm := (hg.1 l hl).1.1 k hk
    rw [e, Option.isNone_iff_eq_none.mp h] at hm
    cases hm

/-- **The workers' `SCRATCH` cells after the pool's setup are apart from the GOT slots**: worker `0`'s
is the dispatcher's (`h0`, with its `WORKER_ID` word, `h0w`), and a new worker's lies in bytes that the runtime owned or
that were unmapped when the setup was called (`WorkersFresh`), where the GOT slots were neither (`GotSlots`). -/
theorem cellsGot_of_poolInit [Kraken.Labels] {S T off : Nat} {σ σ' : RtState}
    {p wp tb : BitVec 64} {tbs : Nat → BitVec 64} {m m' : MachineData}
    (h0 : GotApart (scratchCell tb off) scratchCellBytes)
    (h0w : ∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q → GotApart q 1) (hg : GotSlots σ m.dmem)
    (hw : WorkersFresh S σ σ' p wp T tbs off m m') :
    CellsGot T (fun i ↦ if i = 0 then tb else tbs i) off := fun i hi ↦ by
  by_cases hi0 : i = 0
  · subst hi0
    exact ⟨h0, fun q hq ↦ hq.elim (h0w q) fun h ↦ absurd h.1 (Nat.lt_irrefl 0)⟩
  · have hw := (hw i (Nat.pos_of_ne_zero hi0) hi).2
    unfold ThreadWord
    simp only [hi0, ↓reduceIte]
    exact ⟨GotApart.of_bytes fun q hq ↦ gotApart_of_ownOrNone hg (hw.1 q hq).1,
      fun q hq ↦ gotApart_of_ownOrNone hg (hw.2.1 q hq).1⟩

/-- **The workers' scratches after the pool's setup**: worker `0` is the dispatcher, with its
scratch at `tb`'s `SCRATCH` holding `line0`, apart from its cell, and worker `i > 0` has the fresh
scratch of `WorkersFresh`; the threads are those that the setup's end names (`hthr`). The dispatcher's cell and `WORKER_ID`
word are none of the runtime's at the call, nor given (`G`), and in no block live after it (`hapart`, `hword`, `hlive`). -/
theorem tlsScratch_of_poolInit [Kraken.Labels] {rt : Runtime} {S T off : Nat} {σ σ' : RtState}
    {p wp tb : BitVec 64} {tbs : Nat → BitVec 64} {m m' : MachineData} {line0 : BitVec 64 × Nat} {G : BitVec 64 → Prop}
    (hpost : RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ' G m m')
    (hthr : ∀ i < T, σ'.tls i = if i = 0 then tb else tbs i) (hkl : KeepsLive σ σ')
    (hw : WorkersFresh S σ σ' p wp T tbs off m m')
    (hs : ScratchAt m.dmem (scratchCell tb off) line0)
    (hl : 0 < line0.2 → lineBlock line0 ∈ σ.live)
    (hcl : ∀ q, InRange (scratchCell tb off) scratchCellBytes q →
      ¬ InRange (lineBlock line0).1 (lineBlock line0).2 q)
    (hapart : ∀ q, InScratch (scratchCell tb off) line0 q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratch m S q ∧ ¬ G q)
    (hword : ∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ G q ∧ ¬ InRange (scratchCell tb off) scratchCellBytes q)
    (hlive : ∀ q, InRange (scratchCell tb off) scratchCellBytes q ∨ InRange (tb + addrOf workerIdDtpoffLabel) 8 q →
      ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q) :
    TlsScratch σ' T (fun i ↦ if i = 0 then tb else tbs i) off
      (fun i ↦ if i = 0 then line0 else scratchEmpty) m'.dmem := by
  have hk : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → (m'.dmem.get? q).isSome := fun q hm ho ↦ hpost.call.mapped hm ho id
  obtain ⟨-, -, -, hso, hown', -⟩ := hpost
  -- A byte of the dispatcher's scratch is in no worker's cell.
  have h0w : ∀ j, 0 < j → j < T → ∀ q, InScratch (scratchCell tb off) line0 q →
      ¬ InRange (scratchCell (tbs j) off) scratchCellBytes q := fun j hj hjT q hq hc ↦ by
    obtain ⟨hm, hown, -, -⟩ := hapart q hq
    rcases ((hw j hj hjT).2.1 q hc).1 with h | h
    · exact hown h
    · simp only [Option.isNone_iff_eq_none] at h
      rw [h] at hm
      cases hm
  intro i hi
  have ht := hthr i hi
  by_cases hi0 : i = 0
  · subst hi0
    unfold ThreadWord
    simp only [↓reduceIte] at ht ⊢
    refine ⟨hs.of_inScratch (fun q hq hm ↦ hk q hm (hapart q hq).2.1) hso fun k hk' hm ↦ ?_, fun h ↦ hkl _ (hl h),
      fun j hj hij q hq ↦ ?_, fun q hq ↦ ⟨fun h ↦ ?_, hcl q hq⟩, ht, fun q hq ↦ ?_,
      fun q hq ↦ hlive q (hq.imp_right fun h ↦ h.resolve_right fun h ↦ absurd h.1 (Nat.lt_irrefl 0))⟩
    · unfold scratchCellBytes at hk'
      obtain ⟨-, hown, hsc, hpl⟩ := hapart (scratchCell tb off + BitVec.ofNat 64 k)
        (.inl (by unfold InRange scratchCellBytes; bv_omega))
      rintro (h | h | h | h)
      · exact hown h
      · exact hsc h
      · exact hpl h
      · simp only [Option.isNone_iff_eq_none] at h
        rw [h] at hm
        cases hm
    · simp only [Ne.symm hij, ↓reduceIte]
      intro h
      rcases h with h | h
      · exact h0w j (Nat.pos_of_ne_zero (Ne.symm hij)) hj q hq h
      · exact not_inScratch_empty_lines h
    · obtain ⟨hm, hown, -, hpl⟩ := hapart q (.inl hq)
      rcases hown' q h with h | h | h
      · exact hown h
      · simp only [Option.isNone_iff_eq_none] at h
        rw [h] at hm
        cases hm
      · exact hpl h
    · obtain ⟨hm, hown, hG, hc⟩ := hword q (hq.resolve_right fun h ↦ absurd h.1 (Nat.lt_irrefl 0))
      refine ⟨hk q hm hown, fun h ↦ ?_, fun j hj ↦ ?_⟩
      · rcases hown' q h with h | h | h
        · exact hown h
        · simp only [Option.isNone_iff_eq_none] at h
          rw [h] at hm
          cases hm
        · exact hG h
      · by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte]
          exact hc
        · simp only [hj0, ↓reduceIte]
          intro h
          rcases ((hw j (Nat.pos_of_ne_zero hj0) hj).2.1 q h).1 with h | h
          · exact hown h
          · simp only [Option.isNone_iff_eq_none] at h
            rw [h] at hm
            cases hm
  · unfold ThreadWord
    simp only [hi0, ↓reduceIte] at ht ⊢
    have hpos : 0 < i := Nat.pos_of_ne_zero hi0
    refine ⟨(hw i hpos hi).1, fun h ↦ absurd h (by simp [scratchEmpty]), fun j hj hij q hq ↦ ?_,
      fun q hq ↦ ⟨((hw i hpos hi).2.1 q hq).2.1, not_inScratch_empty_lines⟩, ht, fun q hq ↦ ?_, (hw i hpos hi).2.2.2⟩
    · have hq' : InRange (scratchCell (tbs i) off) scratchCellBytes q :=
        Or.resolve_right hq not_inScratch_empty_lines
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte]
        exact fun h ↦ h0w i hpos hi q h hq'
      · simp only [hj0, ↓reduceIte]
        intro h
        rcases h with h | h
        · exact ((hw i hpos hi).2.1 q hq').2.2.2.2 j (Nat.pos_of_ne_zero hj0) hj (Ne.symm hij) h
        · exact not_inScratch_empty_lines h
    -- A thread's word: the setup's, so not the dispatcher's cell, which was mapped and not the runtime's.
    · obtain ⟨hf, hm, hown, -, -, hc⟩ := (hw i hpos hi).2.2.1 q hq
      refine ⟨hm, hown, fun j hj ↦ ?_⟩
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte]
        intro h
        obtain ⟨hm0, hown0, -, -⟩ := hapart q (.inl h)
        rcases hf with h | h
        · exact hown0 h
        · simp only [Option.isNone_iff_eq_none] at h
          rw [h] at hm0
          cases hm0
      · simp only [hj0, ↓reduceIte]
        exact hc j (Nat.pos_of_ne_zero hj0) hj

/-- **The dispatcher's `WORKER_ID` after the pool's setup** (`PoolReadyCore`'s `WORKER_ID` clause): its word at `cell`
holds `0` when the setup is called (`WORKER_ID`'s const initializer, `crates/prover/parallel/src/lib.rs:50`, its `.tbss`
word in the pinned asm; only `worker_main` sets it, and the dispatcher is no pool worker). The setup changes only what it is
given (`G`: `POOL`'s 16 bytes and std's statics), the runtime's memory, the scratch stack and unmapped memory (`RtPost`, from
the entry's state with the threads that the setup names, as `PoolInitSpec` states it), so the word still holds `0`. -/
theorem workerId_of_poolInit [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState}
    {cell : BitVec 64} {m m' : MachineData} {G : BitVec 64 → Prop}
    (hpost : RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ' G m m') (hw : WordAt m.dmem cell 8 0)
    (hapart : ∀ i < 8, ¬ σ.own (cell + BitVec.ofNat 64 i) ∧ ¬ scratch m S (cell + BitVec.ofNat 64 i) ∧
      ¬ G (cell + BitVec.ofNat 64 i)) :
    WordAt m'.dmem cell 8 0 := by
  refine hw.of_sameOutside hpost.2.2.2.1 fun i hi hm ↦ ?_
  obtain ⟨hown, hsc, hG⟩ := hapart i hi
  rintro (h | h | h | h)
  · exact hown h
  · exact hsc h
  · exact hG h
  · simp only [Option.isNone_iff_eq_none] at h
    rw [h] at hm
    cases hm

end

end ProverAsm.Runtime
