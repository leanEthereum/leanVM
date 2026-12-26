module

public import ProverX64V3Clmul.Ntt.Transpose.Register

/-!
# `transpose_lane_major`'s task closure: the scratch while a tile borrows it

From `.L…_13` to the tile's end the closure holds `SCRATCH`'s `RefCell` borrowed: its flag is `-1`,
not the `0` of `ScratchAt`, and its length and lines change. `ScratchF` is `ScratchAt` with the flag
`f` and the length `len` named; `RtIn x d l len f` is `RtNow` with worker `0`'s scratch so, its lines
`l` (`rtNow_iff`: `RtNow` is `RtIn` with the flag `0`).

`RtIn.frame'`: a write on the call's stack, in the lines or in the cell keeps it, given the cell's
words after the write; `RtIn.frame` when the write misses the cell.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp.Run (inRange_one)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **A scratch with its flag and length named**: `ScratchAt` with the borrow flag `f` and the
length `len`. -/
def ScratchF (d : DataMem) (cell : BitVec 64) (line : BitVec 64 × Nat) (f len : Nat) : Prop :=
  WordAt d cell 8 f ∧ WordAt d (cell + 8#64) 8 line.2 ∧ WordAt d (cell + 16#64) 8 line.1.toNat ∧
    (WordAt d (cell + 24#64) 8 len ∧ len ≤ line.2) ∧
    (∃ s, WordAt d (cell + 32#64) 1 s ∧ (s = 0 ∨ s = 1)) ∧
    line.1.toNat % lineBytes = 0 ∧ NoWrap line.1 (lineBytes * line.2) ∧
    Mapped d line.1 (lineBytes * line.2) ∧ Mapped d cell scratchCellBytes ∧ NoWrap cell scratchCellBytes

/-- The workers' lines with worker `0`'s `l`. -/
def lines0 (x : Ctx) (l : BitVec 64 × Nat) : Nat → BitVec 64 × Nat := Function.update x.lines 0 l

/-- The facts of `RtNow` that do not read memory: `TlsScratch`'s but `ScratchAt`, `RtStep`'s from its
third, the runtime's memory outer or unmapped at the entry. -/
def RtFacts [Kraken.Labels] (x : Ctx) (σ : RtState) (l : BitVec 64 × Nat) : Prop :=
  (∀ i < x.T, (0 < (lines0 x l i).2 → lineBlock (lines0 x l i) ∈ σ.live) ∧
    (∀ j < x.T, i ≠ j → ∀ p, InScratch (scratchCell (x.tbs i) x.off) (lines0 x l i) p →
      ¬ InScratch (scratchCell (x.tbs j) x.off) (lines0 x l j) p) ∧
    ∀ p, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p →
      ¬ σ.own p ∧ ¬ InRange (lineBlock (lines0 x l i)).1 (lineBlock (lines0 x l i)).2 p) ∧
  (∀ i < x.T, ∀ p, InRange (lineBlock (lines0 x l i)).1 (lineBlock (lines0 x l i)).2 p →
      RtMem x.σ0 x.T x.lines x.m0.dmem p) ∧
    (∀ b ∈ x.σ0.live, (∀ i < x.T, b ≠ lineBlock (x.lines i)) → b ∈ σ.live) ∧
    (∀ p, σ.own p → x.σ0.own p ∨ (x.m0.dmem.get? p).isNone ∨
      ∃ i < x.T, InRange (lineBlock (x.lines i)).1 (lineBlock (x.lines i)).2 p) ∧
    (∀ b ∈ σ.live, b ∉ x.σ0.live → ∀ p, InRange b.1 b.2 p → RtMem x.σ0 x.T x.lines x.m0.dmem p) ∧
    ∀ p, σ.own p → x.Out p ∨ Unm x.m0 p

/-- What `RtNow` says beside `ScratchAt` and `RtFacts`: `TlsScratch`'s clauses on each thread's block and words, the
threads those of the entry (`RtStep`), the hole left alone. -/
def Threads [Kraken.Labels] (x : Ctx) (d : DataMem) (σ : RtState) : Prop :=
  (∀ i < x.T, σ.tls i = x.tbs i ∧
    (∀ p, ThreadWord x.tbs i p → (d.get? p).isSome ∧ ¬ σ.own p ∧
      ∀ j < x.T, ¬ InRange (scratchCell (x.tbs j) x.off) scratchCellBytes p) ∧
    ∀ p, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p ∨ ThreadWord x.tbs i p →
      ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p) ∧
  SameThreads x.σ0 σ ∧ x.HoleIn d

/-- **The runtime while a tile borrows the scratch**: as `RtNow`, worker `0`'s scratch at lines `l`,
length `len` and flag `f`. -/
def RtIn [Kraken.Labels] (x : Ctx) (d : MachineData) (l : BitVec 64 × Nat) (len f : Nat) : Prop :=
  ∃ σ, RtAt x.rt σ d.dmem ∧ ScratchF d.dmem x.cell l f len ∧
    ((∀ i < x.T, 0 < i → ScratchAt d.dmem (scratchCell (x.tbs i) x.off) (x.lines i)) ∧ Threads x d.dmem σ) ∧
    RtFacts x σ l

end

public section

theorem ScratchF.of_scratchAt {d : DataMem} {c : BitVec 64} {l : BitVec 64 × Nat}
    (h : ScratchAt d c l) : ∃ len, ScratchF d c l 0 len := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hl⟩, rest⟩ := h
  exact ⟨len, h0, h8, h16, ⟨h24, hl⟩, rest⟩

theorem ScratchF.scratchAt {d : DataMem} {c : BitVec 64} {l : BitVec 64 × Nat} {len : Nat}
    (h : ScratchF d c l 0 len) : ScratchAt d c l := by
  obtain ⟨h0, h8, h16, ⟨h24, hl⟩, rest⟩ := h
  exact ⟨h0, h8, h16, ⟨len, h24, hl⟩, rest⟩

/-- A scratch survives a change of memory outside its cell that keeps mapped memory mapped. -/
theorem ScratchF.of_sameOutside {d d' : DataMem} {R : BitVec 64 → Prop} {cell : BitVec 64}
    {line : BitVec 64 × Nat} {f len : Nat} (h : ScratchF d cell line f len) (hk : Kept d d')
    (hs : SameOutside d d' R)
    (hr : ∀ i < scratchCellBytes, ¬ R (cell + BitVec.ofNat 64 i)) : ScratchF d' cell line f len := by
  obtain ⟨h0, h8, h16, ⟨h24, hlen⟩, ⟨s, h32, hs32⟩, hal, hnw, hmap, hcm, hcnw⟩ := h
  have off : ∀ k n, k + n ≤ scratchCellBytes → ∀ i < n, (d.get? (cell + BitVec.ofNat 64 k +
      BitVec.ofNat 64 i)).isSome → ¬ R (cell + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun k n hkn i hi _ ↦ by rw [add_ofNat_add]; exact hr _ (by omega)
  exact ⟨h0.of_sameOutside hs fun i hi _ ↦ hr i (by unfold scratchCellBytes; omega),
    h8.of_sameOutside hs (off 8 8 (by decide)), h16.of_sameOutside hs (off 16 8 (by decide)),
    ⟨h24.of_sameOutside hs (off 24 8 (by decide)), hlen⟩,
    ⟨s, h32.of_sameOutside hs (off 32 1 (by decide)), hs32⟩, hal, hnw, fun i hi ↦ hk _ (hmap i hi),
    fun i hi ↦ hk _ (hcm i hi), hcnw⟩

/-- A byte of a scratch's cell or lines from its base. -/
theorem inScratch_cell {c : BitVec 64} {l : BitVec 64 × Nat} {i : Nat} (hi : i < scratchCellBytes) :
    InScratch c l (c + BitVec.ofNat 64 i) := .inl (inRange_self hi)

variable [Kraken.Labels] {x : Ctx}

omit [Kraken.Labels] in
theorem lines0_zero {l : BitVec 64 × Nat} : lines0 x l 0 = l := Function.update_self ..

omit [Kraken.Labels] in
theorem lines0_ne {l : BitVec 64 × Nat} {i : Nat} (h : i ≠ 0) : lines0 x l i = x.lines i :=
  Function.update_of_ne h ..

/-- A write that keeps the mapped memory and the hole keeps the threads' facts. -/
theorem Threads.frame {d d' : DataMem} {σ : RtState} (h : Threads x d σ) (hk : Kept d d') (hh : x.HoleIn d') :
    Threads x d' σ :=
  ⟨fun i hi ↦ ⟨(h.1 i hi).1, fun p hp ↦ ⟨hk p ((h.1 i hi).2.1 p hp).1, ((h.1 i hi).2.1 p hp).2⟩, (h.1 i hi).2.2⟩,
    h.2.1, hh⟩

/-- **`RtNow` is `RtIn` with the flag `0`.** -/
theorem rtNow_iff (hx : Ok x) {d : MachineData} :
    RtNow x d ↔ ∃ l len, RtIn x d l len 0 := by
  constructor
  · rintro ⟨σ, l, ⟨hrt, hts, h3, h4, h5, h6, hth⟩, ho, hh⟩
    obtain ⟨len, hf⟩ := ScratchF.of_scratchAt (hts 0 hx.tlsT).1
    refine ⟨l, len, σ, hrt, by rw [← lines0_zero (x := x) (l := l)]; exact hf,
      ⟨fun i hi hi0 ↦ ?_, fun i hi ↦ (hts i hi).2.2.2.2, hth, hh⟩,
      fun i hi ↦ ⟨(hts i hi).2.1, (hts i hi).2.2.1, (hts i hi).2.2.2.1⟩, h3, h4, h5, h6, ho⟩
    have := (hts i hi).1
    rwa [show Function.update x.lines 0 l i = x.lines i from Function.update_of_ne (by omega) ..] at this
  · rintro ⟨l, len, σ, hrt, hf, ⟨hot, htl, hth, hh⟩, ⟨hts, h3, h4, h5, h6, ho⟩⟩
    refine ⟨σ, l, ⟨hrt, fun i hi ↦ ⟨?_, (hts i hi).1, (hts i hi).2.1, (hts i hi).2.2, htl i hi⟩, h3, h4, h5, h6, hth⟩,
      ho, hh⟩
    by_cases hi0 : i = 0
    · subst hi0
      show ScratchAt _ _ (lines0 x l 0)
      rw [lines0_zero]
      exact hf.scratchAt
    · show ScratchAt _ _ (lines0 x l i)
      rw [lines0_ne hi0]
      exact hot i hi (by omega)

/-- A byte of the call's stack is not the runtime's. -/
theorem RtFacts.stack (hx : Ok x) {σ : RtState} {l : BitVec 64 × Nat} (h : RtFacts x σ l)
    {p : BitVec 64} (hp : scratchRet x.m0 x.n p) : ¬ σ.own p := fun hown ↦ by
  rcases h.2.2.2.1 p hown with h' | h' | ⟨i, hi, h'⟩
  · exact hx.stackNotOwn hp h'
  · have := hx.stackMapped hp
    rw [Option.isNone_iff_eq_none.mp h'] at this
    cases this
  · exact hx.scratchOff i hi p (.inr h') hp

/-- **The lines' bytes**: none of the runtime's, none of its GOT slots', in no cell and no other
worker's lines. -/
theorem RtIn.linesOff {d : MachineData} {l : BitVec 64 × Nat} {σ : RtState}
    (hrt : RtAt x.rt σ d.dmem) (h : RtFacts x σ l) (h0 : 0 < x.T) {p : BitVec 64}
    (hp : InRange (lineBlock l).1 (lineBlock l).2 p) :
    ¬ σ.own p ∧ GotApart p 1 ∧ ∀ i < x.T, ¬ InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p ∧
      (i ≠ 0 → ¬ InScratch (scratchCell (x.tbs i) x.off) (x.lines i) p) := by
  have hpos : 0 < l.2 := by
    unfold InRange lineBlock lineBytes at hp
    rcases Nat.eq_zero_or_pos l.2 with h' | h'
    · simp only [h', Nat.mul_zero] at hp; omega
    · exact h'
  have hlive : lineBlock l ∈ σ.live := by
    have := (h.1 0 h0).1
    rw [lines0_zero] at this
    exact this hpos
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  refine ⟨hrt.2.1.1 _ hlive j hj, fun s hs k hk he ↦ hrt.2.2.2.1 _ hlive s hs k hk ?_,
    fun i hi ↦ ⟨fun hc ↦ ?_, fun hi0 hs ↦ ?_⟩⟩
  · rw [inRange_one] at he
    rw [he]
    exact hp
  · by_cases hi0 : i = 0
    · subst hi0
      have := ((h.1 0 h0).2.2 _ hc).2
      rw [lines0_zero] at this
      exact this hp
    · have := (h.1 0 h0).2.1 i hi (Ne.symm hi0) _ (.inr (by rw [lines0_zero]; exact hp))
      rw [lines0_ne hi0] at this
      exact this (.inl hc)
  · have := (h.1 0 h0).2.1 i hi (Ne.symm hi0) _ (.inr (by rw [lines0_zero]; exact hp))
    rw [lines0_ne hi0] at this
    exact this hs

/-- **A write on the call's stack, in the lines or in the cell** keeps the runtime, given the cell's
words after it. -/
theorem RtIn.frame' (hx : Ok x) {d d' : MachineData} {l : BitVec 64 × Nat} {len f len' f' : Nat}
    (h : RtIn x d l len f) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet x.m0 x.n p ∨ InRange (lineBlock l).1 (lineBlock l).2 p ∨
      InRange x.cell scratchCellBytes p)
    (hf : ScratchF d'.dmem x.cell l f' len') : RtIn x d' l len' f' := by
  obtain ⟨σ, hrt, hf0, ⟨hot, hth⟩, hF⟩ := h
  have h0 := hx.tlsT
  have notOwn : ∀ p, W p → ¬ σ.own p := fun p hp hown ↦ by
    rcases hW p hp with h | h | h
    · exact hF.stack hx h hown
    · exact (RtIn.linesOff hrt hF h0 h).1 hown
    · exact ((hF.1 0 h0).2.2 p h).1 hown
  refine ⟨σ, ⟨x.rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun hw ↦ notOwn p hw hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs fun s hs' i hi hw ↦ ?_⟩, hf,
    ⟨fun i hi hi0 ↦ (hot i hi hi0).of_sameOutside hk hs fun j hj _ hw ↦ ?_,
      hth.frame hk (hth.2.2.frame hs fun p hp ↦ ?_)⟩, hF⟩
  · rcases hW _ hw with h | h | h
    · exact hx.gotOffStack hs' hi h
    · exact (RtIn.linesOff hrt hF h0 h).2.1 s hs' i hi (inRange_one.mpr rfl)
    · exact (hx.linesOff _ (.inl h)).2 s hs' i hi (inRange_one.mpr rfl)
  · have hin : InScratch (scratchCell (x.tbs i) x.off) (x.lines i) _ := inScratch_cell hj
    rcases hW _ hw with h | h | h
    · exact hx.scratchOff i hi _ hin h
    · exact (RtIn.linesOff hrt hF h0 h).2.2 i hi |>.2 (by omega) hin
    · have := (hF.1 0 h0).2.1 i hi (by omega) _ (.inl h)
      rw [lines0_ne (by omega)] at this
      exact this hin
  · rcases hW p hp with h | h | h
    · exact .inl (hx.stackMapped h)
    · exact .inr (mapped_of_inRange hf0.2.2.2.2.2.2.2.1 h)
    · exact .inr (mapped_of_inRange hf0.2.2.2.2.2.2.2.2.1 h)

/-- **A write on the call's stack or in the lines** keeps the runtime. -/
theorem RtIn.frame (hx : Ok x) {d d' : MachineData} {l : BitVec 64 × Nat} {len f : Nat}
    (h : RtIn x d l len f) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet x.m0 x.n p ∨ InRange (lineBlock l).1 (lineBlock l).2 p) :
    RtIn x d' l len f := by
  obtain ⟨σ, hrt, hf, hot, hF⟩ := h
  have h0 := hx.tlsT
  refine RtIn.frame' hx ⟨σ, hrt, hf, hot, hF⟩ hk hs (fun p hp ↦ (hW p hp).elim .inl (.inr ∘ .inl))
    (hf.of_sameOutside hk hs fun i hi hw ↦ ?_)
  have hin : InRange x.cell scratchCellBytes (x.cell + BitVec.ofNat 64 i) := inRange_self hi
  rcases hW _ hw with h | h
  · exact (hx.linesOff _ (.inl hin)).1 h
  · exact ((hF.1 0 h0).2.2 _ hin).2 (by rw [lines0_zero]; exact h)

/-- The lines' bytes were at the entry what the calls may release, or no data memory. -/
theorem RtFacts.linesRel {σ : RtState} {l : BitVec 64 × Nat} (h : RtFacts x σ l) (h0 : 0 < x.T)
    {p : BitVec 64} (hp : InRange (lineBlock l).1 (lineBlock l).2 p) : x.Rel p ∨ Unm x.m0 p := by
  have hp' : InRange (lineBlock (lines0 x l 0)).1 (lineBlock (lines0 x l 0)).2 p := by
    rw [lines0_zero]; exact hp
  rcases h.2.1 0 h0 p hp' with h' | h' | ⟨i, hi, h'⟩
  · exact .inl (.inl h')
  · exact .inr h'
  · by_cases hi0 : i = 0
    · subst hi0; exact .inl (.inr h')
    · have := (h.1 0 h0).2.1 i hi (Ne.symm hi0) _ (.inr hp')
      rw [lines0_ne hi0] at this
      exact absurd (.inr h') this

/-- The lines' bytes are outer memory or were not data memory at the entry. -/
theorem RtFacts.linesOut {σ : RtState} {l : BitVec 64 × Nat} (h : RtFacts x σ l) (h0 : 0 < x.T)
    {p : BitVec 64} (hp : InRange (lineBlock l).1 (lineBlock l).2 p) : x.Out p ∨ Unm x.m0 p :=
  (h.linesRel h0 hp).imp_left .inr

end

end ProverX64V3Clmul.Ntt.Transpose
