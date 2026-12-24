module

public import ProverX64V3Clmul.Ntt.Scratch.Ctx

/-!
# A task closure's `with_scratch`: the scratch while a task borrows it

While a task holds `SCRATCH`'s `RefCell` borrowed its flag is `-1`, not the `0` of `ScratchAt`, and
its length and lines change. `ScratchF` is `ScratchAt` with the flag `f` and the length `len` named.
`RtNow x d`: the runtime and the scratches as the pool's `RtStep` has them from the entry, worker
`w`'s holding some lines, the runtime owning only outer memory or what was unmapped at the entry, no
block newly live but the lines. `RtIn x d l len f` is `RtNow` with worker `w`'s scratch so, its lines
`l` (`rtNow_iff`: `RtNow` is `RtIn` with the flag `0`).

`RtIn.frame'`: a write on the claim's stack, in the lines or in the cell keeps it, given the cell's
words after the write; `RtIn.frame` when the write misses the cell. `RtNow.of_post`: a call that keeps
the live blocks; `RtNow.setAlive`: the state byte set.
-/

namespace ProverX64V3Clmul.Ntt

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

/-- **The runtime and the scratches**, as the pool's `RtStep` has them from the entry, worker `w`'s
holding some lines, the runtime owning only outer memory or what was not data memory at the entry,
no block newly live but the lines (`NewLiveIn`), and the hole left alone (`HoleIn`). -/
def RtNow [Kraken.Labels] (x : ScrCtx) (d : MachineData) : Prop :=
  ∃ σ l, RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ (x.linesW l) x.m0 d ∧
    (∀ p, σ.own p → x.Out p ∨ Unm x.m0 p) ∧ NewLiveIn x.σ0 σ x.T x.lines (x.linesW l) [] ∧
    x.HoleIn d.dmem

/-- The facts of `RtNow` that do not read memory: `TlsScratch`'s but `ScratchAt`, `RtStep`'s from its
third, the runtime's memory outer or unmapped at the entry, no block newly live but the lines. -/
def RtFacts [Kraken.Labels] (x : ScrCtx) (σ : RtState) (l : BitVec 64 × Nat) : Prop :=
  (∀ i < x.T, (0 < (x.linesW l i).2 → lineBlock (x.linesW l i) ∈ σ.live) ∧
    (∀ j < x.T, i ≠ j → ∀ p, InScratch (scratchCell (x.tbs i) x.off) (x.linesW l i) p →
      ¬ InScratch (scratchCell (x.tbs j) x.off) (x.linesW l j) p) ∧
    ∀ p, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p →
      ¬ σ.own p ∧ GotApart p 1 ∧ ¬ InRange (lineBlock (x.linesW l i)).1 (lineBlock (x.linesW l i)).2 p) ∧
  (∀ i < x.T, ∀ p, InRange (lineBlock (x.linesW l i)).1 (lineBlock (x.linesW l i)).2 p →
      RtMem x.σ0 x.T x.lines x.m0.dmem p) ∧
    (∀ b ∈ x.σ0.live, (∀ i < x.T, b ≠ lineBlock (x.lines i)) → b ∈ σ.live) ∧
    (∀ p, σ.own p → x.σ0.own p ∨ (x.m0.dmem.get? p).isNone ∨
      ∃ i < x.T, InRange (lineBlock (x.lines i)).1 (lineBlock (x.lines i)).2 p) ∧
    (∀ b ∈ σ.live, b ∉ x.σ0.live → ∀ p, InRange b.1 b.2 p → RtMem x.σ0 x.T x.lines x.m0.dmem p) ∧
    (∀ p, σ.own p → x.Out p ∨ Unm x.m0 p) ∧ NewLiveIn x.σ0 σ x.T x.lines (x.linesW l) []

/-- **The runtime while a task borrows the scratch**: as `RtNow`, worker `w`'s scratch at lines `l`,
length `len` and flag `f`, the hole left alone (`HoleIn`). -/
def RtIn [Kraken.Labels] (x : ScrCtx) (d : MachineData) (l : BitVec 64 × Nat) (len f : Nat) : Prop :=
  ∃ σ, RtAt x.rt σ d.dmem ∧ ScratchF d.dmem x.cell l f len ∧
    (∀ i < x.T, i ≠ x.w → ScratchAt d.dmem (scratchCell (x.tbs i) x.off) (x.lines i)) ∧ RtFacts x σ l ∧
    x.HoleIn d.dmem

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

/-- **The borrow flag set**: a scratch whose cell from byte `8` is kept, its flag now `f'`. -/
theorem ScratchF.setFlag {d d' : DataMem} {c : BitVec 64} {l : BitVec 64 × Nat} {f f' len : Nat}
    (h : ScratchF d c l f len) (hk : Kept d d') {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hr : ∀ i, 8 ≤ i → i < scratchCellBytes → ¬ R (c + BitVec.ofNat 64 i))
    (hf : WordAt d' c 8 f') : ScratchF d' c l f' len := by
  obtain ⟨-, h8, h16, ⟨h24, hlen⟩, ⟨s, h32, hs32⟩, hal, hnw, hmap, hcm, hcnw⟩ := h
  have off : ∀ o n, 8 ≤ o → o + n ≤ scratchCellBytes → ∀ i < n,
      (d.get? (c + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome →
        ¬ R (c + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o n ho hon i hi _ ↦ by
    rw [add_ofNat_add]; exact hr _ (by omega) (by omega)
  exact ⟨hf, h8.of_sameOutside hs (off 8 8 (le_refl _) (by decide)),
    h16.of_sameOutside hs (off 16 8 (by decide) (by decide)),
    ⟨h24.of_sameOutside hs (off 24 8 (by decide) (by decide)), hlen⟩,
    ⟨s, h32.of_sameOutside hs (off 32 1 (by decide) (by decide)), hs32⟩, hal, hnw,
    fun i hi ↦ hk _ (hmap i hi), fun i hi ↦ hk _ (hcm i hi), hcnw⟩

/-- **The length set**: a scratch whose cell but bytes `24` to `32` is kept, its length now `len'`. -/
theorem ScratchF.setLen {d d' : DataMem} {c : BitVec 64} {l : BitVec 64 × Nat} {f len len' : Nat}
    (h : ScratchF d c l f len) (hk : Kept d d') {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hr : ∀ i < scratchCellBytes, (i < 24 ∨ 32 ≤ i) → ¬ R (c + BitVec.ofNat 64 i))
    (hw : WordAt d' (c + 24#64) 8 len') (hle : len' ≤ l.2) : ScratchF d' c l f len' := by
  obtain ⟨h0, h8, h16, -, ⟨s, h32, hs32⟩, hal, hnw, hmap, hcm, hcnw⟩ := h
  have off : ∀ o n, o + n ≤ scratchCellBytes → (o + n ≤ 24 ∨ 32 ≤ o) → ∀ i < n,
      (d.get? (c + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome →
        ¬ R (c + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o n hon ho i hi _ ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]; exact hr _ (by omega) (by omega)
  exact ⟨h0.of_sameOutside hs fun i hi _ ↦ hr i (by unfold scratchCellBytes; omega) (by omega),
    h8.of_sameOutside hs (off 8 8 (by decide) (by decide)),
    h16.of_sameOutside hs (off 16 8 (by decide) (by decide)), ⟨hw, hle⟩,
    ⟨s, h32.of_sameOutside hs (off 32 1 (by decide) (by decide)), hs32⟩, hal, hnw,
    fun i hi ↦ hk _ (hmap i hi), fun i hi ↦ hk _ (hcm i hi), hcnw⟩

/-- A byte of a scratch's cell or lines from its base. -/
theorem inScratch_cell {c : BitVec 64} {l : BitVec 64 × Nat} {i : Nat} (hi : i < scratchCellBytes) :
    InScratch c l (c + BitVec.ofNat 64 i) := .inl (inRange_self hi)

/-- **A scratch survives its state byte set to `0`** (alive). -/
theorem ScratchAt.setAlive {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat}
    (h : ScratchAt d cell line) (hk : Kept d d') (hs : SameOutside d d' (· = cell + 32#64))
    (hb : d'.get? (cell + 32#64) = some 0) : ScratchAt d' cell line := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, -, hal, hnw, hmap, hcm, hcnw⟩ := h
  have ne : ∀ j, j < 32 → cell + BitVec.ofNat 64 j ≠ cell + BitVec.ofNat 64 32 := fun j hj he ↦ by
    unfold NoWrap scratchCellBytes at hcnw
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  have off : ∀ o, o + 8 ≤ 32 → ∀ i < 8, (d.get? (cell + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome →
      ¬ cell + BitVec.ofNat 64 o + BitVec.ofNat 64 i = cell + 32#64 := fun o ho i hi _ he ↦
    ne (o + i) (by omega) (by rw [← add_ofNat_add]; exact he)
  refine ⟨h0.of_sameOutside hs fun i hi _ he ↦ ne i (by omega) he, h8.of_sameOutside hs (off 8 (by decide)),
    h16.of_sameOutside hs (off 16 (by decide)), ⟨len, h24.of_sameOutside hs (off 24 (by decide)), hlen⟩,
    ⟨0, wordAt_of_digits (by decide) fun i hi ↦ ?_, .inl rfl⟩, hal, hnw, fun i hi ↦ hk _ (hmap i hi),
    fun i hi ↦ hk _ (hcm i hi), hcnw⟩
  obtain rfl : i = 0 := by omega
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
  rfl



variable [Kraken.Labels] {x : ScrCtx}

/-- **`RtNow` is `RtIn` with the flag `0`.** -/
theorem rtNow_iff (hx : x.Ok) {d : MachineData} :
    RtNow x d ↔ ∃ l len, RtIn x d l len 0 := by
  constructor
  · rintro ⟨σ, l, ⟨hrt, hts, h3, h4, h5, h6⟩, ho, hnl, hh⟩
    obtain ⟨len, hf⟩ := ScratchF.of_scratchAt (hts x.w hx.wT).1
    refine ⟨l, len, σ, hrt, by rw [← ScrCtx.linesW_self (x := x) (l := l)]; exact hf, fun i hi hi0 ↦ ?_,
      ⟨fun i hi ↦ (hts i hi).2, h3, h4, h5, h6, ho, hnl⟩, hh⟩
    have := (hts i hi).1
    rwa [ScrCtx.linesW_ne hi0] at this
  · rintro ⟨l, len, σ, hrt, hf, hot, ⟨hts, h3, h4, h5, h6, ho, hnl⟩, hh⟩
    refine ⟨σ, l, ⟨hrt, fun i hi ↦ ⟨?_, (hts i hi)⟩, h3, h4, h5, h6⟩, ho, hnl, hh⟩
    by_cases hi0 : i = x.w
    · subst hi0
      show ScratchAt _ _ (x.linesW l x.w)
      rw [ScrCtx.linesW_self]
      exact hf.scratchAt
    · show ScratchAt _ _ (x.linesW l i)
      rw [ScrCtx.linesW_ne hi0]
      exact hot i hi hi0

/-- A byte of the call's stack is not the runtime's. -/
theorem RtFacts.stack (hx : x.Ok) {σ : RtState} {l : BitVec 64 × Nat} (h : RtFacts x σ l)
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
    (hrt : RtAt x.rt σ d.dmem) (h : RtFacts x σ l) (h0 : x.w < x.T) {p : BitVec 64}
    (hp : InRange (lineBlock l).1 (lineBlock l).2 p) :
    ¬ σ.own p ∧ GotApart p 1 ∧ ∀ i < x.T, ¬ InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p ∧
      (i ≠ x.w → ¬ InScratch (scratchCell (x.tbs i) x.off) (x.lines i) p) := by
  have hpos : 0 < l.2 := by
    unfold InRange lineBlock lineBytes at hp
    rcases Nat.eq_zero_or_pos l.2 with h' | h'
    · simp only [h', Nat.mul_zero] at hp; omega
    · exact h'
  have hlive : lineBlock l ∈ σ.live := by
    have := (h.1 x.w h0).1
    rw [ScrCtx.linesW_self] at this
    exact this hpos
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  refine ⟨hrt.2.1.1 _ hlive j hj, fun s hs k hk he ↦ hrt.2.2.2.1 _ hlive s hs k hk ?_,
    fun i hi ↦ ⟨fun hc ↦ ?_, fun hi0 hs ↦ ?_⟩⟩
  · rw [inRange_one] at he
    rw [he]
    exact hp
  · by_cases hi0 : i = x.w
    · subst hi0
      have := ((h.1 x.w h0).2.2 _ hc).2.2
      rw [ScrCtx.linesW_self] at this
      exact this hp
    · have := (h.1 x.w h0).2.1 i hi (Ne.symm hi0) _ (.inr (by rw [ScrCtx.linesW_self]; exact hp))
      rw [ScrCtx.linesW_ne hi0] at this
      exact this (.inl hc)
  · have := (h.1 x.w h0).2.1 i hi (Ne.symm hi0) _ (.inr (by rw [ScrCtx.linesW_self]; exact hp))
    rw [ScrCtx.linesW_ne hi0] at this
    exact this hs

/-- **A write on the call's stack, in the lines or in the cell** keeps the runtime, given the cell's
words after it. -/
theorem RtIn.frame' (hx : x.Ok) {d d' : MachineData} {l : BitVec 64 × Nat} {len f len' f' : Nat}
    (h : RtIn x d l len f) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet x.m0 x.n p ∨ InRange (lineBlock l).1 (lineBlock l).2 p ∨
      InRange x.cell scratchCellBytes p)
    (hf : ScratchF d'.dmem x.cell l f' len') : RtIn x d' l len' f' := by
  obtain ⟨σ, hrt, hf0, hot, hF, hh⟩ := h
  have h0 := hx.wT
  have notOwn : ∀ p, W p → ¬ σ.own p := fun p hp hown ↦ by
    rcases hW p hp with h | h | h
    · exact hF.stack hx h hown
    · exact (RtIn.linesOff hrt hF h0 h).1 hown
    · exact ((hF.1 x.w h0).2.2 p h).1 hown
  refine ⟨σ, ⟨x.rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun hw ↦ notOwn p hw hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs fun s hs' i hi hw ↦ ?_⟩, hf,
    fun i hi hi0 ↦ (hot i hi hi0).of_sameOutside hk hs fun j hj _ hw ↦ ?_, hF,
    hh.frame hs fun p hw hu ↦ ?_⟩
  · rcases hW _ hw with h | h | h
    · exact hx.gotOffStack hs' hi h
    · exact (RtIn.linesOff hrt hF h0 h).2.1 s hs' i hi (inRange_one.mpr rfl)
    · exact (hx.linesOff _ (.inl h)).2 s hs' i hi (inRange_one.mpr rfl)
  · have hin : InScratch (scratchCell (x.tbs i) x.off) (x.lines i) _ := inScratch_cell hj
    rcases hW _ hw with h | h | h
    · exact hx.scratchOff i hi _ hin h
    · exact (RtIn.linesOff hrt hF h0 h).2.2 i hi |>.2 (by omega) hin
    · have := (hF.1 x.w h0).2.1 i hi (by omega) _ (.inl h)
      rw [ScrCtx.linesW_ne (by omega)] at this
      exact this hin
  · -- The hole: the stack was data memory at the entry, the lines and the cell are now.
    rcases hW p hw with h | h | h
    · have hs0 := hx.stackMapped h
      rw [Option.isNone_iff_eq_none.mp (show (x.m0.dmem.get? p).isNone from hu)] at hs0
      cases hs0
    · exact mapped_of_inRange hf0.2.2.2.2.2.2.2.1 h
    · exact mapped_of_inRange hf0.2.2.2.2.2.2.2.2.1 h

/-- **A write on the call's stack or in the lines** keeps the runtime. -/
theorem RtIn.frame (hx : x.Ok) {d d' : MachineData} {l : BitVec 64 × Nat} {len f : Nat}
    (h : RtIn x d l len f) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet x.m0 x.n p ∨ InRange (lineBlock l).1 (lineBlock l).2 p) :
    RtIn x d' l len f := by
  obtain ⟨σ, hrt, hf, hot, hF, hh⟩ := h
  have h0 := hx.wT
  refine RtIn.frame' hx ⟨σ, hrt, hf, hot, hF, hh⟩ hk hs (fun p hp ↦ (hW p hp).elim .inl (.inr ∘ .inl))
    (hf.of_sameOutside hk hs fun i hi hw ↦ ?_)
  have hin : InRange x.cell scratchCellBytes (x.cell + BitVec.ofNat 64 i) := inRange_self hi
  rcases hW _ hw with h | h
  · exact (hx.linesOff _ (.inl hin)).1 h
  · exact ((hF.1 x.w h0).2.2 _ hin).2.2 (by rw [ScrCtx.linesW_self]; exact h)

/-- The lines' bytes are outer memory or were not data memory at the entry. -/
theorem RtFacts.linesOut (hx : x.Ok) {σ : RtState} {l : BitVec 64 × Nat} (h : RtFacts x σ l)
    {p : BitVec 64} (hp : InRange (lineBlock l).1 (lineBlock l).2 p) : x.Out p ∨ Unm x.m0 p := by
  have h0 := hx.wT
  have hp' : InRange (lineBlock (x.linesW l x.w)).1 (lineBlock (x.linesW l x.w)).2 p := by
    rw [ScrCtx.linesW_self]; exact hp
  rcases h.2.1 x.w h0 p hp' with h' | h' | ⟨i, hi, h'⟩
  · exact .inl (hx.outOwn p h')
  · exact .inr h'
  · by_cases hi0 : i = x.w
    · subst hi0; exact .inl (hx.outLines p h')
    · have := (h.1 x.w h0).2.1 i hi (Ne.symm hi0) _ (.inr hp')
      rw [ScrCtx.linesW_ne hi0] at this
      exact absurd (.inr h') this




/-- **The runtime at a tile after a call** that keeps the live blocks and whose stack is the call's. -/
theorem RtNow.of_post (hx : x.Ok) {σ σ' : RtState} {l : BitVec 64 × Nat} {d d' : MachineData}
    {S : Nat} (hst : RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ (x.linesW l) x.m0 d)
    (ho : ∀ p, σ.own p → x.Out p ∨ Unm x.m0 p)
    (hnl : NewLiveIn x.σ0 σ x.T x.lines (x.linesW l) []) (hk0 : Kept x.m0.dmem d.dmem)
    (hh : x.HoleIn d.dmem) (hpost : RtPost x.rt S σ σ' (fun _ ↦ False) d d') (hlive : σ'.live = σ.live)
    (hhk : HoleKept d d') (hscr : ∀ p, scratch d S p → scratchRet x.m0 x.n p) : RtNow x d' := by
  obtain ⟨-, hts, h3, h4, h5, h6⟩ := hst
  obtain ⟨hsv, hinv, hla, hso, hown, hgot⟩ := hpost
  have unm : ∀ p, (d.dmem.get? p).isNone → Unm x.m0 p := fun p h ↦ by
    unfold Unm
    cases h0 : x.m0.dmem.get? p
    · rfl
    · have := hk0 p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  refine ⟨σ', l, ⟨⟨hinv, hla, hgot⟩, fun i hi ↦ ?_, h3, fun b hb hn ↦ by rw [hlive]; exact h4 b hb hn,
    fun p hp ↦ ?_, fun b hb hn ↦ h6 b (by rw [← hlive]; exact hb) hn⟩, fun p hp ↦ ?_,
    fun b hb ↦ hnl b (by rw [← hlive]; exact hb), hh.of_kept hhk⟩
  · obtain ⟨hsc, hlv, hdis, hcell⟩ := hts i hi
    refine ⟨hsc.of_sameOutside hsv.2 hso fun j hj hm hR ↦ ?_, fun h ↦ by rw [hlive]; exact hlv h,
      hdis, fun p hp ↦ ⟨fun ho' ↦ ?_, (hcell p hp).2⟩⟩
    · rcases hR with h | h | h | h
      · exact (hcell _ (inRange_self hj)).1 h
      · exact hx.scratchOff i hi _ (.inl (inRange_self hj)) (hscr _ h)
      · exact h
      · rw [Option.isNone_iff_eq_none.mp h] at hm
        cases hm
    · rcases hown p ho' with h | h | h
      · exact (hcell p hp).1 h
      · have := mapped_of_inRange hsc.2.2.2.2.2.2.2.2.1 hp
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · exact h
  · rcases hown p hp with h | h | h
    · exact h5 p h
    · exact .inr (.inl (unm p h))
    · exact h.elim
  · rcases hown p hp with h | h | h
    · exact ho p h
    · exact .inr (unm p h)
    · exact h.elim

/-- **The runtime at a tile after the state byte set to `0`.** -/
theorem RtNow.setAlive (hx : x.Ok) {d d' : MachineData} (h : RtNow x d) (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem (· = x.cell + 32#64))
    (hb : d'.dmem.get? (x.cell + 32#64) = some 0) : RtNow x d' := by
  obtain ⟨σ, l, ⟨hrt, hts, h3, h4, h5, h6⟩, ho, hnl, hh⟩ := h
  have hin : InRange x.cell scratchCellBytes (x.cell + 32#64) := inRange_self (i := 32) (by decide)
  have hnot := ((hts x.w hx.wT).2.2.2 _ hin).1
  refine ⟨σ, l, ⟨⟨x.rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun he ↦ hnot (he ▸ hp),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs
      fun l hl i hi he ↦ (hx.linesOff _ (.inl hin)).2 l hl i hi (inRange_one.mpr he)⟩,
    fun i hi ↦ ⟨?_, (hts i hi).2.1, (hts i hi).2.2.1, (hts i hi).2.2.2⟩, h3, h4, h5, h6⟩, ho, hnl,
    hh.frame hs fun p he _ ↦ he ▸ mapped_of_inRange (hts x.w hx.wT).1.2.2.2.2.2.2.2.2.1 hin⟩
  by_cases hi0 : i = x.w
  · subst hi0
    exact ScratchAt.setAlive (hts x.w hi).1 hk hs hb
  · exact (hts i hi).1.of_sameOutside hk hs fun j hj _ he ↦
      (hts x.w hx.wT).2.2.1 i hi (Ne.symm hi0) _ (.inl hin) (he ▸ .inl (inRange_self hj))



/-- The runtime at the head stays under writes on the call's stack. -/
theorem RtNow.trans (hx : x.Ok) {d d' : MachineData} (h : RtNow x d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → scratchRet x.m0 x.n a) : RtNow x d' := by
  obtain ⟨σ, l, ⟨hrt, hts, h3, h4, h5, h6⟩, ho, hnl, hh⟩ := h
  refine ⟨σ, l, ⟨⟨x.rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun hw ↦ ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs
      fun l hl i hi hw ↦ hx.gotOffStack hl hi (hW _ hw)⟩,
    fun i hi ↦ ⟨(hts i hi).1.of_sameOutside hk hs fun j hj _ hw ↦
      hx.scratchOff i hi _ (.inl (inRange_self hj)) (hW _ hw), (hts i hi).2.1, (hts i hi).2.2.1,
      (hts i hi).2.2.2⟩, h3, h4, h5, h6⟩, ho, hnl, hh.stack hx hs hW⟩
  have hst := hW p hw
  rcases h5 p hp with h | h | ⟨i, hi, h⟩
  · exact hx.stackNotOwn hst h
  · have := hx.stackMapped hst
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact hx.scratchOff i hi p (.inr h) hst

end

end ProverX64V3Clmul.Ntt
