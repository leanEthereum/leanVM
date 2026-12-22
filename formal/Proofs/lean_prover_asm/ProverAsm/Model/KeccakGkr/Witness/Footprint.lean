module

public import ProverAsm.Model.KeccakGkr.Witness.Block

/-!
# The footprints of the parallel loops

`run` (`witness.rs:384`) and `from_committed` (`witness.rs:443`) write from parallel tasks through
raw pointers (`SendPtr`): task `g` runs block `g`. This module gives each task's write footprint
and what it writes there:

* `runChunk_mwrites`: task `g` of `run` writes, in the column, block `g`'s instances of every slot
  (`colFoot`), and, with an extent, block `g` of every round (`extFoot`); the values (`colVal`,
  `extVal`) depend on the inputs alone, never on memory;
* `colFoot_disjoint`, `extFoot_disjoint`: different tasks' footprints are disjoint;
  `colFoot_lt`, `extFoot_lt`: they lie in the column's states and in the extent's words;
* `runChunk_comm`: so different tasks commute, and `run_perm`: the parallel loop's tasks in any
  order give the memory of the loop in order;
* `runLoop_mwrites`: the loop writes the column's states and the extent's blocks;
* the same for `from_committed` (`fromCommittedChunk_mwrites`, `fromCommittedChunk_comm`,
  `fromCommitted_perm`).
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Arithmetic -/

theorem div_mod_of_lt {a b N : Nat} (hb : b < N) : (a * N + b) / N = a ∧ (a * N + b) % N = b := by
  have hN : 0 < N := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem Shape.n_eq (s : Shape) (h : s.Valid) : s.n = s.nBlocks * 512 := by
  have : s.n = 2 ^ (s.nLog - 9) * 512 := by
    rw [Shape.n, show (512 : Nat) = 2 ^ 9 by rfl, ← Nat.pow_add, Nat.sub_add_cancel h.nLog_ge]
  rw [Shape.nBlocks, this, Nat.mul_div_cancel _ (by decide)]

theorem Shape.segments_mul (s : Shape) (h : s.Valid) : s.depth * s.segments = 24 :=
  Nat.mul_div_cancel' h.depth_dvd

/-- A segment's start round `depth · m`, for `m` below the segment count, is below `24` and at
most `24 - depth`. -/
theorem Shape.seg_round {s : Shape} (h : s.Valid) {m : Nat} (hm : m < s.segments) :
    s.depth * m + s.depth ≤ 24 := by
  have := Nat.mul_le_mul_left s.depth (show m + 1 ≤ s.segments by omega)
  rw [Nat.mul_add, Nat.mul_one, s.segments_mul h] at this
  exact this

/-- A round `r < 24` that starts a segment has `r / depth` below the segment count, and is
`depth · (r / depth)`. -/
theorem Shape.round_seg {s : Shape} (h : s.Valid) {r : Nat} (hr : r % s.depth = 0) (h24 : r < 24) :
    r / s.depth < s.segments ∧ s.depth * (r / s.depth) = r := by
  have e : s.depth * (r / s.depth) = r := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hr)
  refine ⟨?_, e⟩
  apply Nat.lt_of_mul_lt_mul_left (a := s.depth)
  rw [e, s.segments_mul h]
  exact h24

/-! ## `run`'s tasks -/

/-- The inputs of block `g`: `&inputs[g * BLOCK..((g + 1) * BLOCK).min(inputs.len())]`. -/
def blockInputs (inputs : Array KeccakState) (g : Nat) : Array KeccakState :=
  inputs.extract (g * 512) (min ((g + 1) * 512) inputs.size)

/-- The rows a block commits for lane `lane` of segment `m`, instances `64 w ..`. -/
def commitRows (depth : Nat) (inputs : Array KeccakState) (m lane w : Nat) : Buf :=
  transpose64 fun z ↦ (states inputs (depth * m)).1 (8 * (64 * lane + z) + w)

/-- Task `g`'s words of the column: block `g`'s instances of every slot. -/
def colFoot (shape : Shape) (g p : Nat) : Prop :=
  ∃ s < shape.slots, ∃ k < 512, p = s * shape.n + g * 512 + k

/-- Task `g`'s words of an extent of `written` blocks from block `0`: block `g` of every round. -/
def extFoot (written g p : Nat) : Prop := ∃ r < 25, ∃ k < 12800, p = (r * written + g) * 12800 + k

/-- What `run` writes into the column: slot `s` of instance `512 g + x` is the commit of block
`g`, or, past the inputs, the padding block's lanes. -/
def colVal (shape : Shape) (inputs : Array KeccakState) (written : Nat) (pad : Buf) : Buf :=
  fun p ↦
    let s := p / shape.n
    let i := p % shape.n
    if i / 512 < written then
      commitRows shape.depth (blockInputs inputs (i / 512)) (s / 25) (s % 25) (i % 512 / 64)
        (i % 512 % 64)
    else pad (s * 512 + i % 512)

/-- What a block run into an extent of `written` blocks from block `0` writes there: block `g`
of round `r` is the block's `image r`. -/
def extVal (written : Nat) (inputsOf : Nat → Array KeccakState) : Buf :=
  fun p ↦ image (inputsOf (p / 12800 % written)) (p / 12800 / written) (p % 12800)

/-- An extent of `written` blocks from block `0`, as `generate` and `from_committed` make. -/
def ExtentOf (written : Nat) (e : Extent) : Prop := e.first = 0 ∧ e.blocks = written

/-- The words a block writes through its slot of such an extent are `extFoot`'s. -/
theorem slot_foot {written g : Nat} {e : Extent} (he : ExtentOf written e) (r k : Nat) :
    (e.slot g).base + r * (e.slot g).stride + k = (r * written + g) * 12800 + k := by
  simp only [Extent.slot, he.1, he.2, Nat.sub_zero]
  rw [Nat.add_mul, Nat.mul_assoc]; omega

theorem extVal_slot {written g : Nat} (hg : g < written) (inputsOf : Nat → Array KeccakState)
    {r k : Nat} (hk : k < 12800) :
    extVal written inputsOf ((r * written + g) * 12800 + k) = image (inputsOf g) r k := by
  obtain ⟨h1, h2⟩ := div_mod_of_lt (a := r * written + g) hk
  obtain ⟨h3, h4⟩ := div_mod_of_lt (a := r) hg
  simp only [extVal, h1, h2, h3, h4]

theorem lastRound_some (depth : Nat) (sl : Slot) : lastRound depth (some sl) = 24 := rfl

/-- **Task `g` of `run` writes `colFoot` with `colVal` and, with an extent, `extFoot` with
`extVal`**, for blocks `0 .. written` of inputs and the rest padding. -/
theorem runChunk_mwrites {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    {written : Nat} {extent : Option Extent} {pad : Option Buf} {g : Nat}
    (hg : g < shape.nBlocks) (he : ∀ e, extent = some e → ExtentOf written e) :
    MWrites (colFoot shape g) (colVal shape inputs written (pad.getD fun _ ↦ 0))
      (fun p ↦ g < written ∧ extent.isSome ∧ extFoot written g p)
      (extVal written (blockInputs inputs))
      (runChunk shape inputs written extent pad g) := by
  have hn := shape.n_eq hv
  have hdp := hv.depth_pos
  -- An address `s · n + 512 g + x` decodes to `s` and `512 g + x`.
  have dec : ∀ s x, x < 512 → (s * shape.n + g * 512 + x) / shape.n = s ∧
      (s * shape.n + g * 512 + x) % shape.n = g * 512 + x := by
    intro s x hx
    have : g * 512 + x < shape.n := by rw [hn]; omega
    rw [Nat.add_assoc]
    exact div_mod_of_lt this
  have dec512 : ∀ x, x < 512 → (g * 512 + x) / 512 = g ∧ (g * 512 + x) % 512 = x :=
    fun x hx ↦ div_mod_of_lt hx
  by_cases hw : g < written
  · have e : runChunk shape inputs written extent pad g = block shape.depth (blockInputs inputs g)
        (extent.map (·.slot g))
        (fun slot w rows m ↦ ⟨colWrite shape.n slot g (64 * w) 64 rows m.col, m.ext⟩) :=
      funext fun m ↦ by simp only [runChunk, hw, ↓reduceIte, blockInputs]
    rw [e]
    refine (block_mwrites
      (Cc := fun sl w p ↦ ∃ k < 64, p = sl * shape.n + g * 512 + 64 * w + k) ?_ ?_).congr ?_ ?_
    · intro r _ h0 h24 lane hl w hw' 
      refine mwrites_col (writes_range_upd 64 _ _ fun k hk ↦ ?_)
      obtain ⟨hm, hr⟩ := shape.round_seg hv h0 h24
      have h1 := dec (25 * (r / shape.depth) + lane) (64 * w + k) (by omega)
      rw [← Nat.add_assoc] at h1
      have h2 := dec512 (64 * w + k) (by omega)
      simp only [colVal, h1.1, h1.2, h2.1, h2.2, hw, ↓reduceIte, commitRows]
      rw [show (25 * (r / shape.depth) + lane) / 25 = r / shape.depth by omega,
        show (25 * (r / shape.depth) + lane) % 25 = lane by omega,
        show (64 * w + k) / 64 = w by omega, show (64 * w + k) % 64 = k by omega, hr]
    · intro sl hsl r _ k hk
      obtain ⟨e, he', rfl⟩ := Option.map_eq_some_iff.1 hsl
      rw [slot_foot (he e he'), extVal_slot hw]
      exact hk
    · intro p
      simp only [colFoot, Shape.slots]
      constructor
      · rintro ⟨r, _, ⟨h0, h24⟩, lane, hl, w, hw', k, hk, rfl⟩
        obtain ⟨hm, _⟩ := shape.round_seg hv h0 h24
        exact ⟨25 * (r / shape.depth) + lane, by omega, 64 * w + k, by omega, by omega⟩
      · rintro ⟨s, hs, k, hk, rfl⟩
        have hm : s / 25 < shape.segments := by omega
        have h1 := shape.seg_round hv hm
        have hlast : 24 - shape.depth ≤ lastRound shape.depth (extent.map (·.slot g)) := by
          unfold lastRound; split <;> omega
        refine ⟨shape.depth * (s / 25), by omega, ⟨Nat.mul_mod_right _ _, by omega⟩, s % 25,
          Nat.mod_lt _ (by omega), k / 64, by omega, k % 64, Nat.mod_lt _ (by omega), ?_⟩
        rw [Nat.mul_div_cancel_left _ hdp, Nat.div_add_mod]
        omega
    · intro p
      constructor
      · rintro ⟨r, hr, sl, hsl, k, hk, rfl⟩
        obtain ⟨e, he', rfl⟩ := Option.map_eq_some_iff.1 hsl
        rw [he', Option.map_some, lastRound_some] at hr
        exact ⟨hw, by simp [he'], r, hr, k, hk, slot_foot (he e he') r k⟩
      · rintro ⟨_, hsome, r, hr, k, hk, rfl⟩
        obtain ⟨e, he'⟩ := Option.isSome_iff_exists.1 hsome
        refine ⟨r, ?_, e.slot g, by simp [he'], k, hk, (slot_foot (he e he') r k).symm⟩
        rw [he', Option.map_some, lastRound_some]
        exact hr
  · have e : runChunk shape inputs written extent pad g = fun m ↦
        ⟨colWriteBlock shape.n shape.slots g (pad.getD fun _ ↦ 0) m.col, m.ext⟩ :=
      funext fun m ↦ by simp only [runChunk, hw, ↓reduceIte]
    rw [e]
    refine (mwrites_col (Writes.range _ _ shape.slots fun slot _ ↦
      writes_range_upd 512 _ _ fun k hk ↦ ?_)).congr (fun p ↦ ?_) (fun p ↦ ?_)
    · have h1 := dec slot k hk
      rw [Nat.add_zero]
      have h2 := dec512 k hk
      simp only [colVal, h1.1, h1.2, h2.1, h2.2, hw, ↓reduceIte]
    · simp only [colFoot, Nat.add_zero]
    · simp [hw]

/-- **Different tasks of `run` write disjoint words of the column.** -/
theorem colFoot_disjoint {shape : Shape} (hv : shape.Valid) {g g' p : Nat}
    (hg : g < shape.nBlocks) (hg' : g' < shape.nBlocks) (hne : g ≠ g') :
    colFoot shape g p → colFoot shape g' p → False := by
  rintro ⟨s, _, k, hk, rfl⟩ ⟨s', _, k', hk', h⟩
  rw [shape.n_eq hv] at h
  have e1 : s * (shape.nBlocks * 512) + g * 512 + k = (s * shape.nBlocks + g) * 512 + k := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have e2 : s' * (shape.nBlocks * 512) + g' * 512 + k' = (s' * shape.nBlocks + g') * 512 + k' := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [e1, e2] at h
  have := (div_mod_of_lt (a := s * shape.nBlocks + g) hk).1
  rw [h, (div_mod_of_lt hk').1] at this
  have h3 := (div_mod_of_lt (a := s') hg').2
  rw [this, (div_mod_of_lt hg).2] at h3
  exact hne h3

/-- **Different blocks write disjoint words of the extent.** -/
theorem extFoot_disjoint {written g g' p : Nat} (hg : g < written) (hg' : g' < written)
    (hne : g ≠ g') : extFoot written g p → extFoot written g' p → False := by
  rintro ⟨r, _, k, hk, rfl⟩ ⟨r', _, k', hk', h⟩
  have := (div_mod_of_lt (a := r * written + g) hk).1
  rw [h, (div_mod_of_lt hk').1] at this
  have h3 := (div_mod_of_lt (a := r') hg').2
  rw [this, (div_mod_of_lt hg).2] at h3
  exact hne h3

/-- Task `g`'s column words lie in the states' words. -/
theorem colFoot_lt {shape : Shape} (hv : shape.Valid) {g p : Nat} (hg : g < shape.nBlocks) :
    colFoot shape g p → p < shape.slots * shape.n := by
  rintro ⟨s, hs, k, hk, rfl⟩
  have := Nat.mul_le_mul_right shape.n (show s + 1 ≤ shape.slots by omega)
  rw [Nat.add_mul, Nat.one_mul, shape.n_eq hv] at this
  rw [shape.n_eq hv]
  omega

/-- Block `g`'s extent words lie in the extent's `written · 25 · 12800` words. -/
theorem extFoot_lt {written g p : Nat} (hg : g < written) :
    extFoot written g p → p < written * 25 * 12800 := by
  rintro ⟨r, hr, k, hk, rfl⟩
  have h1 : r * written + g + 1 ≤ written * 25 := by
    have := Nat.mul_le_mul_right written (show r + 1 ≤ 25 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm written]
    omega
  have := Nat.mul_le_mul_right 12800 h1
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- **Different tasks of `run` commute.** -/
theorem runChunk_comm {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    {written : Nat} {extent : Option Extent} {pad : Option Buf} {g g' : Nat}
    (hg : g < shape.nBlocks) (hg' : g' < shape.nBlocks) (hne : g ≠ g')
    (he : ∀ e, extent = some e → ExtentOf written e) (m : Mem) :
    runChunk shape inputs written extent pad g (runChunk shape inputs written extent pad g' m) =
      runChunk shape inputs written extent pad g' (runChunk shape inputs written extent pad g m) :=
  (runChunk_mwrites hv hg he).comm (runChunk_mwrites hv hg' he)
    (fun _ ↦ colFoot_disjoint hv hg hg' hne)
    (fun _ h h' ↦ extFoot_disjoint h.1 h'.1 hne h.2.2 h'.2.2) m

/-- **`run`'s parallel loop in any order is the loop in order**: the tasks `0 .. n_blocks`, run
one after the other in the order `l`, give the memory of `run`'s sequential loop. -/
theorem run_perm {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    {written : Nat} {extent : Option Extent} {pad : Option Buf}
    (he : ∀ e, extent = some e → ExtentOf written e) {l : List Nat}
    (hl : l.Perm (List.range shape.nBlocks)) (m : Mem) :
    l.foldl (fun m g ↦ runChunk shape inputs written extent pad g m) m =
      (List.range shape.nBlocks).foldl (fun m g ↦ runChunk shape inputs written extent pad g m) m :=
  hl.foldl_eq' (fun g hg g' hg' m ↦ by
    have hg := List.mem_range.1 (hl.subset hg)
    have hg' := List.mem_range.1 (hl.subset hg')
    by_cases h : g = g'
    · rw [h]
    · exact (runChunk_comm hv hg' hg (Ne.symm h) he m)) m

/-- The loop of `run`'s tasks writes the column's states and the extent's blocks. -/
theorem runLoop_mwrites {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    {written : Nat} {extent : Option Extent} {pad : Option Buf}
    (he : ∀ e, extent = some e → ExtentOf written e) :
    MWrites (fun p ↦ p < shape.slots * shape.n)
      (colVal shape inputs written (pad.getD fun _ ↦ 0))
      (fun p ↦ ∃ g < shape.nBlocks, g < written ∧ extent.isSome ∧ extFoot written g p)
      (extVal written (blockInputs inputs))
      (fun m ↦ (List.range shape.nBlocks).foldl
        (fun m g ↦ runChunk shape inputs written extent pad g m) m) := by
  refine (MWrites.range _ _ _ _ fun g hg ↦ runChunk_mwrites hv hg he).congr (fun p ↦ ?_)
    (fun p ↦ Iff.rfl)
  constructor
  · rintro ⟨g, hg, h⟩
    exact colFoot_lt hv hg h
  · intro hp
    have hn := shape.n_eq hv
    have hb : 0 < shape.nBlocks := by
      rw [Shape.nBlocks, Shape.n]
      exact Nat.div_pos (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hv.nLog_ge))
        (by decide)
    have hs : p / shape.n < shape.slots := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact hp
    have hi : p % shape.n < shape.n := Nat.mod_lt _ (by omega)
    refine ⟨p % shape.n / 512, by omega, p / shape.n, hs, p % shape.n % 512, by omega, ?_⟩
    have := Nat.div_add_mod p shape.n
    have := Nat.div_add_mod (p % shape.n) 512
    rw [Nat.mul_comm (p / shape.n), Nat.mul_comm (p % shape.n / 512)]
    omega

/-! ## `from_committed`'s tasks -/

/-- **Task `g` of `from_committed` writes block `g` of every round of the extent**, from the
committed inputs alone. It writes no other buffer. -/
theorem fromCommittedChunk_mwrites {shape : Shape} {committed : Buf} {e : Extent}
    {written g : Nat} (he : ExtentOf written e) (hg : g < written) (vc : Buf) :
    MWrites (fun _ ↦ False) vc (extFoot written g)
      (extVal written fun g ↦ committedInputs shape.n g committed)
      (fromCommittedChunk shape committed e g) := by
  refine (block_mwrites (Cc := fun _ _ _ ↦ False) ?_ ?_).congr (fun p ↦ by simp) (fun p ↦ ?_)
  · intros
    exact mwrites_id
  · intro sl hsl r _ k hk
    cases hsl
    rw [slot_foot he, extVal_slot hg]
    exact hk
  · rw [lastRound_some]
    constructor
    · rintro ⟨r, hr, sl, hsl, k, hk, rfl⟩
      cases hsl
      exact ⟨r, hr, k, hk, slot_foot he r k⟩
    · rintro ⟨r, hr, k, hk, rfl⟩
      exact ⟨r, hr, e.slot g, rfl, k, hk, (slot_foot he r k).symm⟩

/-- **Different tasks of `from_committed` commute.** -/
theorem fromCommittedChunk_comm {shape : Shape} {committed : Buf} {e : Extent} {written g g' : Nat}
    (he : ExtentOf written e) (hg : g < written) (hg' : g' < written) (hne : g ≠ g') (m : Mem) :
    fromCommittedChunk shape committed e g (fromCommittedChunk shape committed e g' m) =
      fromCommittedChunk shape committed e g' (fromCommittedChunk shape committed e g m) :=
  (fromCommittedChunk_mwrites he hg m.col).comm (fromCommittedChunk_mwrites he hg' m.col)
    (fun _ h ↦ h.elim) (fun _ ↦ extFoot_disjoint hg hg' hne) m

/-- **`from_committed`'s parallel loop in any order is the loop in order.** -/
theorem fromCommitted_perm {shape : Shape} {committed : Buf} {e : Extent} {written : Nat}
    (he : ExtentOf written e) {l : List Nat} (hl : l.Perm (List.range written)) (m : Mem) :
    l.foldl (fun m g ↦ fromCommittedChunk shape committed e g m) m =
      (List.range written).foldl (fun m g ↦ fromCommittedChunk shape committed e g m) m :=
  hl.foldl_eq' (fun g hg g' hg' m ↦ by
    have hg := List.mem_range.1 (hl.subset hg)
    have hg' := List.mem_range.1 (hl.subset hg')
    by_cases h : g = g'
    · rw [h]
    · exact (fromCommittedChunk_comm he hg' hg (Ne.symm h) m)) m

end

end ProverAsm.Model.KeccakGkr.Witness
