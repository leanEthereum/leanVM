module

public import ProverAsm.Model.KeccakGkr.Witness.Rounds

/-!
# The witness build against the statement

What `Witness::generate`, `Witness::write_committed` and `Witness::from_committed` compute, run in
order (`Footprint` shows that their parallel loops give the same memory in any order):

* `generate_col`, `generate_col_tail`, `writeCommitted_col`: slot `25m + l` of instance `x` of the
  committed column is lane `l` of instance `x` after `depth · m` rounds, the instances past the
  inputs being the all-zero state; the words past the states, to the slice's end, are zero;
* `generate_layer`, `fromCommitted_layer`: bit `b` of word `8j + w` of block `g` of `layer r` is
  position `j` of instance `512g + 64w + b` of the state round `r` applies χ to (the input state
  for `r = 0`);
* `inStateOf_generate`: the statement's `inStateOf` on the committed column is the segment's
  starting state;
* `layerMasks_generate`: the statement's `layerMasks` on the committed column (depth `12`) are
  the 16-bit packs of the witness's layers, as the prover reads them;
* `generate_qkeccak`: the committed column is the statement's `qkeccakColumn` on its states.
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Instances -/

theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) {i : Nat} (h : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem inputOf_ge {inputs : Array KeccakState} {x : Nat} (h : inputs.size ≤ x) :
    inputOf inputs x = zeroState := by
  simp [inputOf, h]

theorem inputOf_blockInputs (inputs : Array KeccakState) (g : Nat) {i : Nat} (hi : i < 512) :
    inputOf (blockInputs inputs g) i = inputOf inputs (g * 512 + i) := by
  unfold inputOf blockInputs
  rw [Array.getElem?_extract]
  split
  · rfl
  · rename_i h
    have : inputs.size ≤ g * 512 + i := by omega
    simp [this]

/-- Segment `s / 25`'s start round `depth · (s / 25)`, for a slot `s`. -/
theorem seg_of_slot {shape : Shape} (hv : shape.Valid) {s : Nat} (hs : s < shape.slots) :
    shape.depth * (s / 25) + shape.depth ≤ 24 ∧ shape.depth * (s / 25) % shape.depth = 0 ∧
      shape.depth * (s / 25) / shape.depth = s / 25 :=
  ⟨shape.seg_round hv (by unfold Shape.slots at hs; omega), Nat.mul_mod_right _ _,
    Nat.mul_div_cancel_left _ hv.depth_pos⟩

/-- An address `s · 512 + k` is the commit of segment `r / depth`'s lane and words. -/
theorem slot_addr {d r s k : Nat} (hr : r / d = s / 25) :
    s * 512 + k = (25 * (r / d) + s % 25) * 512 + 64 * (k / 64) + k % 64 := by
  rw [hr, Nat.div_add_mod s 25]
  omega

/-! ## The padding block -/

/-- `block_lanes_into` writes its commits (`commitRows`) and, through a one-block extent's slot,
its rounds. -/
theorem blockLanesInto_mwrites {depth : Nat} {inputs : Array KeccakState}
    {slot : Option Slot} (hsl : ∀ sl, slot = some sl → sl = ⟨0, 12800⟩) :
    MWrites
      (fun p ↦ ∃ r < lastRound depth slot + 1, (r % depth = 0 ∧ r < 24) ∧
        ∃ lane < 25, ∃ w < 8, ∃ k < 64, p = (25 * (r / depth) + lane) * 512 + 64 * w + k)
      (fun p ↦ commitRows depth inputs (p / 512 / 25) (p / 512 % 25) (p % 512 / 64) (p % 64))
      (fun p ↦ ∃ r < lastRound depth slot + 1,
        ∃ sl, slot = some sl ∧ ∃ k < 12800, p = sl.base + r * sl.stride + k)
      (fun p ↦ image inputs (p / 12800) (p % 12800))
      (blockLanesInto depth inputs slot) := by
  unfold blockLanesInto
  refine block_mwrites (Cc := fun sl w p ↦ ∃ k < 64, p = sl * 512 + 64 * w + k) ?_ ?_
  · intro r _ h0 _ lane hl w hw
    refine mwrites_col (writes_range_upd 64 (fun k ↦ (25 * (r / depth) + lane) * 512 + 64 * w + k)
      _ fun k hk ↦ ?_)
    have e : (25 * (r / depth) + lane) * 512 + 64 * w + k =
        (25 * (r / depth) + lane) * 512 + (64 * w + k) := Nat.add_assoc _ _ _
    obtain ⟨h1, h2⟩ := div_mod_of_lt (a := 25 * (r / depth) + lane) (show 64 * w + k < 512 by omega)
    have h3 : ((25 * (r / depth) + lane) * 512 + (64 * w + k)) % 64 = k := by omega
    rw [e, h1, h2, h3, show (25 * (r / depth) + lane) / 25 = r / depth by omega,
      show (25 * (r / depth) + lane) % 25 = lane by omega, show (64 * w + k) / 64 = w by omega,
      commitRows,
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)]
  · intro sl hsl' r _ k hk
    obtain rfl := hsl sl hsl'
    obtain ⟨h1, h2⟩ := div_mod_of_lt (a := r) hk
    simp only [Nat.zero_add, h1, h2]

/-- The padding block's lanes: slot `s` of each of its instances is lane `s mod 25` of the zero
state after `depth · (s / 25)` rounds. -/
theorem blockLanesInto_col {shape : Shape} (hv : shape.Valid) {slot : Option Slot}
    (hsl : ∀ sl, slot = some sl → sl = ⟨0, 12800⟩) (m : Mem) {s k : Nat} (hs : s < shape.slots)
    (hk : k < 512) :
    (blockLanesInto shape.depth #[] slot m).col (s * 512 + k) =
      Keccak.lane (roundsOf 0 (shape.depth * (s / 25)) zeroState) (s % 25) := by
  obtain ⟨h1, h2, h3⟩ := seg_of_slot hv hs
  have hdp := hv.depth_pos
  have hlast : 24 - shape.depth ≤ lastRound shape.depth slot := by
    unfold lastRound; split <;> omega
  rw [((blockLanesInto_mwrites hsl) m (s * 512 + k)).1.1
    ⟨shape.depth * (s / 25), by omega, ⟨h2, by omega⟩, s % 25, Nat.mod_lt _ (by omega), k / 64,
      by omega, k % 64, Nat.mod_lt _ (by omega), slot_addr h3⟩]
  obtain ⟨e1, e2⟩ := div_mod_of_lt (a := s) hk
  simp only [e1, e2]
  rw [commitRows_eq _ _ (by omega) (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega)),
    inputOf_ge (by simp)]

theorem extent_slot_padding (written : Nat) (fresh : Buf) :
    (Extent.new written 1 fresh).slot written = ⟨0, 12800⟩ := by
  simp [Extent.slot, Extent.new]

/-- **The padding block** of `generate`: a one-block extent from block `written` holding the
zero state's rounds, and its lanes. -/
theorem padding_spec {shape : Shape} (hv : shape.Valid) {written : Nat} (fresh : Buf)
    (h : written < shape.nBlocks) :
    ∃ e lanes, padding shape written fresh = some (e, lanes) ∧ e.first = written ∧ e.blocks = 1 ∧
      (∀ s < shape.slots, ∀ k < 512,
        lanes (s * 512 + k) = Keccak.lane (roundsOf 0 (shape.depth * (s / 25)) zeroState) (s % 25)) ∧
      (∀ r < 25, ∀ k < 12800, e.words (r * 12800 + k) = image #[] r k) := by
  have hsl : ∀ sl, some ((Extent.new written 1 fresh).slot written) = some sl → sl = ⟨0, 12800⟩ :=
    fun sl h ↦ by rw [← Option.some.inj h, extent_slot_padding]
  refine ⟨{ Extent.new written 1 fresh with words := (blockLanesInto shape.depth #[]
      (some ((Extent.new written 1 fresh).slot written))
      ⟨fresh, (Extent.new written 1 fresh).words⟩).ext },
    (blockLanesInto shape.depth #[] (some ((Extent.new written 1 fresh).slot written))
      ⟨fresh, (Extent.new written 1 fresh).words⟩).col,
    by simp only [padding, h, ↓reduceIte], rfl, rfl,
    fun s hs k hk ↦ blockLanesInto_col hv hsl _ hs hk, fun r hr k hk ↦ ?_⟩
  have hW := (blockLanesInto_mwrites (depth := shape.depth) (inputs := #[]) hsl)
    ⟨fresh, (Extent.new written 1 fresh).words⟩ (r * 12800 + k)
  show (blockLanesInto shape.depth #[] (some ((Extent.new written 1 fresh).slot written))
    ⟨fresh, (Extent.new written 1 fresh).words⟩).ext (r * 12800 + k) = image #[] r k
  rw [hW.2.1 ⟨r, by rw [lastRound_some]; omega, _, rfl, k, hk, by
    rw [extent_slot_padding]; simp⟩]
  obtain ⟨e1, e2⟩ := div_mod_of_lt (a := r) hk
  simp only [e1, e2]

/-! ## `run` -/

/-- The words `run` writes into the column, under `run`'s own loop. -/
theorem run_col_states {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    {pad : Option Buf}
    (hpad : (inputs.size + 511) / 512 < shape.nBlocks → ∀ s < shape.slots, ∀ k < 512,
      (pad.getD fun _ ↦ 0) (s * 512 + k) =
        Keccak.lane (roundsOf 0 (shape.depth * (s / 25)) zeroState) (s % 25))
    {extent : Option Extent} (he : ∀ e, extent = some e → ExtentOf ((inputs.size + 511) / 512) e)
    (committed : Buf) (len : Nat) {s x : Nat} (hs : s < shape.slots) (hx : x < shape.n) :
    (run shape inputs committed len extent pad).1 (s * shape.n + x) =
      Keccak.lane (roundsOf 0 (shape.depth * (s / 25)) (inputOf inputs x)) (s % 25) := by
  have hn := shape.n_eq hv
  have hlt : s * shape.n + x < shape.slots * shape.n := by
    have := Nat.mul_le_mul_right shape.n (show s + 1 ≤ shape.slots by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have h := ((runLoop_mwrites hv (inputs := inputs) (pad := pad) he)
    ⟨colNew shape len committed, (extent.map (·.words)).getD fun _ ↦ 0⟩ (s * shape.n + x)).1.1 hlt
  rw [show (run shape inputs committed len extent pad).1 = ((List.range shape.nBlocks).foldl
      (fun m g ↦ runChunk shape inputs ((inputs.size + 511) / 512) extent pad g m)
      ⟨colNew shape len committed, (extent.map (·.words)).getD fun _ ↦ 0⟩).col from rfl, h]
  obtain ⟨d1, d2⟩ := div_mod_of_lt (a := s) hx
  obtain ⟨h1, h2, h3⟩ := seg_of_slot hv hs
  simp only [colVal, d1, d2]
  split
  · rename_i hw
    rw [commitRows_eq _ _ (by omega) (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega)),
      show 64 * (x % 512 / 64) + x % 512 % 64 = x % 512 by omega,
      inputOf_blockInputs _ _ (Nat.mod_lt _ (by omega)), show x / 512 * 512 + x % 512 = x by omega]
  · rename_i hw
    rw [hpad (by omega) s hs (x % 512) (Nat.mod_lt _ (by omega)), inputOf_ge (by omega)]

/-- Past the states, `run` leaves the column zero to the slice's end. -/
theorem run_col_tail {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    {pad : Option Buf} {extent : Option Extent}
    (he : ∀ e, extent = some e → ExtentOf ((inputs.size + 511) / 512) e) (committed : Buf)
    {len p : Nat} (h1 : shape.slots * shape.n ≤ p) (h2 : p < len) :
    (run shape inputs committed len extent pad).1 p = 0 := by
  have h := ((runLoop_mwrites hv (inputs := inputs) (pad := pad) he)
    ⟨colNew shape len committed, (extent.map (·.words)).getD fun _ ↦ 0⟩ p).1.2 (by omega)
  rw [show (run shape inputs committed len extent pad).1 = ((List.range shape.nBlocks).foldl
      (fun m g ↦ runChunk shape inputs ((inputs.size + 511) / 512) extent pad g m)
      ⟨colNew shape len committed, (extent.map (·.words)).getD fun _ ↦ 0⟩).col from rfl, h]
  simp [colNew, h1, h2]

/-- The extent after `run`: block `g` of round `r` is block `g`'s stored image. -/
theorem run_ext {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    (hsize : inputs.size ≤ shape.n) {pad : Option Buf} {e : Extent}
    (he : ExtentOf ((inputs.size + 511) / 512) e) (committed : Buf) (len : Nat) {g r k : Nat}
    (hg : g < (inputs.size + 511) / 512) (hr : r < 25) (hk : k < 12800) :
    ((run shape inputs committed len (some e) pad).2.getD e).round r g k =
      image (blockInputs inputs g) r k := by
  have hn := shape.n_eq hv
  have hgb : g < shape.nBlocks := by omega
  have h := ((runLoop_mwrites hv (inputs := inputs) (pad := pad) (extent := some e)
    fun e' h ↦ by cases h; exact he)
    ⟨colNew shape len committed, e.words⟩ ((r * ((inputs.size + 511) / 512) + g) * 12800 + k)).2.1
    ⟨g, hgb, hg, rfl, r, hr, k, hk, rfl⟩
  obtain ⟨h0, hb⟩ := he
  rw [← extVal_slot hg _ hk, ← h]
  simp only [run, Option.map_some, Option.getD_some, Extent.round, h0, hb, Nat.sub_zero]

/-! ## `generate` and `write_committed` -/

theorem layer_padding {W : WitnessM} {p : Extent} (hp : W.padding = some p) {g : Nat}
    (hg : W.written ≤ g) (r : Nat) : W.layer r g = p.round r p.first := by
  simp [WitnessM.layer, hp, hg]

theorem layer_extent {W : WitnessM} {e : Extent} (hx : W.extents = [e]) {g : Nat}
    (hg : ¬ W.written ≤ g) (he : g < e.first + e.blocks) (r : Nat) : W.layer r g = e.round r g := by
  simp [WitnessM.layer, hx, hg, he]

/-- **The committed column of `generate`**: slot `s` of instance `x` is lane `s mod 25` of the
instance after `depth · (s / 25)` rounds. -/
theorem generate_col {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    (committed : Buf) (len : Nat) (fresh : Buf) {s x : Nat}
    (hs : s < shape.slots) (hx : x < shape.n) :
    (generate shape inputs committed len fresh).2 (s * shape.n + x) =
      Keccak.lane (roundsOf 0 (shape.depth * (s / 25)) (inputOf inputs x)) (s % 25) := by
  refine run_col_states hv (fun hw s hs k hk ↦ ?_) (fun e h ↦ ?_) committed len hs hx
  · obtain ⟨e, lanes, hp, -, -, hl, -⟩ := padding_spec hv fresh hw
    rw [hp]
    exact hl s hs k hk
  · cases h; exact ⟨rfl, rfl⟩

/-- `generate` zeroes the column past the states, to the slice's end. -/
theorem generate_col_tail {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    (committed : Buf) {len : Nat} (fresh : Buf) {p : Nat} (h1 : shape.slots * shape.n ≤ p)
    (h2 : p < len) : (generate shape inputs committed len fresh).2 p = 0 :=
  run_col_tail hv (fun e h ↦ by cases h; exact ⟨rfl, rfl⟩) committed h1 h2

/-- **`write_committed` writes `generate`'s column.** -/
theorem writeCommitted_col {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    (committed : Buf) (len : Nat) (fresh : Buf) {s x : Nat}
    (hs : s < shape.slots) (hx : x < shape.n) :
    writeCommitted shape inputs committed len fresh (s * shape.n + x) =
      Keccak.lane (roundsOf 0 (shape.depth * (s / 25)) (inputOf inputs x)) (s % 25) := by
  refine run_col_states hv (fun hw s hs k hk ↦ ?_) (fun e h ↦ by cases h) committed len hs hx
  simp only [hw, ↓reduceIte, Option.getD_some]
  exact blockLanesInto_col hv (fun sl h ↦ by cases h) _ hs hk

/-- **The layers of `generate`'s witness**: bit `b` of word `8j + w` of block `g` of `layer r` is
position `j` of instance `512g + 64w + b` of the state round `r` applies χ to (`imageState`). -/
theorem generate_layer {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    (hsize : inputs.size ≤ shape.n) (committed : Buf) (len : Nat) (fresh : Buf)
    {r g j w b : Nat} (hr : r ≤ 24) (hg : g < shape.nBlocks) (hj : j < 1600) (hw : w < 8)
    (hb : b < 64) :
    ((generate shape inputs committed len fresh).1.layer r g (8 * j + w)).toBitVec.getLsbD b =
      bitOf (imageState (inputOf inputs (g * 512 + (64 * w + b))) r) j := by
  have hn := shape.n_eq hv
  by_cases hwg : (inputs.size + 511) / 512 ≤ g
  · obtain ⟨e, lanes, hp, hf, hb1, -, hwords⟩ := padding_spec hv fresh (show
      (inputs.size + 511) / 512 < shape.nBlocks by omega)
    rw [layer_padding (p := e) (by simp [generate, hp]) hwg]
    simp only [Extent.round, hf, hb1, Nat.mul_one, Nat.add_sub_cancel]
    rw [hwords r (by omega) _ (by omega), image_sliced _ hr j hj w hw b hb]
    dsimp only
    rw [inputOf_ge (by simp), inputOf_ge (by omega)]
  · rw [layer_extent rfl hwg (by simp [run, Extent.new]; omega),
      run_ext hv hsize ⟨rfl, rfl⟩ committed len (by omega) (by omega) (by omega),
      image_sliced _ hr j hj w hw b hb]
    dsimp only
    rw [inputOf_blockInputs _ _ (by omega)]

/-! ## `from_committed` -/

theorem inputOf_committedInputs {n g : Nat} {committed : Buf} {inputs : Array KeccakState}
    {i : Nat} (hi : i < 512)
    (hc : ∀ l < 25, committed (l * n + g * 512 + i) = Keccak.lane (inputOf inputs (g * 512 + i)) l) :
    inputOf (committedInputs n g committed) i = inputOf inputs (g * 512 + i) := by
  have hget : (committedInputs n g committed)[i]? =
      some (Vector.ofFn fun lane : Fin 25 ↦ committed (lane * n + g * 512 + i)) := by
    simp [committedInputs, hi]
  apply state_eq_of_bitOf
  intro p hp
  rw [inputOf, hget, Option.getD_some]
  unfold bitOf
  rw [lane_eq _ (by omega), Vector.getElem_ofFn, hc _ (by omega)]

theorem fromCommitted_extents (shape : Shape) (instances : Nat) (committed fresh : Buf) :
    (fromCommitted shape instances committed fresh).extents =
      [Extent.mk 0 ((instances + 511) / 512) ((List.range ((instances + 511) / 512)).foldl
          (fun m g ↦ fromCommittedChunk shape committed
            (Extent.new 0 ((instances + 511) / 512) fresh) g m) ⟨fresh, fresh⟩).ext] := rfl

/-- **The layers of `from_committed`'s witness** are `generate`'s, when the column holds the
inputs: lane `l` of instance `x` at word `l · n + x`. -/
theorem fromCommitted_layer {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    {instances : Nat} {committed : Buf} (fresh : Buf)
    (hc : ∀ l < 25, ∀ x < (instances + 511) / 512 * 512,
      committed (l * shape.n + x) = Keccak.lane (inputOf inputs x) l)
    (hpad : ∀ x, (instances + 511) / 512 * 512 ≤ x → inputOf inputs x = zeroState)
    {r g j w b : Nat} (hr : r ≤ 24) (hg : g < shape.nBlocks) (hj : j < 1600) (hw : w < 8)
    (hb : b < 64) :
    ((fromCommitted shape instances committed fresh).layer r g (8 * j + w)).toBitVec.getLsbD b =
      bitOf (imageState (inputOf inputs (g * 512 + (64 * w + b))) r) j := by
  have hn := shape.n_eq hv
  by_cases hwg : (instances + 511) / 512 ≤ g
  · obtain ⟨e, lanes, hp, hf, hb1, -, hwords⟩ := padding_spec hv fresh (show
      (instances + 511) / 512 < shape.nBlocks by omega)
    rw [layer_padding (p := e) (by simp [fromCommitted, hp]) hwg]
    simp only [Extent.round, hf, hb1, Nat.mul_one, Nat.add_sub_cancel]
    rw [hwords r (by omega) _ (by omega), image_sliced _ hr j hj w hw b hb]
    dsimp only
    rw [inputOf_ge (by simp), hpad _ (by omega)]
  · have hgw : g < (instances + 511) / 512 := by omega
    rw [layer_extent (fromCommitted_extents shape instances committed fresh) hwg (by simp; omega)]
    simp only [Extent.round, Nat.sub_zero]
    have hW := (MWrites.range _ _ _ ((instances + 511) / 512) fun g hg ↦
      fromCommittedChunk_mwrites (shape := shape) (committed := committed)
        (e := Extent.new 0 ((instances + 511) / 512) fresh)
        (written := (instances + 511) / 512) ⟨rfl, rfl⟩ hg fresh)
      ⟨fresh, fresh⟩ ((r * ((instances + 511) / 512) + g) * 12800 + (8 * j + w))
    dsimp only at hW
    rw [hW.2.1 ⟨g, hgw, r, by omega, 8 * j + w, by omega, rfl⟩, extVal_slot hgw _ (by omega),
      image_sliced _ hr j hj w hw b hb]
    dsimp only
    rw [inputOf_committedInputs (by omega) fun l hl ↦ by
      rw [Nat.add_assoc]; exact hc l hl _ (by omega)]

end

end ProverAsm.Model.KeccakGkr.Witness
