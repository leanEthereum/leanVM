/-
  LeanVM.Guest.B1.Sig.SphincsHonestKey

  The FORS key's stream and rows at the honest words: the roots' places in the stream, the three
  blocks of its hash.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestFors
import LeanVM.Core.Value.KeccakSponge
import LeanVM.Guest.B1.Sig.SpVerifyParts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The FORS key's stream

The FORS key hashes `P ‖ ADRS ‖ roots` (`shKeyInput`, `382` bytes) in three blocks of its padded
message `keyQ`. Its stream is hinted from cell `5` (bytes `80` on), each cell the stream's bytes
(the first `82` zero, then the roots from the third), its last cell (`23`) from the edges and the
padding's `0x01`. So every byte of the stream from `82` is the padded message's (`grid_byte`), the
roots sit where `chain_end` writes them (`rootsPlaced`) and the blocks' cells are the padded
message's bytes in their layouts.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value
  LeanVM.Core.Value.Keccak

@[expose] public section

section Key

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

theorem length_shKeyInput : (shKeyInput pk m σ).length = 382 := by
  simp only [shKeyInput, List.length_append, length_shP, length_shRoots, HashSig.address,
    spv_length_bigEndian']

/-- The key's padded message. -/
def keyQ (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List UInt8 :=
  padBytes (shKeyInput pk m σ)

theorem keyQ_eq : keyQ pk m σ = shKeyInput pk m σ ++ (1 :: List.replicate 24 0 ++ [128]) := by
  have hl := length_shKeyInput (pk := pk) (m := m) (σ := σ)
  have e : ((shKeyInput pk m σ).drop 272).length = 110 := by simp [hl]
  unfold keyQ padBytes
  rw [hl, show 382 / rate = 2 from rfl, show rate * 2 = 272 from rfl, padBlock_short (by rw [e]; omega), e]
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc, List.take_append_drop]

theorem length_keyQ : (keyQ pk m σ).length = 408 := by
  rw [keyQ_eq]; simp [length_shKeyInput]

/-- The stream's input: zeros, then the roots from the third. -/
def keyInp (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List UInt8 :=
  List.replicate 82 0 ++ (shRoots pk m σ).drop 40

theorem length_keyInp : (keyInp pk m σ).length = 382 := by
  simp [keyInp, length_shRoots]

theorem getD_drop' (l : List UInt8) (n k : ℕ) : (l.drop n).getD k 0 = l.getD (n + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **From byte `82` the stream's input is the message's.** -/
theorem keyInp_getD {j : ℕ} (h1 : 82 ≤ j) (h2 : j < 382) :
    (keyInp pk m σ).getD j 0 = (shKeyInput pk m σ).getD j 0 := by
  have hP := length_shP (pk := pk)
  unfold keyInp shKeyInput
  have hl : (shP pk ++ HashSig.address 0 (shTree pk m σ) Sphincs.OverPermutation.AddressType.forsRoots (shLeaf pk m σ)).length =
      42 := by simp [hP, HashSig.address]
  rw [getD_append_right' (by simp; omega), getD_drop', getD_append_right' (by omega)]
  simp only [List.length_replicate, hl]
  congr 1
  omega

theorem keyQ_getD_lt {j : ℕ} (h : j < 382) : (keyQ pk m σ).getD j 0 = (shKeyInput pk m σ).getD j 0 := by
  rw [keyQ_eq, getD_append_left' (by rw [length_shKeyInput]; exact h)]

theorem keyQ_getD_382 : (keyQ pk m σ).getD 382 0 = 1 := by
  rw [keyQ_eq, getD_append_right' (by rw [length_shKeyInput])]
  simp [length_shKeyInput]

theorem keyQ_getD_pad {j : ℕ} (h1 : 383 ≤ j) (h2 : j < 407) : (keyQ pk m σ).getD j 0 = 0 := by
  rw [keyQ_eq, getD_append_right' (by rw [length_shKeyInput]; omega), length_shKeyInput]
  obtain ⟨i, hi⟩ : ∃ i, j - 382 = i + 1 := ⟨j - 383, by omega⟩
  rw [hi, List.cons_append, List.getD_cons_succ, getD_append_left' (by simp; omega),
    List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem keyQ_getD_407 : (keyQ pk m σ).getD 407 0 = 128 := by
  rw [keyQ_eq, getD_append_right' (by rw [length_shKeyInput]; omega), length_shKeyInput]
  rfl

theorem keyQ_getD_late {j : ℕ} (h : 408 ≤ j) : (keyQ pk m σ).getD j 0 = 0 :=
  getD_of_length_le (by rw [length_keyQ]; exact h)

/-! ## The stream's cells -/

theorem spRootsLast_eq : spRootsLast = 23 := rfl
theorem gridStart_eq : gridStart = 4 := rfl

/-- **A hinted grid cell** `k ≥ 1` holds the stream's bytes `16 (4 + k)` on. -/
theorem rho_rgTm_hint {k : ℕ} (hk1 : 1 ≤ k) (hk : k < 19) :
    (spRgTm k : Tm SphName).eval (sphHonest pk m σ rd bb p) =
      Prover.cellOfBytes ((keyInp pk m σ).drop (16 * (4 + k))) := by
  have hne : k ≠ spRootsLast - gridStart := by rw [spRootsLast_eq, gridStart_eq]; omega
  simp only [spRgTm, hne, show k ≠ 0 by omega, ↓reduceIte, Tm.eval]
  show ((Prover.keyStream (shRoots pk m σ)).1).getD (k - 1) 0 = _
  simp only [Prover.keyStream, length_shRoots, Prover.grid0, keyInp]
  have hlt : k - 1 < (42 + 340 - 1) / 16 - 5 := by norm_num; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hlt]
  simp only [Option.map_some, Option.getD_some, show 5 + 1 * (k - 1) = 4 + k by omega]

/-- **The stream's last cell** holds the edges and the padding's `0x01`. -/
theorem rho_rgTm_edge : (spRgTm 19 : Tm SphName).eval (sphHonest pk m σ rd bb p) =
    eOfNat192 (leNat (edgeLo (shRoots pk m σ)) + 2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48)) := by
  have h : (19 : ℕ) = spRootsLast - gridStart := by rw [spRootsLast_eq, gridStart_eq]
  have e1 := leNat_edgeHi_roots (pk := pk) (m := m) (σ := σ)
  have e0 : leNat (edgeLo (shRoots pk m σ)) < 2 ^ 64 := by
    have := leNat_lt (edgeLo (shRoots pk m σ))
    rwa [length_edgeLo_roots, show (256 : ℕ) ^ 8 = 2 ^ 64 by norm_num] at this
  simp only [spRgTm, ← h, ↓reduceIte, show (19 : ℕ) ≠ 0 by omega]
  show shEdgeE pk m σ 0 + yW * (shEdgeE pk m σ 1 + word (2 ^ 48) 0) = _
  rw [shEdge0_roots, shEdge1_roots, word_eq0 e0, word_eq0 (by omega), word_eq0 (show 2 ^ 48 < 2 ^ 64 by norm_num),
    ← eOfNat192_xor, xor_pow e1, yW_eq, y_mul_eOfNat192 (by omega), ← eOfNat192_xor,
    xor_lt_mul e0]

/-- **The last cell's bytes**: the edges' bytes, the padding's `0x01`, a zero. -/
theorem cellBytes_rgTm_edge : cellBytes ((spRgTm 19 : Tm SphName).eval (sphHonest pk m σ rd bb p)) =
    edgeLo (shRoots pk m σ) ++ (edgeHi (shRoots pk m σ) ++ [1, 0]) := by
  have e1 := leNat_edgeHi_roots (pk := pk) (m := m) (σ := σ)
  have e0 : leNat (edgeLo (shRoots pk m σ)) < 2 ^ 64 := by
    have := leNat_lt (edgeLo (shRoots pk m σ))
    rwa [length_edgeLo_roots, show (256 : ℕ) ^ 8 = 2 ^ 64 by norm_num] at this
  rw [rho_rgTm_edge, cellBytes_eOfNat192_lt (by omega)]
  have hN : leNat (edgeLo (shRoots pk m σ)) + 2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) < 2 ^ 128 := by
    omega
  have a := leBytes_append (leNat (edgeLo (shRoots pk m σ)) + 2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48)) 8 8
  rw [show 8 + 8 = 16 from rfl] at a
  rw [← a, pow256, show 8 * 8 = 64 from rfl]
  have b0 : (leNat (edgeLo (shRoots pk m σ)) + 2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48)) / 2 ^ 64 =
      leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48 := by omega
  rw [b0]
  have b1 : leBytes (leNat (edgeLo (shRoots pk m σ)) + 2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48)) 8 =
      edgeLo (shRoots pk m σ) := by
    rw [← leBytes_mod _ 8, pow256, show 8 * 8 = 64 from rfl, show leNat (edgeLo (shRoots pk m σ)) +
      2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) = leNat (edgeLo (shRoots pk m σ)) +
      2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) from rfl, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt e0]
    have := leBytes_leNat (edgeLo (shRoots pk m σ))
    rwa [length_edgeLo_roots] at this
  rw [b1]
  refine congrArg (edgeLo (shRoots pk m σ) ++ ·) ?_
  have c := leBytes_append (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) 6 2
  rw [show 6 + 2 = 8 from rfl] at c
  rw [← c]
  have c0 : leBytes (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) 6 = edgeHi (shRoots pk m σ) := by
    rw [← leBytes_mod _ 6, pow256, show 8 * 6 = 48 from rfl, Nat.add_mod_right, Nat.mod_eq_of_lt e1]
    have := leBytes_leNat (edgeHi (shRoots pk m σ))
    rwa [length_edgeHi_roots] at this
  have c1 : (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) / 256 ^ 6 = 1 := by
    rw [pow256, show 8 * 6 = 48 from rfl, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt e1]
  rw [c0, c1]
  rfl

theorem edgeLo_eq : edgeLo (shRoots pk m σ) = ((keyInp pk m σ).drop 368).take 8 := by
  simp only [edgeLo, keyInp, length_shRoots]

theorem edgeHi_eq : edgeHi (shRoots pk m σ) = ((keyInp pk m σ).drop 376).take 8 := by
  simp only [edgeHi, keyInp, length_shRoots]

theorem getD_take8 (l : List UInt8) {r : ℕ} (hr : r < 8) : (l.take 8).getD r 0 = l.getD r 0 := by
  simp [List.getD_eq_getElem?_getD, hr]

/-- **Every byte of the stream from `82` is the padded message's.** -/
theorem grid_byte {pos : ℕ} (h1 : 82 ≤ pos) (h2 : pos < 384) :
    (cellBytes ((spRgTm (pos / 16 - 4) : Tm SphName).eval (sphHonest pk m σ rd bb p))).getD (pos % 16) 0 =
      (keyQ pk m σ).getD pos 0 := by
  have hr : pos % 16 < 16 := Nat.mod_lt _ (by norm_num)
  by_cases hp : pos < 368
  · have hk : pos / 16 - 4 < 19 := by omega
    rw [rho_rgTm_hint (by omega) hk, sph_cellBytes_cellOfBytes (by rw [List.length_drop, length_keyInp]; omega),
      List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hr, ← List.getD_eq_getElem?_getD, getD_drop',
      show 16 * (4 + (pos / 16 - 4)) + pos % 16 = pos by omega, keyInp_getD h1 (by omega),
      keyQ_getD_lt (by omega)]
  · rw [show pos / 16 - 4 = 19 by omega, cellBytes_rgTm_edge, edgeLo_eq, edgeHi_eq]
    have hlk := length_keyInp (pk := pk) (m := m) (σ := σ)
    have hA : (((keyInp pk m σ).drop 368).take 8).length = 8 := by simp [hlk]
    have hB : (((keyInp pk m σ).drop 376).take 8).length = 6 := by simp [hlk]
    by_cases h8 : pos % 16 < 8
    · rw [getD_append_left' (by rw [hA]; omega), getD_take8 _ h8, getD_drop',
        keyInp_getD (j := 368 + pos % 16) (by omega) (by omega), keyQ_getD_lt (j := pos) (by omega),
        show 368 + pos % 16 = pos by omega]
    · by_cases h14 : pos % 16 < 14
      · rw [getD_append_right' (by rw [hA]; omega), hA, getD_append_left' (by rw [hB]; omega),
          getD_take8 _ (show pos % 16 - 8 < 8 by omega), getD_drop',
          keyInp_getD (j := 376 + (pos % 16 - 8)) (by omega) (by omega), keyQ_getD_lt (j := pos) (by omega),
          show 376 + (pos % 16 - 8) = pos by omega]
      · rw [getD_append_right' (by rw [hA]; omega), hA, getD_append_right' (by rw [hB]; omega), hB]
        by_cases h15 : pos % 16 = 14
        · rw [show pos = 382 by omega, keyQ_getD_382]
          rw [show 382 % 16 - 8 - 6 = 0 by norm_num]
          rfl
        · rw [keyQ_getD_pad (by omega) (by omega), show pos % 16 - 8 - 6 = 1 by omega]
          rfl

theorem cellByte_eq_getD (c : E) {r : ℕ} (hr : r < 16) : cellByte c r = (cellBytes c).getD r 0 := by
  have := getD_cellsBytes [c] r
  rw [show cellsBytes [c] = cellBytes c from by simp [cellsBytes], Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr] at this
  simpa using this.symm

theorem rgTm_limb2 (k : ℕ) : ((spRgTm k : Tm SphName).eval (sphHonest pk m σ rd bb p)).limb 2 = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    exact limb_zero 2
  by_cases hk : k = spRootsLast - gridStart
  · subst hk
    have : spRootsLast - gridStart = 19 := by rw [spRootsLast_eq, gridStart_eq]
    rw [this, rho_rgTm_edge]
    refine eOfNat192_limb2 ?_
    have e1 := leNat_edgeHi_roots (pk := pk) (m := m) (σ := σ)
    have e0 : leNat (edgeLo (shRoots pk m σ)) < 2 ^ 64 := by
      have := leNat_lt (edgeLo (shRoots pk m σ))
      rwa [length_edgeLo_roots, show (256 : ℕ) ^ 8 = 2 ^ 64 by norm_num] at this
    omega
  · simp only [spRgTm, hk, hk0, ↓reduceIte, Tm.eval]
    show (((Prover.keyStream (shRoots pk m σ)).1).getD (k - 1) 0).limb 2 = 0
    unfold Prover.keyStream
    simp only []
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases hk' : (List.range' Prover.grid0 (((42 + (shRoots pk m σ).length - 1) / 16) - Prover.grid0))[k - 1]? with _ | k'
    · simp [limb_zero]
    · simp only [Option.map_some, Option.getD_some]
      rfl

theorem getD_take20 (l : List UInt8) {r : ℕ} (hr : r < 20) : (l.take 20).getD r 0 = l.getD r 0 := by
  simp [List.getD_eq_getElem?_getD, hr]

theorem shFors10_getD {ch i : ℕ} (hch : ch < 17) (hi : i < 20) :
    (shFors pk m σ ch 10).getD i 0 = (shRoots pk m σ).getD (20 * ch + i) 0 := by
  have hf := drop_take_flatMap (f := fun c => shFors pk m σ c 10) (k := 20) (fun _ => length_forsAt 10) 17 ch hch
  have e : shRoots pk m σ = (List.range 17).flatMap fun c => shFors pk m σ c 10 := rfl
  rw [e, ← hf, getD_take20 _ hi, getD_drop']

theorem keyQ_roots {pos : ℕ} (h1 : 42 ≤ pos) (h2 : pos < 382) :
    (keyQ pk m σ).getD pos 0 = (shRoots pk m σ).getD (pos - 42) 0 := by
  rw [keyQ_getD_lt h2, shKeyInput]
  have hl : (shP pk ++ HashSig.address 0 (shTree pk m σ) Sphincs.OverPermutation.AddressType.forsRoots (shLeaf pk m σ)).length =
      42 := by simp [length_shP, HashSig.address]
  rw [getD_append_right' (by rw [hl]; exact h1), hl]

/-- **The roots are written where the key's input holds them.** -/
theorem rootsPlaced : RootsPlaced pk m σ rd bb p := by
  intro ch hch
  by_cases h2 : ch / 2 = 0
  · have hce : chainEndCells (fun k => (sv (.rv k) : Tm SphName)) spRgTm ch = [sv (.rv (2 * ch)), sv (.rv (2 * ch + 1))] := by
      simp [chainEndCells, h2]
    have hat : chainEndAt ch = 0 := by simp [chainEndAt, h2]
    rw [hce, hat]
    have h0 : sphHonest pk m σ rd bb p (.rv (2 * ch)) = slotCell (shFors pk m σ ch 10) 0 := by
      show slotCell (shFors pk m σ (2 * ch / 2) 10) (2 * ch % 2) = _
      rw [show 2 * ch / 2 = ch by omega, show 2 * ch % 2 = 0 by omega]
    have h1 : sphHonest pk m σ rd bb p (.rv (2 * ch + 1)) = slotCell (shFors pk m σ ch 10) 1 := by
      show slotCell (shFors pk m σ ((2 * ch + 1) / 2) 10) ((2 * ch + 1) % 2) = _
      rw [show (2 * ch + 1) / 2 = ch by omega, show (2 * ch + 1) % 2 = 1 by omega]
    refine ⟨by rw [placedCells_zero]; rfl, ?_, ?_⟩
    · show placedBytes (placeAt 0) [sphHonest pk m σ rd bb p (.rv (2 * ch)), sphHonest pk m σ rd bb p (.rv (2 * ch + 1))] = _
      rw [h0, h1]
      exact (slot_facts (length_forsAt 10)).1
    · intro x hx
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · show (sphHonest pk m σ rd bb p (.rv (2 * ch))).limb 2 = 0
        rw [h0]; exact slotCell_limb2 _ _
      · show (sphHonest pk m σ rd bb p (.rv (2 * ch + 1))).limb 2 = 0
        rw [h1]; exact slotCell_limb2 _ _
  · have hch2 : 2 ≤ ch := by omega
    have hce : chainEndCells (fun k => (sv (.rv k) : Tm SphName)) spRgTm ch =
        (List.range (placedCells (gridPlace ch))).map fun k => spRgTm ((42 + 20 * ch) / 16 - gridStart + k) := by
      simp [chainEndCells, h2]
    have hat : chainEndAt ch = (42 + 20 * ch) % 16 := by simp [chainEndAt, h2]
    have hpl : placeAt ((42 + 20 * ch) % 16) = gridPlace ch := Fin.ext (by simp [placeAt, gridPlace]; omega)
    have hn : placedCells (gridPlace ch) = ((42 + 20 * ch) % 16 + 20 + 15) / 16 := by
      simp only [placedCells, gridPlace, placedCellsAt, keccakValueBytes]
      omega
    rw [hce, hat, hpl]
    refine ⟨by simp, ?_, ?_⟩
    · rw [List.map_map, placedBytes_cellBytes]
      have hG : ∀ q, q < placedCells (gridPlace ch) → ∀ r, r < 16 →
          42 + 20 * ch ≤ 16 * ((42 + 20 * ch) / 16 + q) + r →
          (cellsBytes ((List.range (placedCells (gridPlace ch))).map
            (Tm.eval (sphHonest pk m σ rd bb p) ∘ fun k => spRgTm ((42 + 20 * ch) / 16 - gridStart + k)))).getD
            (16 * q + r) 0 = (keyQ pk m σ).getD (16 * ((42 + 20 * ch) / 16 + q) + r) 0 := by
        intro q hq r hr hpos
        have hq' : q < ((42 + 20 * ch) % 16 + 20 + 15) / 16 := by rwa [hn] at hq
        rw [getD_cellsBytes, show (16 * q + r) / 16 = q by omega, show (16 * q + r) % 16 = r by omega,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]
        simp only [Option.map_some, Option.getD_some, Function.comp]
        rw [cellByte_eq_getD _ hr]
        have := grid_byte (pk := pk) (m := m) (σ := σ) (rd := rd) (bb := bb) (p := p)
          (pos := 16 * ((42 + 20 * ch) / 16 + q) + r) (by omega) (by omega)
        rw [show (16 * ((42 + 20 * ch) / 16 + q) + r) / 16 - 4 = (42 + 20 * ch) / 16 - gridStart + q by
          rw [gridStart_eq]; omega, show (16 * ((42 + 20 * ch) / 16 + q) + r) % 16 = r by omega] at this
        exact this
      have hc : (gridPlace ch).val * 2 = (42 + 20 * ch) % 16 := by simp [gridPlace]; omega
      have hfl : (shFors pk m σ ch 10).length = 20 := length_forsAt 10
      have hlen : (((cellsBytes ((List.range (placedCells (gridPlace ch))).map
          (Tm.eval (sphHonest pk m σ rd bb p) ∘ fun k => spRgTm ((42 + 20 * ch) / 16 - gridStart + k)))).drop
          (2 * (gridPlace ch).val)).take keccakValueBytes).length = 20 := by
        simp only [List.length_take, List.length_drop, length_cellsBytes, List.length_map, List.length_range,
          keccakValueBytes]
        omega
      refine ext_getD (by rw [hlen, hfl]) fun i hi => ?_
      rw [hlen] at hi
      have hi20 : i < 20 := hi
      rw [show keccakValueBytes = 20 from rfl, getD_take20 _ hi20, getD_drop',
        shFors10_getD hch hi20]
      have hq : ((2 * (gridPlace ch).val + i) / 16) < placedCells (gridPlace ch) := by
        rw [hn]; omega
      have := hG ((2 * (gridPlace ch).val + i) / 16) hq ((2 * (gridPlace ch).val + i) % 16) (Nat.mod_lt _ (by norm_num))
        (by omega)
      rw [show 16 * ((2 * (gridPlace ch).val + i) / 16) + (2 * (gridPlace ch).val + i) % 16 =
        2 * (gridPlace ch).val + i by omega] at this
      rw [this, show 16 * ((42 + 20 * ch) / 16 + (2 * (gridPlace ch).val + i) / 16) +
        (2 * (gridPlace ch).val + i) % 16 = 42 + 20 * ch + i by omega, keyQ_roots (by omega) (by omega),
        show 42 + 20 * ch + i - 42 = 20 * ch + i by omega]
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
      exact rgTm_limb2 (pk := pk) (m := m) (σ := σ) (rd := rd) (bb := bb) (p := p) _

end Key

end
end LeanVM.Guest.B1.Sig
