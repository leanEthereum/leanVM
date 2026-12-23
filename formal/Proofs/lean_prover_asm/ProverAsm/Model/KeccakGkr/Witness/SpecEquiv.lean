module

public import ProverAsm.Model.KeccakGkr.Witness.Equiv

/-!
# The witness against `Spec.Prover.KeccakLayer` and `Spec.Prover.Columns`

The statement reads the witness through the committed column alone: `inStateOf` (a segment's
starting state), `layerMasks` (the bits entering χ, sixteen instances to a pack) and, for the
execution's column, `qkeccakColumn`. Here, on `generate`'s output:

* `inStateOf_generate`: `inStateOf` on the committed column is the instance after the segment's
  rounds;
* `layerMasks_generate`: with a state committed every `12` rounds (two segments, as the statement
  fixes), each mask of `layerMasks` is a 16-bit pack of a word of the witness's layers, which is
  how the prover reads them (`packOf`);
* `generate_qkeccak`: on the input states of the `KECCAK` table's rows, the committed column is
  `qkeccakColumn`'s first `50` slots.
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier

@[expose] public section

/-- **`inStateOf` on `generate`'s column is the segment's starting state.** -/
theorem inStateOf_generate {shape : Shape} (hv : shape.Valid) (inputs : Array KeccakState)
    (committed : Buf) (len : Nat) (fresh : Buf) {m x : Nat} (hm : m < shape.segments)
    (hx : x < shape.n) :
    inStateOf (fun i ↦ K.ofLane ((generate shape inputs committed len fresh).2 i)) shape.nLog m x =
      roundsOf 0 (shape.depth * m) (inputOf inputs x) := by
  apply Vector.ext
  intro l hl
  simp only [inStateOf, Vector.getElem_ofFn]
  rw [show x + 2 ^ shape.nLog * (25 * m + l) = (25 * m + l) * shape.n + x by
      rw [Shape.n, Nat.mul_comm]; omega,
    generate_col hv committed len fresh (by unfold Shape.slots; omega) hx,
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega, lane_eq _ hl]

/-- The bits of a pack. -/
theorem testBit_packOf (v : UInt64) (q i : Nat) :
    (packOf v q).testBit i = (decide (i < 16) && v.toBitVec.getLsbD (i + 16 * q)) := by
  rw [packOf, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, ← UInt64.toNat_toBitVec]
  rfl

/-- **`layerMasks` on `generate`'s column are packs of the witness's layers**: with depth `12`
and `2^(P + 4)` instances, the mask of pack `z` at position `j`, `e` rounds into segment
`m = z / 2^P`, is the pack of instances `16 (z mod 2^P) ..` of word `8j + w` of the layer of round
`12m + e + 1`, in block `g`. -/
theorem layerMasks_generate {P : Nat} (hP : 5 ≤ P) {inputs : Array KeccakState}
    (hsize : inputs.size ≤ 2 ^ (P + 4)) (committed : Buf) (len : Nat) (fresh : Buf)
    {e z j : Nat} (he : e < 12) (hz : z < 2 ^ (P + 1)) (hj : j < 1600) :
    ((layerMasks (fun i ↦ K.ofLane ((generate ⟨P + 4, 12⟩ inputs committed len fresh).2 i)) P e).getD
        z #[]).getD j 0 =
      packOf ((generate ⟨P + 4, 12⟩ inputs committed len fresh).1.layer (12 * (z / 2 ^ P) + e + 1)
        (16 * (z % 2 ^ P) / 512) (8 * j + 16 * (z % 2 ^ P) % 512 / 64)) (16 * (z % 2 ^ P) % 64 / 16) := by
  have hv : (Shape.mk (P + 4) 12).Valid := ⟨by show 9 ≤ P + 4; omega, by show 0 < 12; decide, by show 12 ∣ 24; decide⟩
  have hn := (Shape.mk (P + 4) 12).n_eq hv
  have hn' : (Shape.mk (P + 4) 12).n = 2 ^ P * 16 := by
    show 2 ^ (P + 4) = _; rw [Nat.pow_add]
  have hm : z / 2 ^ P < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P)]
    rw [Nat.pow_succ] at hz
    omega
  have hy : z % 2 ^ P < 2 ^ P := Nat.mod_lt _ (Nat.two_pow_pos P)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [layerMasks, getD_ofFn _ hz, packMasks]
  dsimp only
  rw [getD_ofFn _ hj, testBit_packBits, testBit_packOf]
  by_cases hi : i < 16
  · rw [getD_ofFn _ hi]
    simp only [hi, decide_true, Bool.true_and]
    rw [inStateOf_generate hv inputs committed len fresh (show z / 2 ^ P < 24 / 12 by omega)
      (show i + 16 * (z % 2 ^ P) < (Shape.mk (P + 4) 12).n by omega)]
    dsimp only
    rw [roundsOf_roundsOf]
    have hl := generate_layer hv (show inputs.size ≤ (Shape.mk (P + 4) 12).n by
        rw [hn']; rw [Nat.pow_add] at hsize; exact hsize) committed len fresh
      (r := 12 * (z / 2 ^ P) + e + 1) (g := 16 * (z % 2 ^ P) / 512) (j := j)
      (w := 16 * (z % 2 ^ P) % 512 / 64) (b := i + 16 * (16 * (z % 2 ^ P) % 64 / 16))
      (by omega) (by omega) hj (by omega) (by omega)
    rw [hl]
    simp only [imageState, show 12 * (z / 2 ^ P) + e + 1 ≠ 0 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [show 16 * (z % 2 ^ P) / 512 * 512 + (64 * (16 * (z % 2 ^ P) % 512 / 64) +
        (i + 16 * (16 * (z % 2 ^ P) % 64 / 16))) = i + 16 * (z % 2 ^ P) by omega]
  · simp [hi]

/-- **`generate`'s column is the statement's `qkeccakColumn`** on the input states of the
`KECCAK` table's rows `R`, in its first `50` slots: the input lanes, then the lanes after twelve
rounds. -/
theorem generate_qkeccak {h : Nat} (hh : 9 ≤ h) {R : Array (Array K)} (committed : Buf) (len : Nat)
    (fresh : Buf) {i : Nat} (hi : i < 50 * 2 ^ h) :
    (generate ⟨h, 12⟩ (Array.ofFn fun x : Fin R.size ↦ inState R x) committed len fresh).2 i =
      ((qkeccakColumn R h (midStates R h)).getD i 0).lane := by
  have hv : (Shape.mk h 12).Valid := ⟨hh, by show 0 < 12; decide, by show 12 ∣ 24; decide⟩
  have hp := Nat.two_pow_pos h
  have hs : i / 2 ^ h < (Shape.mk h 12).slots := by
    show i / 2 ^ h < 25 * (24 / 12)
    rw [Nat.div_lt_iff_lt_mul hp]; omega
  have hx : i % 2 ^ h < (Shape.mk h 12).n := Nat.mod_lt _ hp
  have hi' : i < 2 ^ (h + 6) := by rw [Nat.pow_add]; omega
  have hin : inputOf (Array.ofFn fun x : Fin R.size ↦ inState R x) (i % 2 ^ h) =
      if i % 2 ^ h < R.size then inState R (i % 2 ^ h) else zeroState := by
    unfold inputOf
    split
    · rename_i hr; simp [hr]
    · rename_i hr; simp [hr]
  have hdec : i = i / 2 ^ h * (Shape.mk h 12).n + i % 2 ^ h := (Nat.div_add_mod' i (2 ^ h)).symm
  have hc := generate_col hv (inputs := Array.ofFn fun x : Fin R.size ↦ inState R x) committed len
    fresh hs hx
  rw [← hdec] at hc
  rw [hc, hin, qkeccakColumn]
  dsimp only
  rw [getD_ofFn _ hi']
  dsimp only
  have h50 : i / 2 ^ h < 50 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
  generalize i / 2 ^ h = s at h50 ⊢
  generalize hxg : i % 2 ^ h = x at hx ⊢
  have hx' : x < 2 ^ h := hx
  by_cases h25 : s < 25
  · simp only [h25, ↓reduceIte, Nat.div_eq_of_lt h25, Nat.mod_eq_of_lt h25, Nat.mul_zero]
    rw [show ∀ a, roundsOf 0 0 a = a from fun _ ↦ rfl]
    by_cases hr : x < R.size
    · simp only [hr, ↓reduceIte, inState]
      rw [lane_eq _ h25, Vector.getElem_ofFn]
    · simp only [hr, ↓reduceIte, lane_zeroState]
      simp [cellAt, hr]
      rfl
  · simp only [h25, h50, ↓reduceIte, show s / 25 = 1 by omega, show s % 25 = s - 25 by omega,
      Nat.mul_one, laneK, midStates]
    rw [getD_ofFn _ hx']
    by_cases hr : x < R.size <;> simp only [hr, ↓reduceIte] <;> rfl

end

end ProverAsm.Model.KeccakGkr.Witness
