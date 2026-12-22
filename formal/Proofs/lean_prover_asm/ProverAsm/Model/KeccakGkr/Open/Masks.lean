module

public import ProverAsm.Model.KeccakGkr.Witness.SpecEquiv

/-!
# The committed segments and the masks of `from_committed`'s witness

The prover commits with `Witness::write_committed` (or `generate`) and rebuilds the witness with
`Witness::from_committed`. On a column whose slot `25m + l` of instance `x` is lane `l` of the
instance after `12m` rounds (`ColOf`, which `writeCommitted_col` and `generate_col` give):

* `inStateOf_colOf`: the statement's `inStateOf` is the instance after the segment's rounds, so the
  committed segment-1 state is twelve rounds of the segment-0 state (`inStateOf_one`);
* `layerMasks_fromCommitted`: every mask of the statement's `layerMasks`, in both segments, is a
  16-bit pack of a word of `from_committed`'s layers, as the prover reads them;
* `masks_fromCommitted`: the same in the layer prover's indexing, pack `q` of block `g` of segment
  `m`.
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier

@[expose] public section

/-- The committed column of the inputs `inputs` at `2^(P + 4)` instances, a state every `12`
rounds: slot `s < 50` of instance `x` is lane `s mod 25` after `12·(s / 25)` rounds. -/
def ColOf (P : Nat) (inputs : Array KeccakState) (c : Buf) : Prop :=
  ∀ s < 50, ∀ x < 2 ^ (P + 4),
    c (s * 2 ^ (P + 4) + x) = Keccak.lane (roundsOf 0 (12 * (s / 25)) (inputOf inputs x)) (s % 25)

theorem colOf_writeCommitted (P : Nat) (hP : 5 ≤ P) (inputs : Array KeccakState)
    (committed : Buf) (len : Nat) (fresh : Buf) :
    ColOf P inputs (writeCommitted ⟨P + 4, 12⟩ inputs committed len fresh) := by
  intro s hs x hx
  exact writeCommitted_col ⟨by show 9 ≤ P + 4; omega, by show 0 < 12; decide,
    by show 12 ∣ 24; decide⟩ committed len fresh (s := s) (by show s < 25 * (24 / 12); omega) hx

theorem colOf_generate (P : Nat) (hP : 5 ≤ P) (inputs : Array KeccakState)
    (committed : Buf) (len : Nat) (fresh : Buf) :
    ColOf P inputs (generate ⟨P + 4, 12⟩ inputs committed len fresh).2 := by
  intro s hs x hx
  exact generate_col ⟨by show 9 ≤ P + 4; omega, by show 0 < 12; decide,
    by show 12 ∣ 24; decide⟩ committed len fresh (s := s) (by show s < 25 * (24 / 12); omega) hx

/-- **`inStateOf` on the committed column** is the instance after the segment's rounds. -/
theorem inStateOf_colOf {P : Nat} {inputs : Array KeccakState} {c : Buf} (hc : ColOf P inputs c)
    {m x : Nat} (hm : m < 2) (hx : x < 2 ^ (P + 4)) :
    inStateOf (fun i ↦ K.ofLane (c i)) (P + 4) m x = roundsOf 0 (12 * m) (inputOf inputs x) := by
  apply Vector.ext
  intro l hl
  simp only [inStateOf, Vector.getElem_ofFn]
  rw [show x + 2 ^ (P + 4) * (25 * m + l) = (25 * m + l) * 2 ^ (P + 4) + x by
      rw [Nat.mul_comm]; omega,
    hc _ (by omega) _ hx, show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega,
    lane_eq _ hl]

/-- **The committed segment-1 state is twelve rounds of the segment-0 state.** -/
theorem inStateOf_one {P : Nat} {inputs : Array KeccakState} {c : Buf} (hc : ColOf P inputs c)
    {x : Nat} (hx : x < 2 ^ (P + 4)) :
    inStateOf (fun i ↦ K.ofLane (c i)) (P + 4) 1 x =
      roundsOf 0 12 (inStateOf (fun i ↦ K.ofLane (c i)) (P + 4) 0 x) := by
  rw [inStateOf_colOf hc (by decide) hx, inStateOf_colOf hc (by decide) hx]
  rfl

/-- **`layerMasks` on the committed column are packs of `from_committed`'s layers**: the mask of
pack `z` at position `j`, `e` rounds into segment `m = z / 2^P`, is the pack of instances
`16 (z mod 2^P) ..` of word `8j + w` of the layer of round `12m + e + 1`, in block `g`. -/
theorem layerMasks_fromCommitted {P : Nat} (hP : 5 ≤ P) {inputs : Array KeccakState}
    (hsize : inputs.size ≤ 2 ^ (P + 4)) {c : Buf} (hc : ColOf P inputs c) (fresh : Buf)
    {e z j : Nat} (he : e < 12) (hz : z < 2 ^ (P + 1)) (hj : j < 1600) :
    ((layerMasks (fun i ↦ K.ofLane (c i)) P e).getD z #[]).getD j 0 =
      packOf ((fromCommitted ⟨P + 4, 12⟩ inputs.size c fresh).layer (12 * (z / 2 ^ P) + e + 1)
        (16 * (z % 2 ^ P) / 512) (8 * j + 16 * (z % 2 ^ P) % 512 / 64)) (16 * (z % 2 ^ P) % 64 / 16) := by
  have hv : (Shape.mk (P + 4) 12).Valid :=
    ⟨by show 9 ≤ P + 4; omega, by show 0 < 12; decide, by show 12 ∣ 24; decide⟩
  have hn' : (Shape.mk (P + 4) 12).n = 2 ^ P * 16 := by
    show 2 ^ (P + 4) = _; rw [Nat.pow_add]
  have h512 : (inputs.size + 511) / 512 * 512 ≤ 2 ^ (P + 4) := by
    have : 512 ∣ 2 ^ (P + 4) := (Nat.pow_dvd_pow 2 (by omega : 9 ≤ P + 4) : 2 ^ 9 ∣ _)
    obtain ⟨t, ht⟩ := this
    rw [ht]; omega
  have hm : z / 2 ^ P < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P)]
    rw [Nat.pow_succ] at hz
    omega
  have hy : z % 2 ^ P < 2 ^ P := Nat.mod_lt _ (Nat.two_pow_pos P)
  have hP32 : 2 ^ P = 2 ^ (P - 5) * 32 := by
    rw [show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add]; congr 1; omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [layerMasks, getD_ofFn _ hz, packMasks]
  dsimp only
  rw [getD_ofFn _ hj, testBit_packBits, testBit_packOf]
  by_cases hi : i < 16
  · rw [getD_ofFn _ hi]
    simp only [hi, decide_true, Bool.true_and]
    rw [inStateOf_colOf hc hm (show i + 16 * (z % 2 ^ P) < 2 ^ (P + 4) by
      rw [Nat.pow_add]; omega)]
    rw [roundsOf_roundsOf]
    have hl := fromCommitted_layer hv (inputs := inputs) (instances := inputs.size) (committed := c)
      fresh (fun l hl x hx ↦ by
        have := hc l (by omega) x (by show x < 2 ^ (P + 4); omega)
        rw [Nat.div_eq_of_lt hl, Nat.mul_zero, Nat.mod_eq_of_lt hl] at this
        exact this)
      (fun x hx ↦ inputOf_ge (by omega))
      (r := 12 * (z / 2 ^ P) + e + 1) (g := 16 * (z % 2 ^ P) / 512) (j := j)
      (w := 16 * (z % 2 ^ P) % 512 / 64) (b := i + 16 * (16 * (z % 2 ^ P) % 64 / 16))
      (by omega) (by rw [Shape.nBlocks, hn']; omega) hj (by omega) (by omega)
    rw [hl]
    simp only [imageState, show 12 * (z / 2 ^ P) + e + 1 ≠ 0 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [show 16 * (z % 2 ^ P) / 512 * 512 + (64 * (16 * (z % 2 ^ P) % 512 / 64) +
        (i + 16 * (16 * (z % 2 ^ P) % 64 / 16))) = i + 16 * (z % 2 ^ P) by omega]
  · simp [hi]

/-- **`layerMasks` in the layer prover's indexing**: pack `q < 32` of block `g` of segment `m`,
layer `step` (the masks `e = 11 - step` rounds into the segment, of round `12(m + 1) - step`), is
pack `q mod 4` of word `8j + q / 4` of block `g` of `from_committed`'s layer of that round. -/
theorem masks_fromCommitted {P : Nat} (hP : 5 ≤ P) {inputs : Array KeccakState}
    (hsize : inputs.size ≤ 2 ^ (P + 4)) {c : Buf} (hc : ColOf P inputs c) (fresh : Buf)
    {step m g q j : Nat} (hstep : step < 12) (hm : m < 2) (hg : g < 2 ^ (P - 5)) (hq : q < 32)
    (hj : j < 1600) :
    ((layerMasks (fun i ↦ K.ofLane (c i)) P (11 - step)).getD (q + 32 * g + 2 ^ P * m) #[]).getD j 0 =
      packOf ((fromCommitted ⟨P + 4, 12⟩ inputs.size c fresh).layer (12 * (m + 1) - step) g
        (8 * j + q / 4)) (q % 4) := by
  have hP5 : 2 ^ P = 2 ^ (P - 5) * 32 := by
    rw [show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add]; congr 1; omega
  have hlt : q + 32 * g < 2 ^ P := by rw [hP5]; omega
  have hz : q + 32 * g + 2 ^ P * m < 2 ^ (P + 1) := by
    have := Nat.mul_le_mul_left (2 ^ P) (show m ≤ 1 by omega)
    rw [Nat.pow_succ]; omega
  have hdiv : (q + 32 * g + 2 ^ P * m) / 2 ^ P = m := by
    rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos P), Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hmod : (q + 32 * g + 2 ^ P * m) % 2 ^ P = q + 32 * g := by
    rw [Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [layerMasks_fromCommitted hP hsize hc fresh (by omega) hz hj, hdiv, hmod,
    show 12 * m + (11 - step) + 1 = 12 * (m + 1) - step by omega,
    show 16 * (q + 32 * g) / 512 = g by omega, show 16 * (q + 32 * g) % 512 / 64 = q / 4 by omega,
    show 16 * (q + 32 * g) % 64 / 16 = q % 4 by omega]

/-! ## The padding block -/

/-- **A word of the padding block**: every instance of a block past the inputs is the all-zero
input, so each of its words is all zeros or all ones, by the bit of the zero input's state. -/
theorem fromCommitted_padWord {P : Nat} (hP : 5 ≤ P) {inputs : Array KeccakState} {c : Buf} (hc : ColOf P inputs c) (fresh : Buf)
    {r g j w : Nat} (hr : r ≤ 24) (hwg : (inputs.size + 511) / 512 ≤ g)
    (hg : g < 2 ^ (P + 4) / 512) (hj : j < 1600) (hw : w < 8) :
    ((fromCommitted ⟨P + 4, 12⟩ inputs.size c fresh).layer r g (8 * j + w)).toBitVec =
      if bitOf (imageState zeroState r) j then BitVec.allOnes 64 else 0 := by
  have hv : (Shape.mk (P + 4) 12).Valid :=
    ⟨by show 9 ≤ P + 4; omega, by show 0 < 12; decide, by show 12 ∣ 24; decide⟩
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [fromCommitted_layer hv (inputs := inputs) (instances := inputs.size) (committed := c) fresh
      (fun l hl x hx ↦ by
        have := hc l (by omega) x (by
          have h512 : (inputs.size + 511) / 512 * 512 ≤ 2 ^ (P + 4) := by
            have : 512 ∣ 2 ^ (P + 4) := (Nat.pow_dvd_pow 2 (by omega : 9 ≤ P + 4) : 2 ^ 9 ∣ _)
            obtain ⟨t, ht⟩ := this
            rw [ht]; omega
          omega)
        rw [Nat.div_eq_of_lt hl, Nat.mul_zero, Nat.mod_eq_of_lt hl] at this
        exact this)
      (fun x hx ↦ inputOf_ge (by omega)) hr (by show g < 2 ^ (P + 4) / 512; exact hg) hj hw hb,
    inputOf_ge (by omega)]
  by_cases h : bitOf (imageState zeroState r) j = true
  · rw [ite_eq_left h, BitVec.getLsbD_allOnes, h]
    simp [hb]
  · simp [h]

end

end ProverAsm.Model.KeccakGkr.Witness
