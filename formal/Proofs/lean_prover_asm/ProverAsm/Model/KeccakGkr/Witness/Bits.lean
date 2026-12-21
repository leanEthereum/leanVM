module

public import ProverAsm.Model.KeccakGkr.Witness.Basic

/-!
# Keccak-f on bits

The witness holds a state sliced by bit position: position `j = z + 64ℓ` is bit `z` of lane `ℓ`,
the statement's `bitOf`. This module gives the bits of the statement's `Keccak.linear` and
`Keccak.round` in terms of the bits of their input, as `keccak256::positions` computes them:

* `bitOf_linear`: position `j` of `L(a) = π(ρ(θ(a)))` is position `rhoPiSrc j` of `θ(a)`, and θ
  adds two column parities (`thetaB`, `colB`);
* `bitOf_round`: a round is χ along the row (`keccakAlong`) on `L(a)`, then ι on lane `0`;
* `roundsOf_succ`: one more round.

The proofs follow `formal/Proofs/lean_vm/LeanVM/Protocol/Keccak/Bits.lean`, which this package
does not import (its package needs the guest's dependencies).
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Lanes and bits -/

theorem lane_eq (v : KeccakState) {i : Nat} (hi : i < 25) : Keccak.lane v i = v[i] := by
  simp [Keccak.lane, Array.getD, hi]

theorem bitOf_lane (a : KeccakState) (l : Nat) {z : Nat} (hz : z < 64) :
    bitOf a (64 * l + z) = (Keccak.lane a l).toBitVec.getLsbD z := by
  unfold bitOf
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

/-- `rot x n` holds at `z` the bit `z - n` of `x`, cyclically. -/
theorem rot_bit (x : UInt64) (n z : Nat) (hn : n < 64) (hz : z < 64) :
    (Keccak.rot x n).toBitVec.getLsbD z = x.toBitVec.getLsbD ((z + 64 - n) % 64) := by
  unfold Keccak.rot
  split
  · rename_i h0; subst h0; congr 1; omega
  · rename_i h0
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_or]
    rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
    have h1 : (n.toUInt64.toBitVec % 64).toNat = n := by
      simp [Nat.toUInt64]; omega
    have h2 : ((64 - n).toUInt64.toBitVec % 64).toNat = 64 - n := by
      simp [Nat.toUInt64]; omega
    rw [h1, h2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hzn : z < n
    · have : (z + 64 - n) % 64 = 64 - n + z := by omega
      simp [hzn, hz, this]
    · have : (z + 64 - n) % 64 = z - n := by omega
      have h3 : x.toBitVec.getLsbD (64 - n + z) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hzn, hz, this, h3]

/-! ## `keccakAlong` -/

theorem keccakAlong_def (j k : Nat) :
    keccakAlong j k = 64 * ((j / 64 % 5 + k) % 5 + 5 * (j / 64 / 5)) + j % 64 := rfl

theorem keccakAlong_lt {j : Nat} (k : Nat) (hj : j < 1600) : keccakAlong j k < 1600 := by
  rw [keccakAlong_def]; omega

/-- Going along a lane's positions: `along (64ℓ + z) k = along (64ℓ) k + z`. -/
theorem keccakAlong_add (l k : Nat) {z : Nat} (hz : z < 64) :
    keccakAlong (64 * l + z) k = keccakAlong (64 * l) k + z := by
  rw [keccakAlong_def, keccakAlong_def]; omega

/-! ## θ, ρ and π on bits -/

/-- θ's column parity on bits: column `x` at slice `z`. -/
def colB (f : Nat → Bool) (x z : Nat) : Bool :=
  f (64 * x + z) ^^ f (64 * (x + 5) + z) ^^ f (64 * (x + 10) + z) ^^ f (64 * (x + 15) + z) ^^
    f (64 * (x + 20) + z)

/-- θ on bits: position `p` (column `x = ℓ mod 5`, slice `z`) gains the columns `x - 1` at `z`
and `x + 1` at `z - 1`. -/
def thetaB (f : Nat → Bool) (p : Nat) : Bool :=
  f p ^^ colB f ((p / 64 % 5 + 4) % 5) (p % 64) ^^ colB f ((p / 64 % 5 + 1) % 5) ((p % 64 + 63) % 64)

/-- The inverse of `keccakPi` on lanes. -/
def piInv (k : Nat) : Nat := (3 * (k / 5) + k % 5) % 5 + 5 * (k % 5)

theorem piInv_lt {k : Nat} : piInv k < 25 := by unfold piInv; omega

theorem keccakPi_piInv : ∀ k < 25, keccakPi (piInv k) = k := by decide

theorem piInv_keccakPi : ∀ i < 25, piInv (keccakPi i) = i := by decide

theorem keccakPi_lt : ∀ i < 25, keccakPi i < 25 := by decide

theorem keccakRho_lt (i : Nat) : keccakRho.getD i 0 < 64 := by
  by_cases hi : i < 25
  · revert i; decide
  · have h : keccakRho.length ≤ i := by
      have : keccakRho.length = 25 := rfl
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
    decide

/-- ρ and π on positions: position `j` of `ρπ(a)` is position `rhoPiSrc j` of `a`. -/
def rhoPiSrc (j : Nat) : Nat :=
  64 * piInv (j / 64) + (j % 64 + 64 - keccakRho.getD (piInv (j / 64)) 0) % 64

theorem rhoPiSrc_lt {j : Nat} : rhoPiSrc j < 1600 := by
  have := @piInv_lt (j / 64)
  unfold rhoPiSrc; omega

/-- `rhoPiSrc` inverts the store index of `positions::linear`'s last loop. -/
theorem rhoPiSrc_dst {l z : Nat} (hl : l < 25) (hz : z < 64) :
    rhoPiSrc (64 * keccakPi l + (z + keccakRho.getD l 0) % 64) = 64 * l + z := by
  have hr := keccakRho_lt l
  have hpi := keccakPi_lt l hl
  unfold rhoPiSrc
  rw [show (64 * keccakPi l + (z + keccakRho.getD l 0) % 64) / 64 = keccakPi l by omega,
    piInv_keccakPi l hl]
  omega

/-- The position `rhoPiSrc` comes back from: `64 · keccakPi ℓ + (z + ρ_ℓ) mod 64` for the
lane `ℓ` and slice `z` of `rhoPiSrc j`. -/
theorem dst_rhoPiSrc {j : Nat} (hj : j < 1600) :
    64 * keccakPi (rhoPiSrc j / 64) + (rhoPiSrc j % 64 + keccakRho.getD (rhoPiSrc j / 64) 0) % 64
      = j := by
  have hl : j / 64 < 25 := by omega
  have hr := keccakRho_lt (piInv (j / 64))
  have h1 : rhoPiSrc j / 64 = piInv (j / 64) := by unfold rhoPiSrc; omega
  have h2 : rhoPiSrc j % 64 = (j % 64 + 64 - keccakRho.getD (piInv (j / 64)) 0) % 64 := by
    unfold rhoPiSrc; omega
  rw [h1, h2, keccakPi_piInv _ hl]
  omega

namespace Stage

/-- θ's column parities. -/
def colV (a : KeccakState) : Vector UInt64 5 := Vector.ofFn fun x ↦
  Keccak.lane a x ^^^ Keccak.lane a (x + 5) ^^^ Keccak.lane a (x + 10) ^^^
    Keccak.lane a (x + 15) ^^^ Keccak.lane a (x + 20)

/-- θ. -/
def theta (a : KeccakState) : KeccakState :=
  Vector.ofFn fun i ↦ Keccak.lane a i ^^^ (colV a).toArray.getD ((i.val + 4) % 5) 0 ^^^
    Keccak.rot ((colV a).toArray.getD ((i.val + 1) % 5) 0) 1

/-- ρ and π. -/
def rhoPi (a : KeccakState) : KeccakState :=
  (List.range 25).foldl
    (fun b i ↦ b.setIfInBounds (keccakPi i) (Keccak.rot (Keccak.lane a i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0)

/-- χ. -/
def chi (b : KeccakState) : KeccakState :=
  Vector.ofFn fun i ↦ Keccak.lane b i ^^^ (~~~ Keccak.lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
    Keccak.lane b (i.val - i.val % 5 + (i.val + 2) % 5))

/-- ι. -/
def iota (a : KeccakState) (rc : UInt64) : KeccakState := a.setIfInBounds 0 (Keccak.lane a 0 ^^^ rc)

theorem linear_eq (a : KeccakState) : Keccak.linear a = rhoPi (theta a) := rfl

theorem round_eq (a : KeccakState) (rc : UInt64) :
    Keccak.round a rc = iota (chi (Keccak.linear a)) rc := rfl

theorem colV_bit (a : KeccakState) {x z : Nat} (hx : x < 5) (hz : z < 64) :
    ((colV a).toArray.getD x 0).toBitVec.getLsbD z = colB (bitOf a) x z := by
  have h : (colV a).toArray.getD x 0 = (colV a)[x] := by simp [Array.getD, hx]
  rw [h]
  simp only [colV, Vector.getElem_ofFn, UInt64.toBitVec_xor, BitVec.getLsbD_xor, colB,
    bitOf_lane a _ hz]

theorem bitOf_theta (a : KeccakState) {p : Nat} (hp : p < 1600) :
    bitOf (theta a) p = thetaB (bitOf a) p := by
  have hl : p / 64 < 25 := by omega
  have hz : p % 64 < 64 := Nat.mod_lt _ (by omega)
  rw [bitOf, lane_eq _ hl]
  simp only [theta, Vector.getElem_ofFn, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  rw [rot_bit _ 1 _ (by omega) hz, colV_bit a (by omega) hz, colV_bit a (by omega) (by omega)]
  have e1 : (p / 64 + 4) % 5 = (p / 64 % 5 + 4) % 5 := by omega
  have e2 : (p / 64 + 1) % 5 = (p / 64 % 5 + 1) % 5 := by omega
  have e3 : (p % 64 + 64 - 1) % 64 = (p % 64 + 63) % 64 := by omega
  rw [e1, e2, e3]
  rfl

/-- A fold of writes whose targets miss `k` leaves entry `k`. -/
theorem foldl_set_miss (σ : Nat → Nat) (f : Nat → UInt64) {k : Nat} (hk : k < 25) :
    ∀ (l : List Nat) (b : KeccakState), (∀ i ∈ l, σ i ≠ k) →
      (l.foldl (fun b i ↦ b.setIfInBounds (σ i) (f i)) b)[k] = b[k]
  | [], _, _ => rfl
  | i :: l, b, h => by
    rw [List.foldl_cons, foldl_set_miss σ f hk l _ (fun i' hi' ↦ h i' (by simp [hi'])),
      Vector.getElem_setIfInBounds hk, ite_eq_right (h i (by simp))]

/-- A fold of writes hitting `k` once, at `i₀`, leaves `f i₀` there. -/
theorem foldl_set_hit (σ : Nat → Nat) (f : Nat → UInt64) {k i₀ : Nat} (hk : k < 25)
    (hσ : σ i₀ = k) :
    ∀ (l : List Nat) (b : KeccakState), i₀ ∈ l → (∀ i ∈ l, σ i = k → i = i₀) →
      (l.foldl (fun b i ↦ b.setIfInBounds (σ i) (f i)) b)[k] = f i₀
  | [], _, h, _ => by simp at h
  | i :: l, b, hmem, huniq => by
    rw [List.foldl_cons]
    by_cases hl : i₀ ∈ l
    · exact foldl_set_hit σ f hk hσ l _ hl fun i' hi' ↦ huniq i' (by simp [hi'])
    · have hi : i = i₀ := by
        rcases List.mem_cons.1 hmem with h | h
        · exact h.symm
        · exact absurd h hl
      subst hi
      rw [foldl_set_miss σ f hk l _ (fun i' hi' he ↦ hl (huniq i' (by simp [hi']) he ▸ hi')),
        Vector.getElem_setIfInBounds hk, ite_eq_left hσ]

theorem lane_rhoPi (a : KeccakState) {k : Nat} (hk : k < 25) :
    Keccak.lane (rhoPi a) k =
      Keccak.rot (Keccak.lane a (piInv k)) (keccakRho.getD (piInv k) 0) := by
  rw [lane_eq _ hk, rhoPi]
  exact foldl_set_hit keccakPi (fun i ↦ Keccak.rot (Keccak.lane a i) (keccakRho.getD i 0)) hk
    (keccakPi_piInv k hk) _ _ (List.mem_range.2 piInv_lt) fun i hi he ↦ by
      rw [← he, piInv_keccakPi i (List.mem_range.1 hi)]

theorem bitOf_rhoPi (a : KeccakState) {j : Nat} (hj : j < 1600) :
    bitOf (rhoPi a) j = bitOf a (rhoPiSrc j) := by
  have hl : j / 64 < 25 := by omega
  have hz : j % 64 < 64 := Nat.mod_lt _ (by omega)
  have hr := keccakRho_lt (piInv (j / 64))
  unfold bitOf
  rw [lane_rhoPi a hl, rot_bit _ _ _ hr hz]
  have h1 : rhoPiSrc j / 64 = piInv (j / 64) := by unfold rhoPiSrc; omega
  have h2 : rhoPiSrc j % 64 = (j % 64 + 64 - keccakRho.getD (piInv (j / 64)) 0) % 64 := by
    unfold rhoPiSrc; omega
  rw [h1, h2]

theorem bitOf_chi (b : KeccakState) {j : Nat} (hj : j < 1600) :
    bitOf (chi b) j =
      (bitOf b j ^^ (!bitOf b (keccakAlong j 1) && bitOf b (keccakAlong j 2))) := by
  have hl : j / 64 < 25 := by omega
  have hz : j % 64 < 64 := Nat.mod_lt _ (by omega)
  rw [bitOf, lane_eq _ hl]
  simp only [chi, Vector.getElem_ofFn, UInt64.toBitVec_xor, UInt64.toBitVec_and,
    UInt64.toBitVec_not, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hz,
    decide_true, Bool.true_and]
  rw [keccakAlong_def, keccakAlong_def, bitOf_lane b _ hz, bitOf_lane b _ hz]
  have e1 : j / 64 - j / 64 % 5 + (j / 64 + 1) % 5 = (j / 64 % 5 + 1) % 5 + 5 * (j / 64 / 5) := by
    omega
  have e2 : j / 64 - j / 64 % 5 + (j / 64 + 2) % 5 = (j / 64 % 5 + 2) % 5 + 5 * (j / 64 / 5) := by
    omega
  rw [e1, e2, bitOf, lane_eq _ hl]

theorem bitOf_iota (a : KeccakState) (rc : UInt64) {j : Nat} (hj : j < 1600) :
    bitOf (iota a rc) j = (bitOf a j ^^ (decide (j < 64) && rc.toBitVec.getLsbD j)) := by
  have hl : j / 64 < 25 := by omega
  unfold bitOf iota
  rw [lane_eq _ hl, Vector.getElem_setIfInBounds hl, ← lane_eq _ hl]
  by_cases h0 : j < 64
  · have hj0 : j / 64 = 0 := by omega
    have hjz : j % 64 = j := by omega
    simp only [hj0, ite_true, UInt64.toBitVec_xor, BitVec.getLsbD_xor, hjz, h0, decide_true,
      Bool.true_and]
  · have hj0 : ¬ 0 = j / 64 := by omega
    simp [hj0, h0]

end Stage

/-- **The linear map on bits**: position `j` of `L(a)` is θ's position `rhoPiSrc j`. -/
theorem bitOf_linear (a : KeccakState) {j : Nat} (hj : j < 1600) :
    bitOf (Keccak.linear a) j = thetaB (bitOf a) (rhoPiSrc j) := by
  rw [Stage.linear_eq, Stage.bitOf_rhoPi _ hj, Stage.bitOf_theta _ rhoPiSrc_lt]

/-- **A round on bits**: χ along the row on `L(a)`, then ι on lane `0`. -/
theorem bitOf_round (a : KeccakState) (rc : UInt64) {j : Nat} (hj : j < 1600) :
    bitOf (Keccak.round a rc) j =
      ((bitOf (Keccak.linear a) j ^^ (!bitOf (Keccak.linear a) (keccakAlong j 1) &&
        bitOf (Keccak.linear a) (keccakAlong j 2))) ^^
        (decide (j < 64) && rc.toBitVec.getLsbD j)) := by
  rw [Stage.round_eq, Stage.bitOf_iota _ _ hj, Stage.bitOf_chi _ hj]

/-- Two states with the same bits are equal. -/
theorem state_eq_of_bitOf {a b : KeccakState} (h : ∀ j < 1600, bitOf a j = bitOf b j) : a = b := by
  apply Vector.ext
  intro l hl
  rw [← lane_eq a hl, ← lane_eq b hl]
  apply UInt64.eq_of_bits
  intro z hz
  rw [← bitOf_lane a l hz, ← bitOf_lane b l hz]
  exact h _ (by omega)

/-! ## Rounds -/

/-- One more round. -/
theorem roundsOf_succ {start e : Nat} (h : start + e < 24) (a : KeccakState) :
    roundsOf start (e + 1) a = Keccak.round (roundsOf start e a) (keccakRC.getD (start + e) 0) := by
  have hlen : keccakRC.length = 24 := rfl
  unfold roundsOf
  rw [List.take_add_one, List.foldl_append, List.getElem?_drop,
    List.getElem?_eq_getElem (by omega)]
  simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- Rounds from `0` then from `s` are rounds from `0`. -/
theorem roundsOf_roundsOf (s e : Nat) (a : KeccakState) :
    roundsOf s e (roundsOf 0 s a) = roundsOf 0 (s + e) a := by
  unfold roundsOf
  rw [← List.foldl_append, List.drop_zero, List.take_add]

end

end ProverAsm.Model.KeccakGkr.Witness
