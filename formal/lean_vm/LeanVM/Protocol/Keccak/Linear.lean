/-
  LeanVM.Protocol.Keccak.Linear

  The verifier's transpose of the round's linear map: bits as `0/1` field elements, and
  `⟨w, λ(a)⟩ = ⟨keccakLinearTranspose w, a⟩` for EthLib's `lambda`.
-/

module

public import Statement.Verifier.Keccak
import LeanVM.Facts.Verifier
public import EthLib.Cryptography.Proofs.Hash.Keccak.Linear
import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import LeanVM.Parameters.Field
public import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
import LeanVM.ToMathlib.Finset

open EthLib.Cryptography.Hash.Keccak (State lambda theta RHO piTarget piSource bitIndex laneIndex
  laneIndex_val get_lambda_piTarget get_theta getLsbD_rotl RHO_lt RHO_le)

/-!
# The verifier's transpose of the linear map

A layer of the reduction (`verify_layer`, `crates/verifier/src/keccak.rs`) moves a claim's
position weights across the round's linear map `λ = π ∘ ρ ∘ θ` (EthLib's `lambda`) with
`linear_transpose` (`keccakLinearTranspose`), whose defining property is
`⟨w, λ(a)⟩ = ⟨λᵀ(w), a⟩` (`doc/leanvm`, §`keccak:layer`, step 6). This module proves it:

* `bitE`: a bit as `0` or `1` of `E`; in characteristic two XOR is `+`, AND is `·` and NOT is
  `1 + ·` (`bitE_xor`, `bitE_and`, `bitE_not`);
* `keccakAlong`: the verifier's position `k` columns along, at the bit index of EthLib
  (`keccakAlong_bitIndex`);
* `keccakLinearTranspose_getD`: the verifier's array program in closed form, `thetaT` of the
  weights read at `rhoPiDst`;
* `transpose_bits`: `Σ_j w_j λ(a)_j = Σ_j (λᵀ w)_j a_j` over the `1600` bits of a state.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset

@[expose] public section

/-! ## Bits in `E` -/

/-- A bit as a field element. -/
def bitE (b : Bool) : E := if b then 1 else 0

@[simp] theorem bitE_true : bitE true = 1 := rfl
@[simp] theorem bitE_false : bitE false = 0 := rfl

theorem bitE_xor (a b : Bool) : bitE (a ^^ b) = bitE a + bitE b := by
  cases a <;> cases b <;> simp [bitE, CharTwo.add_self_eq_zero]

theorem bitE_and (a b : Bool) : bitE (a && b) = bitE a * bitE b := by
  cases a <;> cases b <;> simp [bitE]

theorem bitE_not (a : Bool) : bitE (!a) = 1 + bitE a := by
  cases a <;> simp [bitE, CharTwo.add_self_eq_zero]

/-! ## `keccakAlong` -/

theorem keccakAlong_def (j k : ℕ) :
    keccakAlong j k = 64 * ((j / 64 % 5 + k) % 5 + 5 * (j / 64 / 5)) + j % 64 := rfl

theorem keccakAlong_lt {j : ℕ} (k : ℕ) (hj : j < 1600) : keccakAlong j k < 1600 := by
  rw [keccakAlong_def]; omega

theorem keccakAlong_zero {j : ℕ} (hj : j < 1600) : keccakAlong j 0 = j := by
  rw [keccakAlong_def]; omega

/-- Going `k` columns along, then `5 - k`, comes back. -/
theorem keccakAlong_along {j k k' : ℕ} (hk : k + k' = 5) :
    keccakAlong (keccakAlong j k) k' = j := by
  rw [keccakAlong_def, keccakAlong_def]; omega

/-- The position `k` columns along from bit `(x, y, z)` is bit `(x + k, y, z)`. -/
theorem keccakAlong_bitIndex (x y : Fin 5) (z : Fin 64) (k : ℕ) :
    keccakAlong (bitIndex x y z).val k = (bitIndex (x + Fin.ofNat 5 k) y z).val := by
  simp only [keccakAlong_def, bitIndex, laneIndex_val, Fin.val_add, Fin.val_ofNat]
  omega

/-! ## The weights of θ's output -/

/-- A θ column sum: `Σ_y v(x + 5y, z)`. -/
def colL (v : ℕ → E) (x z : ℕ) : E := ∑ y ∈ range 5, v (64 * (x + 5 * y) + z)

/-- The transpose of θ: `g` plus the columns `x + 1` at `z` and `x - 1` at `z + 1`. -/
def thetaT (g : ℕ → E) (p : ℕ) : E :=
  g p + colL g ((p / 64 % 5 + 1) % 5) (p % 64) + colL g ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64)

/-- Where the verifier reads the weight of position `p` of θ's output: π moves its lane to
`piTarget`, ρ rotates it by `RHO`. -/
def rhoPiDst (p : ℕ) : ℕ :=
  64 * (piTarget (Fin.ofNat 25 (p / 64))).val + (p % 64 + (RHO[Fin.ofNat 25 (p / 64)]).toNat) % 64

theorem rhoPiDst_lt (p : ℕ) : rhoPiDst p < 1600 := by
  have := (piTarget (Fin.ofNat 25 (p / 64))).isLt
  unfold rhoPiDst
  omega

/-! ## Reindexing sums -/

/-- The positions by column, slice and row. -/
theorem sum_regroup (F : ℕ → E) :
    ∑ p ∈ range 1600, F p = ∑ x ∈ range 5, ∑ z ∈ range 64, ∑ y ∈ range 5, F (64 * (x + 5 * y) + z) := by
  rw [show 1600 = 25 * 64 from rfl, Finset.sum_range_mul, show 25 = 5 * 5 from rfl, Finset.sum_range_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  ring

/-- A sum weighted by a function of the column and the slice collects the columns. -/
theorem sum_col (g : ℕ → E) (H : ℕ → ℕ → E) :
    ∑ p ∈ range 1600, g p * H (p / 64 % 5) (p % 64) =
      ∑ x ∈ range 5, ∑ z ∈ range 64, H x z * colL g x z := by
  rw [sum_regroup]
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  rw [colL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  simp only [Finset.mem_range] at hx hz hy
  have h1 : (64 * (x + 5 * y) + z) / 64 % 5 = x := by omega
  have h2 : (64 * (x + 5 * y) + z) % 64 = z := by omega
  rw [h1, h2, mul_comm]

/-- A permutation of `range n` does not change a sum over it. -/
theorem sum_perm (n : ℕ) (σ τ : ℕ → ℕ) (hσ : ∀ x < n, σ x < n) (hτ : ∀ x < n, τ x < n)
    (hστ : ∀ x < n, σ (τ x) = x) (hτσ : ∀ x < n, τ (σ x) = x) (F : ℕ → E) :
    ∑ x ∈ range n, F (σ x) = ∑ x ∈ range n, F x :=
  Finset.sum_nbij' σ τ (fun x hx ↦ by simpa using hσ x (by simpa using hx))
    (fun x hx ↦ by simpa using hτ x (by simpa using hx))
    (fun x hx ↦ hτσ x (by simpa using hx)) (fun x hx ↦ hστ x (by simpa using hx))
    fun _ _ ↦ rfl

/-! ## The transpose of θ -/

/-- **θ's transpose on vectors**: θ adds to each position the columns `x - 1` at `z` and
`x + 1` at `z - 1`; `thetaT` adds the columns `x + 1` at `z` and `x - 1` at `z + 1`. -/
theorem theta_transpose (g v : ℕ → E) :
    ∑ p ∈ range 1600, g p * (v p + colL v ((p / 64 % 5 + 4) % 5) (p % 64) +
      colL v ((p / 64 % 5 + 1) % 5) ((p % 64 + 63) % 64)) =
      ∑ p ∈ range 1600, thetaT g p * v p := by
  simp only [thetaT, mul_add, add_mul, Finset.sum_add_distrib]
  have t1 : ∑ p ∈ range 1600, g p * v p = ∑ p ∈ range 1600, v p * g p :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have t2 : ∑ p ∈ range 1600, g p * colL v ((p / 64 % 5 + 4) % 5) (p % 64) =
      ∑ p ∈ range 1600, colL g ((p / 64 % 5 + 1) % 5) (p % 64) * v p := by
    rw [sum_col g (fun x z ↦ colL v ((x + 4) % 5) z)]
    rw [show (∑ p ∈ range 1600, colL g ((p / 64 % 5 + 1) % 5) (p % 64) * v p) =
      ∑ p ∈ range 1600, v p * colL g ((p / 64 % 5 + 1) % 5) (p % 64) from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    rw [sum_col v (fun x z ↦ colL g ((x + 1) % 5) z)]
    rw [← sum_perm 5 (fun x ↦ (x + 1) % 5) (fun x ↦ (x + 4) % 5) (by omega) (by omega)
      (by omega) (by omega)]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Finset.mem_range] at hx
    have : ((x + 1) % 5 + 4) % 5 = x := by omega
    rw [this, mul_comm]
  have t3 : ∑ p ∈ range 1600, g p * colL v ((p / 64 % 5 + 1) % 5) ((p % 64 + 63) % 64) =
      ∑ p ∈ range 1600, colL g ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64) * v p := by
    rw [sum_col g (fun x z ↦ colL v ((x + 1) % 5) ((z + 63) % 64))]
    rw [show (∑ p ∈ range 1600, colL g ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64) * v p) =
      ∑ p ∈ range 1600, v p * colL g ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64) from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    rw [sum_col v (fun x z ↦ colL g ((x + 4) % 5) ((z + 1) % 64))]
    rw [← sum_perm 5 (fun x ↦ (x + 4) % 5) (fun x ↦ (x + 1) % 5) (by omega) (by omega)
      (by omega) (by omega)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← sum_perm 64 (fun z ↦ (z + 1) % 64) (fun z ↦ (z + 63) % 64) (by omega) (by omega)
      (by omega) (by omega)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Finset.mem_range] at hx hz
    have e1 : ((x + 4) % 5 + 1) % 5 = x := by omega
    have e2 : ((z + 1) % 64 + 63) % 64 = z := by omega
    rw [e1, e2, mul_comm]
  rw [t2, t3]

/-! ## The verifier's transpose in closed form -/

theorem sumE_eq_sum (l : List E) : sumE l = l.sum := by
  unfold sumE
  suffices h : ∀ a : E, l.foldl (· + ·) a = a + l.sum by simpa using h 0
  induction l with
  | nil => simp
  | cons x l ih => intro a; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

theorem array_getD_toArray (l : List E) (i : ℕ) : l.toArray.getD i 0 = l.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem setIfInBounds_getD (a : Array E) (i p : ℕ) (x : E) :
    (a.setIfInBounds i x).getD p 0 = if i = p ∧ i < a.size then x else a.getD p 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split_ifs <;> simp_all
  omega

/-- A row of a grid flattened by rows. -/
theorem flatMap_getD (F : ℕ → ℕ → E) (m : ℕ) :
    ∀ (n x z : ℕ), x < n → z < m →
      ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).getD (m * x + z) 0 = F x z
  | 0, _, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | n + 1, x, z, hx, hz => by
    have hlen : ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).length = n * m := by
      simp [List.length_flatMap, List.sum_replicate]
    rw [List.range_succ, List.flatMap_append]
    by_cases hxn : x < n
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith)]
      exact flatMap_getD F m n x z hxn hz
    · have : x = n := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; nlinarith), hlen]
      simp [Nat.mul_comm, hz, List.getD_eq_getElem?_getD]

theorem flatMap_length (F : ℕ → ℕ → E) (m n : ℕ) :
    ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).length = n * m := by
  simp [List.length_flatMap, List.sum_replicate]

/-- θ's output weights: position `p` of θ's output carries `w` at `rhoPiDst p`. -/
def gOf (w : List E) (p : ℕ) : E := w.getD (rhoPiDst p) 0

/-- The inner loop of `keccakLinearTranspose`'s first array, writing one lane. -/
theorem inner_loop (W : ℕ → E) (lane : ℕ) (g : Array E) :
    ∀ Z, ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).size =
        g.size ∧
      ∀ p, ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).getD p 0 =
        if 64 * lane ≤ p ∧ p < 64 * lane + Z ∧ p < g.size then W (p - 64 * lane)
        else g.getD p 0
  | 0 => ⟨rfl, fun p ↦ by simp; omega⟩
  | Z + 1 => by
    obtain ⟨hs, hg⟩ := inner_loop W lane g Z
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [hs], fun p ↦ ?_⟩
    rw [setIfInBounds_getD, hg p, hs]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- `keccakLinearTranspose`'s first array, lane by lane. -/
theorem outer_loop (w : List E) :
    ∀ L, L ≤ 25 →
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * (Fin.ofNat 25 lane).val + z)
          (w.toArray.getD (64 * (piTarget (Fin.ofNat 25 lane)).val +
            (z + (RHO[Fin.ofNat 25 lane]).toNat) % 64) 0)) g)
        (Array.replicate keccakBits 0)).size = 1600 ∧
      ∀ p, ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * (Fin.ofNat 25 lane).val + z)
          (w.toArray.getD (64 * (piTarget (Fin.ofNat 25 lane)).val +
            (z + (RHO[Fin.ofNat 25 lane]).toNat) % 64) 0)) g)
        (Array.replicate keccakBits 0)).getD p 0 = if p < 64 * L then gOf w p else 0
  | 0, _ => ⟨by simp [keccakBits], fun p ↦ by
      simp [Array.getD_eq_getD_getElem?, keccakBits, Array.getElem?_replicate]
      split_ifs <;> rfl⟩
  | L + 1, hL => by
    obtain ⟨hs, hg⟩ := outer_loop w L (by omega)
    rw [List.range_succ (n := L), List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hs', hg'⟩ := inner_loop
      (fun z ↦ w.toArray.getD (64 * (piTarget (Fin.ofNat 25 L)).val +
        (z + (RHO[Fin.ofNat 25 L]).toNat) % 64) 0) (Fin.ofNat 25 L).val
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * (Fin.ofNat 25 lane).val + z)
          (w.toArray.getD (64 * (piTarget (Fin.ofNat 25 lane)).val +
            (z + (RHO[Fin.ofNat 25 lane]).toNat) % 64) 0)) g)
        (Array.replicate keccakBits 0)) 64
    have hL' : (Fin.ofNat 25 L).val = L := by simp only [Fin.val_ofNat]; omega
    simp only [hL'] at hs' hg' ⊢
    refine ⟨hs'.trans hs, fun p ↦ ?_⟩
    rw [hg' p, hg p, hs]
    by_cases h1 : 64 * L ≤ p ∧ p < 64 * L + 64 ∧ p < 1600
    · rw [ite_eq_left h1, ite_eq_left (by omega), array_getD_toArray, gOf, rhoPiDst]
      have e1 : p / 64 = L := by omega
      have e2 : p % 64 = p - 64 * L := by omega
      simp only [e1, e2]
    · rw [ite_eq_right h1]
      by_cases h2 : p < 64 * L
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- `keccakLinearTranspose`'s column sums. -/
theorem columns_getD (A : Array E) {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
        sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
      (64 * x + z) 0 = colL (fun p ↦ A.getD p 0) x z := by
  rw [array_getD_toArray, flatMap_getD (fun x z ↦
    sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)) 64 5 x z hx hz]
  rw [sumE_eq_sum, ← Finset.sum_range_eq_sum_map_range]
  rfl

/-- The list `keccakLinearTranspose` returns, from its first array `A`, in closed form. -/
theorem transposeList_getD (A : Array E) (g : ℕ → E) (hA : ∀ p < 1600, A.getD p 0 = g p)
    {p : ℕ} (hp : p < 1600) :
    ((List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
      A.getD (64 * lane + z) 0 +
        ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
          sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
          (64 * ((lane % 5 + 1) % 5) + z) 0 +
        ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
          sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
          (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0).getD p 0 = thetaT g p := by
  have hp' : p = 64 * (p / 64) + p % 64 := by omega
  conv_lhs => rw [hp']
  rw [flatMap_getD _ 64 25 (p / 64) (p % 64) (by omega) (Nat.mod_lt _ (by omega))]
  rw [columns_getD _ (by omega) (Nat.mod_lt _ (by omega)),
    columns_getD _ (by omega) (Nat.mod_lt _ (by omega)), ← hp', hA p hp]
  have hcol : ∀ x z, x < 5 → z < 64 → colL (fun p ↦ A.getD p 0) x z = colL g x z := by
    intro x z hx hz
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [Finset.mem_range] at hy
    exact hA _ (by omega)
  rw [hcol _ _ (by omega) (Nat.mod_lt _ (by omega)), hcol _ _ (by omega) (Nat.mod_lt _ (by omega))]
  rfl

/-- **`keccakLinearTranspose` in closed form**: θ's transpose of the weights moved back
through ρπ. -/
theorem keccakLinearTranspose_getD (w : List E) {p : ℕ} (hp : p < 1600) :
    (keccakLinearTranspose w).getD p 0 = thetaT (gOf w) p := by
  obtain ⟨-, hg⟩ := outer_loop w 25 le_rfl
  -- The program's lanes are `List.finRange 25`, the numbers below `25`.
  have hfin : ∀ (β : Type) (F : β → Fin 25 → β) (b : β),
      (List.finRange 25).foldl F b = (List.range 25).foldl (fun b l ↦ F b (Fin.ofNat 25 l)) b := by
    intro β F b
    rw [← List.map_coe_finRange_eq_range, List.foldl_map]
    simp only [Fin.ofNat_val_eq_self]
  unfold keccakLinearTranspose
  simp only [hfin]
  exact transposeList_getD _ (gOf w) (fun q hq ↦ by rw [hg, ite_eq_left (by omega)]) hp

theorem keccakLinearTranspose_length (w : List E) : (keccakLinearTranspose w).length = 1600 := by
  unfold keccakLinearTranspose
  simp only []
  rw [flatMap_length]

/-- **The transpose on bits.** For a state `A`,
`Σ_j w_j λ(A)_j = Σ_j (keccakLinearTranspose w)_j A_j`, bits as `0/1` of `E` (`keccak.rs`). -/
theorem transpose_bits (w : List E) (A : State) :
    ∑ j ∈ range 1600, w.getD j 0 * bitE ((lambda A).bit (Fin.ofNat 1600 j)) =
      ∑ j ∈ range 1600, (keccakLinearTranspose w).getD j 0 * bitE (A.bit (Fin.ofNat 1600 j)) := by
  -- The offset of each lane is below `64`.
  have hR : ∀ l : Fin 25, (RHO[l]).toNat < 64 := fun l ↦ RHO_lt l.val l.isLt
  -- Position `q` of θ's output is position `rhoPiDst q` of λ's: lane `piTarget l`, rotated.
  have hdst : ∀ q < 1600, rhoPiDst q / 64 = (piTarget (Fin.ofNat 25 (q / 64))).val ∧
      rhoPiDst q % 64 = (q % 64 + (RHO[Fin.ofNat 25 (q / 64)]).toNat) % 64 := by
    intro q hq
    have := (piTarget (Fin.ofNat 25 (q / 64))).isLt
    unfold rhoPiDst
    constructor <;> omega
  -- The inverse: position `j` of λ's output reads lane `piSource` of θ's, rotated back.
  let src : ℕ → ℕ := fun j ↦ 64 * (piSource (Fin.ofNat 25 (j / 64))).val +
    (j % 64 + 64 - (RHO[piSource (Fin.ofNat 25 (j / 64))]).toNat) % 64
  have hsrc_lt : ∀ j, src j < 1600 := fun j ↦ by
    have := (piSource (Fin.ofNat 25 (j / 64))).isLt
    simp only [src]
    omega
  have hsd : ∀ q < 1600, src (rhoPiDst q) = q := by
    intro q hq
    obtain ⟨h1, h2⟩ := hdst q hq
    have hl : Fin.ofNat 25 (rhoPiDst q / 64) = piTarget (Fin.ofNat 25 (q / 64)) :=
      Fin.ext (by rw [Fin.val_ofNat, h1, Nat.mod_eq_of_lt (piTarget _).isLt])
    have hlv : (Fin.ofNat 25 (q / 64)).val = q / 64 := by simp only [Fin.val_ofNat]; omega
    have := hR (Fin.ofNat 25 (q / 64))
    simp only [src, hl, EthLib.Cryptography.Hash.Keccak.piSource_piTarget, h2, hlv]
    omega
  have hds : ∀ j < 1600, rhoPiDst (src j) = j := by
    intro j hj
    have hm := (piSource (Fin.ofNat 25 (j / 64))).isLt
    have hr := hR (piSource (Fin.ofNat 25 (j / 64)))
    have hs1 : src j / 64 = (piSource (Fin.ofNat 25 (j / 64))).val := by simp only [src]; omega
    have hs2 : src j % 64 =
        (j % 64 + 64 - (RHO[piSource (Fin.ofNat 25 (j / 64))]).toNat) % 64 := by
      simp only [src]; omega
    have hl : Fin.ofNat 25 (src j / 64) = piSource (Fin.ofNat 25 (j / 64)) :=
      Fin.ext (by rw [Fin.val_ofNat, hs1, Nat.mod_eq_of_lt hm])
    have hlv : (Fin.ofNat 25 (j / 64)).val = j / 64 := by simp only [Fin.val_ofNat]; omega
    unfold rhoPiDst
    simp only [hl, EthLib.Cryptography.Hash.Keccak.piTarget_piSource, hs2, hlv]
    omega
  -- Bit `64 l + z` of a state is bit `z` of lane `l`.
  have hbit : ∀ (B : State) (l : Fin 25) (z : ℕ) (hz : z < 64),
      B.bit (Fin.ofNat 1600 (64 * l.val + z)) = (B.get l).toBitVec.getLsbD z := by
    intro B l z hz
    have e : Fin.ofNat 1600 (64 * l.val + z) = ⟨64 * l.val + (⟨z, hz⟩ : Fin 64).val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_ofNat]; omega)
    rw [e, State.bit_get]
  -- Bit `rhoPiDst q` of λ(A) is bit `q` of θ(A).
  have hlam : ∀ q < 1600, (lambda A).bit (Fin.ofNat 1600 (rhoPiDst q)) =
      (theta A).bit (Fin.ofNat 1600 q) := by
    intro q hq
    obtain ⟨h1, h2⟩ := hdst q hq
    have hlv : (Fin.ofNat 25 (q / 64)).val = q / 64 := by simp only [Fin.val_ofNat]; omega
    have hr := hR (Fin.ofNat 25 (q / 64))
    have eq1 : rhoPiDst q = 64 * (piTarget (Fin.ofNat 25 (q / 64))).val +
        (q % 64 + (RHO[Fin.ofNat 25 (q / 64)]).toNat) % 64 := by omega
    have eq2 : q = 64 * (Fin.ofNat 25 (q / 64)).val + q % 64 := by omega
    rw [eq1, hbit _ _ _ (Nat.mod_lt _ (by norm_num)), get_lambda_piTarget,
      getLsbD_rotl _ _ (RHO_le _ _) _ (Nat.mod_lt _ (by norm_num))]
    conv_rhs => rw [eq2]
    rw [hbit _ _ _ (Nat.mod_lt _ (by norm_num))]
    congr 1
    simp only [Fin.getElem_fin] at hr ⊢
    omega
  -- Bit `q` of θ(A): the bit and two column parities.
  have hth : ∀ q < 1600, bitE ((theta A).bit (Fin.ofNat 1600 q)) =
      bitE (A.bit (Fin.ofNat 1600 q)) +
        colL (fun p ↦ bitE (A.bit (Fin.ofNat 1600 p))) ((q / 64 % 5 + 4) % 5) (q % 64) +
        colL (fun p ↦ bitE (A.bit (Fin.ofNat 1600 p))) ((q / 64 % 5 + 1) % 5)
          ((q % 64 + 63) % 64) := by
    intro q hq
    -- Every bit as bit `p % 64` of lane `p / 64`.
    have hb : ∀ p < 1600,
        A.bit (Fin.ofNat 1600 p) = (A.getD (p / 64)).toBitVec.getLsbD (p % 64) := by
      intro p hp
      have e : p = 64 * (Fin.ofNat 25 (p / 64)).val + p % 64 := by
        simp only [Fin.val_ofNat]; omega
      conv_lhs => rw [e]
      rw [hbit _ _ _ (Nat.mod_lt _ (by norm_num)), ← State.getD_val]
      simp only [Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : p / 64 < 25)]
    have hlane : ∀ (x y : Fin 5), A.lane x y = A.getD (x.val + 5 * y.val) := fun x y ↦ by
      rw [State.lane_eq_get, ← State.getD_val, laneIndex_val]
    have hx1 : (⟨(q / 64) % 25 % 5, by omega⟩ - 1 : Fin 5) = ⟨(q / 64 % 5 + 4) % 5, by omega⟩ :=
      Fin.ext (by simp [Fin.sub_def]; omega)
    have hx2 : (⟨(q / 64) % 25 % 5, by omega⟩ + 1 : Fin 5) = ⟨(q / 64 % 5 + 1) % 5, by omega⟩ :=
      Fin.ext (by simp [Fin.add_def])
    have e : q = 64 * (Fin.ofNat 25 (q / 64)).val + q % 64 := by simp only [Fin.val_ofNat]; omega
    conv_lhs => rw [e]
    rw [hbit _ _ _ (Nat.mod_lt _ (by norm_num)), get_theta]
    simp only [Fin.val_ofNat, hx1, hx2, State.column, hlane, UInt64.toBitVec_xor,
      BitVec.getLsbD_xor, getLsbD_rotl _ 1 (by decide) _ (Nat.mod_lt _ (by norm_num)), bitE_xor,
      colL, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb _ hq]
    have h1 : (q % 64 + 64 - UInt64.toNat 1 % 64) % 64 = (q % 64 + 63) % 64 := by
      simp only [UInt64.toNat_one]; omega
    have hq25 : q / 64 % 25 = q / 64 := by omega
    have hd : ∀ a b, b < 64 → (64 * a + b) / 64 = a := by intro a b h; omega
    have hm : ∀ a b, b < 64 → (64 * a + b) % 64 = b := by intro a b h; omega
    rw [h1, ← State.getD_val]
    simp (disch := omega) only [hb, hd, hm, Fin.val_ofNat, hq25]
    have h0 : ((0 : Fin 5) : ℕ) = 0 := rfl
    have h1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have h2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    simp only [h0, h1, h2, h3, h4]
    ring
  have hre : ∑ j ∈ range 1600, w.getD j 0 * bitE ((lambda A).bit (Fin.ofNat 1600 j)) =
      ∑ q ∈ range 1600, gOf w q * bitE ((lambda A).bit (Fin.ofNat 1600 (rhoPiDst q))) :=
    (Finset.sum_nbij' rhoPiDst src (fun q _ ↦ Finset.mem_range.2 (rhoPiDst_lt q))
      (fun j _ ↦ Finset.mem_range.2 (hsrc_lt j))
      (fun q hq ↦ hsd q (Finset.mem_range.1 hq)) (fun j hj ↦ hds j (Finset.mem_range.1 hj))
      fun _ _ ↦ rfl).symm
  rw [hre, Finset.sum_congr rfl fun q hq ↦ by
    rw [hlam q (Finset.mem_range.1 hq), hth q (Finset.mem_range.1 hq)], theta_transpose]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [keccakLinearTranspose_getD w (Finset.mem_range.1 hp)]

end
end LeanVM.Protocol.KeccakGkr
