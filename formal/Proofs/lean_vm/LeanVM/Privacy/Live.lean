module

public import LeanVM.Privacy.LayerTrace
import LeanVM.Prover.Mle
import Mathlib.Tactic.Ring

/-!
# The two other tables at the position cut

The position sumcheck starts with 25 lanes and seven lanes of zeros. One table
is read in three orders. Folding a low bit keeps the lane order and the padding.
After three folds the 200 live entries of the first table therefore determine
all three arrays of 256 entries. The weight array is public.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

noncomputable section

/-- The lane read by position table `k` in lane `i`. -/
def along (i k : ℕ) : ℕ := (i % 5 + k) % 5 + 5 * (i / 5)

/-- The three positions read lanes in the same group of five. -/
theorem along_lt {i : ℕ} (hi : i < 25) (k : ℕ) : along i k < 25 := by
  unfold along
  omega

/-- Table `b` reads the entries of `a` in lane order `k` with zero padding. -/
def Tracks (n k : ℕ) (a b : Array E) : Prop :=
  a.size = 32 * n ∧ b.size = 32 * n ∧
    ∀ i < 32, ∀ j < n, b.getD (i * n + j) 0 =
      if i < 25 then a.getD (along i k * n + j) 0 else 0

/-- The two children of a folded position within its lane. -/
private theorem index_lt {i j n : ℕ} (hi : i < 32) (hj : j < n) :
    i * n + j < 32 * n := by
  have hl := Nat.mul_le_mul_right n (show i + 1 ≤ 32 from hi)
  rw [Nat.add_mul, one_mul] at hl
  omega

/-- Reading a low bit commutes with reordering complete lanes. -/
theorem Tracks.fold {n k : ℕ} {a b : Array E} (h : Tracks (2 * n) k a b) (x : E) :
    Tracks n k (foldPairsA x a) (foldPairsA x b) := by
  obtain ⟨ha, hb, he⟩ := h
  have sa : a.size / 2 = 32 * n := by omega
  have sb : b.size / 2 = 32 * n := by omega
  refine ⟨by rw [foldPairsA, Array.size_ofFn, sa], by rw [foldPairsA, Array.size_ofFn, sb], ?_⟩
  intro i hi j hj
  have lo (u : ℕ) : 2 * (u * n + j) = u * (2 * n) + 2 * j := by ring
  have up (u : ℕ) : 2 * (u * n + j) + 1 = u * (2 * n) + (2 * j + 1) := by ring
  rw [getD_foldPairsA _ b (by rw [sb]; exact index_lt hi hj), up i, lo i,
    he i hi _ (by omega), he i hi _ (by omega)]
  by_cases h25 : i < 25
  · have hk := along_lt h25 k
    rw [ite_eq_left h25, ite_eq_left h25, ite_eq_left h25,
      getD_foldPairsA _ a (by rw [sa]; exact index_lt (by omega) hj), up, lo]
  simp [h25]

/-- A padded array before any position fold. -/
def padded (row : ℕ → E) : Array E :=
  Array.ofFn (n := 2048) fun i ↦ if i.val < 1600 then row i.val else 0

/-- The specification's `keccakAlong` preserves the six low bits exactly. -/
theorem tracks_start (row : ℕ → E) (k : ℕ) :
    Tracks 64 k (padded row) (padded fun j ↦ row (keccakAlong j k)) := by
  refine ⟨by rw [padded, Array.size_ofFn], by rw [padded, Array.size_ofFn], ?_⟩
  intro i hi j hj
  rw [padded, padded, array_getD_ofFn_lt _ (by omega)]
  by_cases h25 : i < 25
  · have hk := along_lt h25 k
    have h1 : (i * 64 + j) / 64 = i := by omega
    have h2 : (i * 64 + j) % 64 = j := by omega
    have h3 : keccakAlong (i * 64 + j) k = along i k * 64 + j := by
      rw [keccakAlong, h1, h2, along, Nat.mul_comm 64]
    simp only [ite_eq_left h25, array_getD_ofFn_lt _ (show along i k * 64 + j < 2048 by omega),
      ite_eq_left (show i * 64 + j < 1600 by omega), h3,
      ite_eq_left (show along i k * 64 + j < 1600 by omega)]
  simp [h25, show ¬i * 64 + j < 1600 by omega]

/-- The first table also satisfies the same padding rule. -/
theorem tracks_self (row : ℕ → E) : Tracks 64 0 (padded row) (padded row) := by
  have h : (padded fun j ↦ row (keccakAlong j 0)) = padded row := by
    unfold padded
    congr 1
    funext i
    split
    · rename_i hi
      exact congrArg row (keccakAlong_zero hi)
    rfl
  have he := tracks_start row 0
  rwa [h] at he

/-- The 200 field entries retained after the three low position folds. -/
abbrev Live := Fin 200 → E

/-- Keep the live part in natural order. -/
def live (a : Array E) : Live := fun i ↦ a.getD i 0

/-- Recreate a full array from the retained entries and a public shift. -/
def expand (y : Live) (k : ℕ) : Array E :=
  Array.ofFn (n := 256) fun i ↦
    if h : i.val / 8 < 25 then
      y ⟨along (i.val / 8) k * 8 + i.val % 8, by have := along_lt h k; omega⟩
    else 0

/-- Test equality without reducing either array definition. -/
private theorem array_eq {a b : Array E} (hs : a.size = b.size)
    (h : ∀ i < b.size, a.getD i 0 = b.getD i 0) : a = b := by
  apply Array.ext hs
  intro i ha hb
  simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha,
    Array.getElem?_eq_getElem hb, Option.getD_some] using h i hb

/-- Reading live entries determines every value, including the seven padded lanes. -/
theorem Tracks.expand_live {k : ℕ} {a b : Array E} (h : Tracks 8 k a b) :
    expand (live a) k = b := by
  have hb : b.size = 256 := h.2.1
  apply array_eq (by rw [expand, Array.size_ofFn, hb])
  intro i hi
  have e := h.2.2 (i / 8) (by omega) (i % 8) (by omega)
  rw [show i / 8 * 8 + i % 8 = i by omega] at e
  rw [e, expand, array_getD_ofFn_lt _ (show i < 256 by omega)]
  by_cases hl : i / 8 < 25 <;> simp [hl, live]

end

end LeanVM.Privacy.Coordinates
