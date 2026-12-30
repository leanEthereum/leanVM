/-
  LeanVM.Guest.B1.Opening.QueriesRow

  The dot product with the eq table, and a deeper position's row, its lanes and its fold.
-/

module

public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.B1.Opening.FoldAlg
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD

/-!
# The dot product, and a deeper position's row and fold (`opening_query`)

* `dot_sound`: a dot product's last sum is `Σ_l e_l·v_l`, `e` the eq table's words at `eqw`.
* `oqRow s b σ` is a deeper level's row's `K` words: both limbs of each hinted cell.
* `oqSplit_sound`: pair `p`'s lanes are `E.ofLimbs` of the limbs of its three cells
  `(c₀, c₁) (c₂, c₀') (c₁', c₂')`, the middle cell split (`split_limbs`), the outer cells' top
  limbs zero (the leaf hash's `KECCAK` reads them); so they are the row's lanes `2p`, `2p + 1`
  (`extRow`, `oqLane_eq`).
* `oqFold_sound`: a deeper position's fold's value is `foldRow` of the row's lanes at the level's
  challenges, their eq table at `eqw` (`foldRow_eq_sum`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## Atoms -/

theorem oqRowT_atoms (b I : ℕ) : AllAtoms (oqRowT b I) := allAtoms_cons allAtoms_nil

theorem dotT_atoms (eqw : V) (D : ℕ) (v : ℕ → ℕ) (n : ℕ) : AllAtoms (dotT eqw D v n) :=
  allAtoms_map_flatten fun l _ ↦ by
    unfold dotStepT
    split <;> (repeat' apply allAtoms_cons) <;> exact allAtoms_nil

theorem oqSplitT_atoms (b p k : ℕ) : AllAtoms (oqSplitT b p k) := by
  unfold oqSplitT
  repeat' apply allAtoms_cons
  exact allAtoms_nil

theorem oqSplitsT_atoms (s : Oq) (b S : ℕ) : AllAtoms (oqSplitsT s b S) :=
  allAtoms_map_flatten fun _ _ ↦ oqSplitT_atoms _ _ _

/-! ## The dot product -/

theorem mem_dotT {eqw : V} {D : ℕ} {v : ℕ → ℕ} {n l : ℕ} (hl : l < n) {s : Stmt}
    (h : s ∈ dotStepT eqw D v l) : s ∈ dotT eqw D v n :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩, h⟩

/-- **A dot product with the eq table**: where the table's words at `eqw` are `e`, the last sum
is `Σ_(l < n) e_l·v_l`. -/
theorem dot_sound {eqw : V} {D n : ℕ} {v : ℕ → ℕ} {e : ℕ → E} (hn : 1 ≤ n)
    (hA : ∀ a, Stmt.atom a ∈ dotT eqw D v n → a.Holds rd σ)
    (hE : ∀ l < n, LoadHolds rd (σ eqw) l (e l)) :
    σ (.n (dotAcc D (n - 1))) = ∑ l ∈ Finset.range n, e l * σ (.n (v l)) := by
  have step : ∀ l < n, ∀ a, Stmt.atom a ∈ dotStepT eqw D v l → a.Holds rd σ :=
    fun l hl a h ↦ hA a (mem_dotT hl h)
  refine dotRun_eq (acc := fun l ↦ σ (.n (dotAcc D l))) (w := e) (v := fun l ↦ σ (.n (v l))) hn
    ?_ fun l hl ↦ ?_
  · have l0 := step 0 (by omega) (.load (.n D) eqw 0) (by simp [dotStepT])
    have m0 := step 0 (by omega) (.mul (.n (D + 1)) (.n D) (.n (v 0))) (by simp [dotStepT])
    simp only [Atom.Holds] at l0 m0
    simp only [dotAcc, Nat.mul_zero, Nat.add_zero]
    rw [m0, loadHolds_unique l0 (hE 0 (by omega))]
  · have hs := step (l + 1) hl
    have ld := hs (.load (.n (D + 3 * (l + 1) - 1)) eqw (l + 1)) (by simp [dotStepT])
    have ml := hs (.mul (.n (D + 3 * (l + 1))) (.n (D + 3 * (l + 1) - 1)) (.n (v (l + 1))))
      (by simp [dotStepT])
    have ad := hs (.add (.n (D + 3 * (l + 1) + 1)) (.n (D + 3 * (l + 1) - 2))
      (.n (D + 3 * (l + 1)))) (by simp [dotStepT])
    simp only [Atom.Holds] at ld ml ad
    simp only [dotAcc]
    rw [ad, ml, loadHolds_unique ld (hE (l + 1) hl),
      show D + 3 * (l + 1) - 2 = D + 3 * l + 1 by omega]

/-- **The eq table's dot product is the fold**: where `eqw` holds the eq table of `alphas` and the
lanes at `v` are `lanes`, `2^|alphas|` of them, the last sum is `foldRow lanes alphas`. -/
theorem dot_foldRow {eqw : V} {D : ℕ} {v : ℕ → ℕ} {alphas lanes : List E}
    (hA : ∀ a, Stmt.atom a ∈ dotT eqw D v (2 ^ alphas.length) → a.Holds rd σ)
    (hE : EqwAt rd (σ eqw) alphas) (hl : lanes.length = 2 ^ alphas.length)
    (hv : ∀ l < 2 ^ alphas.length, σ (.n (v l)) = lanes.getD l 0) :
    σ (.n (dotAcc D (2 ^ alphas.length - 1))) = foldRow lanes alphas := by
  rw [dot_sound Nat.one_le_two_pow hA hE, foldRow_eq_sum lanes alphas hl]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [hv l (Finset.mem_range.mp hl)]

/-! ## The deeper row -/

/-- A deeper level's row's `K` words: both limbs of each hinted cell. -/
def oqRow (s : Oq) (b : ℕ) (σ : Val) : List K :=
  (List.range s.ncells).flatMap fun j ↦ [(σ (.n (b + j))).limb 0, (σ (.n (b + j))).limb 1]

/-- The pairs `f j`, one after the other: twice their count. -/
theorem limbPairs_length (n : ℕ) (f : ℕ → K × K) :
    ((List.range n).flatMap fun j ↦ [(f j).1, (f j).2]).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_singleton, List.length_cons, List.length_nil]
    omega

/-- Entry `i` of the pairs `f j`, one after the other. -/
theorem limbPairs_getD (n : ℕ) (f : ℕ → K × K) {i : ℕ} (hi : i < 2 * n) :
    ((List.range n).flatMap fun j ↦ [(f j).1, (f j).2]).getD i 0 =
      if i % 2 = 0 then (f (i / 2)).1 else (f (i / 2)).2 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i < 2 * n
    · rw [List.getD_append _ _ _ _ (by rw [limbPairs_length]; exact h), ih h]
    · rw [List.getD_append_right _ _ _ _ (by rw [limbPairs_length]; omega), limbPairs_length]
      have : i = 2 * n ∨ i = 2 * n + 1 := by omega
      rcases this with rfl | rfl
      · simp
      · simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

theorem length_oqRow (s : Oq) (b : ℕ) (σ : Val) : (oqRow s b σ).length = 2 * s.ncells :=
  limbPairs_length s.ncells fun j ↦ ((σ (.n (b + j))).limb 0, (σ (.n (b + j))).limb 1)

theorem getD_oqRow (s : Oq) (b : ℕ) (σ : Val) {i : ℕ} (hi : i < 2 * s.ncells) :
    (oqRow s b σ).getD i 0 =
      if i % 2 = 0 then (σ (.n (b + i / 2))).limb 0 else (σ (.n (b + i / 2))).limb 1 :=
  limbPairs_getD s.ncells (fun j ↦ ((σ (.n (b + j))).limb 0, (σ (.n (b + j))).limb 1)) hi

theorem getD_extRow : ∀ (w : List K) (m : ℕ), 3 * m + 2 < w.length →
    (extRow w).getD m 0 =
      E.ofLimbs (w.getD (3 * m) 0) (w.getD (3 * m + 1) 0) (w.getD (3 * m + 2) 0)
  | c0 :: c1 :: c2 :: rest, 0, _ => by simp [extRow]
  | c0 :: c1 :: c2 :: rest, m + 1, h => by
    rw [extRow, List.getD_cons_succ, getD_extRow rest m (by simp at h; omega)]
    simp only [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega,
      show 3 * m + 1 + 1 + 1 + 1 = 3 * m + 1 + 1 + 1 + 1 by omega, List.getD_cons_succ]
  | [], _, h | [_], _, h | [_, _], _, h => by simp at h

theorem length_extRow : ∀ w : List K, (extRow w).length = w.length / 3
  | c0 :: c1 :: c2 :: rest => by
    rw [extRow, List.length_cons, length_extRow rest]
    simp only [List.length_cons]
    omega
  | [] => by simp [extRow]
  | [_] => by simp [extRow]
  | [_, _] => by simp [extRow]

/-! ## The lanes -/

private theorem yInvW_eq : yInvW = y⁻¹ := by rw [y_inv]; rfl

private theorem word_y_sq' : word 0 0 1 = y * y := by rw [y_mul_y]; rfl

private theorem word_y' : word 0 1 = y := by rw [y_eq]; rfl

/-- **Pair `p`'s lanes** (`split_limbs` of the middle cell `c₁`): with the outer cells' top limbs
zero, lane `2p` is `(c₀.0, c₀.1, c₁.0)` and lane `2p + 1` is `(c₁.1, c₂.0, c₂.1)`. -/
theorem oqSplit_sound {b p k : ℕ} (hA : ∀ a, Stmt.atom a ∈ oqSplitT b p k → a.Holds rd σ)
    (h0 : (σ (.n (b + 3 * p))).limb 2 = 0) (h2 : (σ (.n (b + 3 * p + 2))).limb 2 = 0) :
    σ (.n (k + 6)) = E.ofLimbs ((σ (.n (b + 3 * p))).limb 0) ((σ (.n (b + 3 * p))).limb 1)
        ((σ (.n (b + 3 * p + 1))).limb 0) ∧
      σ (.n (k + 9)) = E.ofLimbs ((σ (.n (b + 3 * p + 1))).limb 1)
        ((σ (.n (b + 3 * p + 2))).limb 0) ((σ (.n (b + 3 * p + 2))).limb 1) := by
  have g : ∀ a, Stmt.atom a ∈ oqSplitT b p k → a.Holds rd σ := hA
  have a1 := g _ (by simp [oqSplitT] : Stmt.atom (.add (.n (k + 1)) (.n (b + 3 * p + 1)) (.n k)) ∈ _)
  have c2 := g _ (by simp [oqSplitT] : Stmt.atom (.const (.n (k + 2)) yInvW) ∈ _)
  have m3 := g _ (by simp [oqSplitT] :
    Stmt.atom (.mul (.n (k + 3)) (.n (k + 1)) (.n (k + 2))) ∈ _)
  have ik := g _ (by simp [oqSplitT] : Stmt.atom (.assertInK (.n k) (.n (k + 3))) ∈ _)
  have c4 := g _ (by simp [oqSplitT] : Stmt.atom (.const (.n (k + 4)) (word 0 0 1)) ∈ _)
  have m5 := g _ (by simp [oqSplitT] : Stmt.atom (.mul (.n (k + 5)) (.n (k + 4)) (.n k)) ∈ _)
  have a6 := g _ (by simp [oqSplitT] :
    Stmt.atom (.add (.n (k + 6)) (.n (b + 3 * p)) (.n (k + 5))) ∈ _)
  have c7 := g _ (by simp [oqSplitT] : Stmt.atom (.const (.n (k + 7)) (word 0 1)) ∈ _)
  have m8 := g _ (by simp [oqSplitT] :
    Stmt.atom (.mul (.n (k + 8)) (.n (k + 7)) (.n (b + 3 * p + 2))) ∈ _)
  have a9 := g _ (by simp [oqSplitT] :
    Stmt.atom (.add (.n (k + 9)) (.n (k + 3)) (.n (k + 8))) ∈ _)
  simp only [Atom.Holds] at a1 c2 m3 ik c4 m5 a6 c7 m8 a9
  have hhi : σ (.n (k + 3)) = (σ (.n (b + 3 * p + 1)) + σ (.n k)) * y⁻¹ := by
    rw [m3, a1, c2, yInvW_eq]
  obtain ⟨hx, hlo⟩ := (split_iff _ _).mp ⟨ik.1, hhi ▸ ik.2⟩
  have hhi' : σ (.n (k + 3)) = ofK ((σ (.n (b + 3 * p + 1))).limb 1) := by
    rw [hhi, hlo, split_hi hx]
  refine ⟨?_, ?_⟩
  · rw [a6, m5, c4, word_y_sq', hlo, add_y_mul_y_mul_ofK, h0, zero_add]
  · have hy2 : y * σ (.n (b + 3 * p + 2)) =
        E.ofLimbs 0 ((σ (.n (b + 3 * p + 2))).limb 0) ((σ (.n (b + 3 * p + 2))).limb 1) := by
      rw [mul_comm y]
      conv_lhs => rw [eq_ofLimbs_of_limb2 h2]
      rw [ofLimbs_mul_y, add_zero]
    rw [a9, m8, c7, word_y', hhi', hy2, ofK_eq_ofLimbs, add_limbs]
    simp

theorem mem_oqSplitsT {s : Oq} {b S p : ℕ} (hp : p < s.I / 2) {a : Stmt}
    (h : a ∈ oqSplitT b p (S + 10 * p)) : a ∈ oqSplitsT s b S :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩, h⟩

/-- **A deeper row's lanes**: with every cell's top limb zero, lane `l < I` is the row's lane `l`
(`extRow`). -/
theorem oqLane_eq {s : Oq} (hb : s.base ≠ 1) (hf : 1 ≤ s.folds) {b S : ℕ}
    (hA : ∀ a, Stmt.atom a ∈ oqSplitsT s b S → a.Holds rd σ)
    (htop : ∀ j < s.ncells, (σ (.n (b + j))).limb 2 = 0) {l : ℕ} (hl : l < s.I) :
    σ (.n (oqLane S l)) = (extRow (oqRow s b σ)).getD l 0 := by
  have hI : s.I = 2 * (s.I / 2) := by
    have h : s.I = 2 ^ s.folds := rfl
    rw [h, show s.folds = s.folds - 1 + 1 by omega, pow_succ]
    omega
  have hn : s.ncells = 3 * (s.I / 2) := by simp only [Oq.ncells, hb, ↓reduceIte]; omega
  have hp : l / 2 < s.I / 2 := by omega
  obtain ⟨e0, e1⟩ := oqSplit_sound (k := S + 10 * (l / 2))
    (fun a h ↦ hA a (mem_oqSplitsT hp h)) (htop _ (by omega)) (by
      rw [show b + 3 * (l / 2) + 2 = b + (3 * (l / 2) + 2) by omega]; exact htop _ (by omega))
  have hlen := length_oqRow s b σ
  have g0 := getD_oqRow s b σ (i := 3 * l) (by rw [hn]; omega)
  have g1 := getD_oqRow s b σ (i := 3 * l + 1) (by rw [hn]; omega)
  have g2 := getD_oqRow s b σ (i := 3 * l + 2) (by rw [hn]; omega)
  rw [getD_extRow _ l (by rw [hlen, hn]; omega), g0, g1, g2]
  unfold oqLane
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · rw [ite_eq_left h]
    have i0 : 3 * l % 2 = 0 := by omega
    have i1 : (3 * l + 1) % 2 = 1 := by omega
    have i2 : (3 * l + 2) % 2 = 0 := by omega
    have j0 : 3 * l / 2 = 3 * (l / 2) := by omega
    have j1 : (3 * l + 1) / 2 = 3 * (l / 2) := by omega
    have j2 : (3 * l + 2) / 2 = 3 * (l / 2) + 1 := by omega
    rw [ite_eq_left i0, ite_eq_right (by omega), ite_eq_left i2, j0, j1, j2]
    simp only [Nat.add_assoc] at e0 ⊢
    exact e0
  · rw [ite_eq_right (by omega)]
    have i0 : 3 * l % 2 = 1 := by omega
    have i1 : (3 * l + 1) % 2 = 0 := by omega
    have i2 : (3 * l + 2) % 2 = 1 := by omega
    have j0 : 3 * l / 2 = 3 * (l / 2) + 1 := by omega
    have j1 : (3 * l + 1) / 2 = 3 * (l / 2) + 2 := by omega
    have j2 : (3 * l + 2) / 2 = 3 * (l / 2) + 2 := by omega
    rw [ite_eq_right (by omega), ite_eq_left i1, ite_eq_right (by omega), j0, j1, j2]
    simp only [Nat.add_assoc] at e1 ⊢
    exact e1

/-! ## The fold -/

/-- **The fold** (`opening_query` deeper): with every cell's top limb zero and `eqw` holding the
eq table of `alphas`, `folds` of them, its value is `foldRow` of the row's lanes at `alphas`. -/
theorem oqFold_sound {s : Oq} (hb : s.base ≠ 1) (hf : 1 ≤ s.folds) {eqw : V} {b S D : ℕ}
    (hSp : ∀ a, Stmt.atom a ∈ oqSplitsT s b S → a.Holds rd σ)
    (hD : ∀ a, Stmt.atom a ∈ dotT eqw D (oqLane S) s.I → a.Holds rd σ)
    (htop : ∀ j < s.ncells, (σ (.n (b + j))).limb 2 = 0)
    {alphas : List E} (hal : alphas.length = s.folds) (hE : EqwAt rd (σ eqw) alphas) :
    σ (.n (dotAcc D (s.I - 1))) =
      foldRow (lanesOf (baseIndex s.base) alphas.length (oqRow s b σ)) alphas := by
  have hI : s.I = 2 ^ alphas.length := by rw [hal]; rfl
  have hn : s.ncells = 3 * s.I / 2 := by simp [Oq.ncells, hb]
  have hev : 2 ∣ s.I := by
    rw [hI, hal, show s.folds = s.folds - 1 + 1 by omega, pow_succ]; exact dvd_mul_left _ _
  rw [show lanesOf (baseIndex s.base) alphas.length (oqRow s b σ) = extRow (oqRow s b σ) by
    simp [lanesOf, baseIndex, hb], hI]
  refine dot_foldRow (by rw [← hI]; exact hD) hE ?_ fun l hl ↦ ?_
  · rw [length_extRow, length_oqRow, hn, ← hI]; omega
  · exact oqLane_eq hb hf hSp htop (by rw [hI]; exact hl)

end
end LeanVM.Guest.B1
