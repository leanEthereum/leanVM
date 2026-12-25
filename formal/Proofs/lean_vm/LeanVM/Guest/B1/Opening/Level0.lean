/-
  LeanVM.Guest.B1.Opening.Level0

  `level0_row` and `level0_rows`: a row's leaf digest and fold, from their templates.
-/

module

public import LeanVM.Guest.B1.Opening.Level0T
public import LeanVM.Guest.B1.Opening.QueriesLeaf
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Guest.B1.Opening.FoldAlg
import LeanVM.Guest.B1.Opening.QueriesRow
import LeanVM.Core.Value.Tower
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A level-0 row's leaf digest and fold (`level0_row`, `level0_rows`)

A level-0 leaf is `64` words of `K`, two a cell, the first `z` the zeros of the lanes the commitment leaves
out. `l0Row z b σ` is the row hinted from `b`: the limbs of its leaf's cells, `z / 2` zeros, then the
hinted ones.

* `l0Prep_sound`: the cells' top limbs being zero (the leaf hash reads them, `oqLeaf_tops`), each is the cell
  of the row's two words, and the row leads with `z` zeros; `l0Leaf_sound`: the leaf hash's digest is
  `merkleLeafDigest` of the row.
* `conj_sound`: `conjugate`'s value, its hinted limbs pinned; `l0Dot_sound`: a dot product of the cells;
  `l0Fold_sound`: the fold's value is `foldRow` of the row's lanes (the row reversed) at the level's
  challenges, where the loaded words are their weights (`foldRow_eq_cells`).
* `l0Row_holds`, `l0Rows_holds`: what the functions' bodies give of their rows (`L0RowOk`), each
  row's fold at its query's cell `qFold`.
* `l0Row_call`, `l0Rows_call`: the same of a call of a specialization, its rows read off the
  callee's frame, in a program that finds the functions (`L0FnsP`, `L0All`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- A list literal of atoms. -/
local macro "l0_atoms" : tactic => `(tactic| (repeat' apply allAtoms_cons) <;> exact allAtoms_nil)

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## The row -/

/-- The row hinted from `b`: its leaf's cells' two low limbs. -/
def l0Row (z b : ℕ) (σ : Val) : List K :=
  (List.range 32).flatMap fun c ↦ [(σ (.n (l0Cell z b c))).limb 0, (σ (.n (l0Cell z b c))).limb 1]

theorem length_l0Row (z b : ℕ) (σ : Val) : (l0Row z b σ).length = 64 :=
  limbPairs_length 32 fun c ↦ ((σ (.n (l0Cell z b c))).limb 0, (σ (.n (l0Cell z b c))).limb 1)

theorem getD_l0Row (z b : ℕ) (σ : Val) {j : ℕ} (hj : j < 64) :
    (l0Row z b σ).getD j 0 =
      if j % 2 = 0 then (σ (.n (l0Cell z b (j / 2)))).limb 0 else (σ (.n (l0Cell z b (j / 2)))).limb 1 :=
  limbPairs_getD 32 (fun c ↦ ((σ (.n (l0Cell z b c))).limb 0, (σ (.n (l0Cell z b c))).limb 1)) hj

/-- A cell of the row, its limbs. -/
theorem rowCell_l0Row (z b : ℕ) (σ : Val) {c : ℕ} (hc : c < 32) :
    rowCell (l0Row z b σ) c =
      E.ofLimbs ((σ (.n (l0Cell z b c))).limb 0) ((σ (.n (l0Cell z b c))).limb 1) 0 := by
  rw [rowCell, getD_l0Row z b σ (by omega), getD_l0Row z b σ (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), show 2 * c / 2 = c by omega, show (2 * c + 1) / 2 = c by omega]

/-! ## Atoms -/

theorem l0LoadT_atoms (p : V) (k n : ℕ) : AllAtoms (l0LoadT p k n) := fun s hs ↦ by
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩

theorem l0PrepT_atoms (z b : ℕ) : AllAtoms (l0PrepT z b) := by
  unfold l0PrepT
  refine allAtoms_append (allAtoms_append (oqRowT_atoms _ _) ?_) ?_
  · exact fun s hs ↦ by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩
  · split
    · unfold l0HalfT; l0_atoms
    · exact allAtoms_nil

theorem conjT_atoms (v k : ℕ) (c : E) : AllAtoms (conjT v k c) := by unfold conjT; l0_atoms

theorem l0DotT_atoms (z w b D : ℕ) : AllAtoms (l0DotT z w b D) :=
  allAtoms_map_flatten fun g _ ↦ by
    unfold l0GroupT l0SumT
    refine allAtoms_append (allAtoms_map_flatten fun i _ ↦ ?_) (allAtoms_cons ?_)
    · split <;> l0_atoms
    · split <;> l0_atoms

theorem l0FoldT_atoms (z w b D : ℕ) : AllAtoms (l0FoldT z w b D) := by
  unfold l0FoldT
  exact allAtoms_append (allAtoms_append (allAtoms_append (l0DotT_atoms _ _ _ _) (l0DotT_atoms _ _ _ _))
    (conjT_atoms _ _ _)) (by l0_atoms)

theorem l0RowA_atoms (z : ℕ) : AllAtoms (l0RowA z) := by
  unfold l0RowA
  exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append
    (l0LoadT_atoms _ _ _) (l0PrepT_atoms _ _)) (oqPadT_atoms _)) (oqLeafT_atoms _ _ _ _))
    (l0FoldT_atoms _ _ _ _)) (by l0_atoms)

theorem l0RowsA_atoms (z : ℕ) : AllAtoms (l0RowsA z) := by
  unfold l0RowsA
  exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append
    (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (l0LoadT_atoms _ _ _)
    (l0PrepT_atoms _ _)) (oqPadT_atoms _)) (oqLeafT_atoms _ _ _ _)) (l0PrepT_atoms _ _))
    (oqLeafT_atoms _ _ _ _)) (l0FoldT_atoms _ _ _ _)) (by l0_atoms)) (l0FoldT_atoms _ _ _ _)) (by l0_atoms)

/-! ## The leaf -/

theorem mem_l0PrepT_half {z b : ℕ} (hodd : z % 2 = 1) {a : Atom}
    (h : Stmt.atom a ∈ l0HalfT b) : Stmt.atom a ∈ l0PrepT z b := by
  unfold l0PrepT
  exact List.mem_append_right _ (by rw [ite_eq_left hodd]; exact h)

theorem mem_l0PrepT_zero {z b c : ℕ} (hc : c < z / 2) :
    Stmt.atom (.const (.n (b + l0N z + c)) (word 0 0)) ∈ l0PrepT z b := by
  unfold l0PrepT
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))

/-- **The row and its cells**, the cells' top limbs zero: the leaf's cell `c` is the cell of the row's words `2c`,
`2c + 1`, and the row leads with `z` zeros. -/
theorem l0Prep_sound {z b : ℕ} (hz : z < 32)
    (hA : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (htop : ∀ c < 32, (σ (.n (l0Cell z b c))).limb 2 = 0) :
    (∀ c < 32, σ (.n (l0Cell z b c)) = rowCell (l0Row z b σ) c) ∧
      (l0Row z b σ).take z = List.replicate z 0 := by
  refine ⟨fun c hc ↦ by rw [rowCell_l0Row z b σ hc]; exact eq_ofLimbs_of_limb2 (htop c hc), ?_⟩
  have hzero : ∀ c < z / 2, σ (.n (l0Cell z b c)) = 0 := fun c hc ↦ by
    have := hA _ (mem_l0PrepT_zero (b := b) hc)
    simp only [Atom.Holds] at this
    rw [l0Cell, ite_eq_left hc, this, word_zero]
  refine List.ext_getElem (by simp [length_l0Row]; omega) fun j h1 h2 ↦ ?_
  have hj : j < z := by simpa using h2
  have hg := getD_l0Row z b σ (show j < 64 by omega)
  rw [List.getD_eq_getElem _ _ (by rw [length_l0Row]; omega)] at hg
  rw [List.getElem_take, List.getElem_replicate, hg]
  by_cases hc : j / 2 < z / 2
  · rw [hzero _ hc]; split <;> rfl
  · -- the odd count's last zero, the low limb of a cell `y` times a word of `K`
    have hodd : z % 2 = 1 := by omega
    have c0 := hA _ (mem_l0PrepT_half hodd (by simp [l0HalfT] :
      Stmt.atom (.const (.n (b + 32)) (word 1 0 1)) ∈ l0HalfT b))
    have m1 := hA _ (mem_l0PrepT_half hodd (by simp [l0HalfT] :
      Stmt.atom (.mul (.n (b + 33)) (.n b) (.n (b + 32))) ∈ l0HalfT b))
    have k1 := hA _ (mem_l0PrepT_half hodd (by simp [l0HalfT] :
      Stmt.atom (.assertInK (.n (b + 33)) (.n (b + 33))) ∈ l0HalfT b))
    simp only [Atom.Holds] at c0 m1 k1
    have hk := k1.1
    rw [m1, c0, word_y_inv, eq_ofLimbs (σ (.n b)), ofLimbs_mul_y_inv, isInK_ofLimbs_iff] at hk
    rw [ite_eq_left (by omega), l0Cell, ite_eq_right hc, show b + (j / 2 - z / 2) = b by omega]
    exact hk.2

/-- The leaf's shape is level 0's. -/
theorem l0Oq_rowShape : l0Oq.RowShape := Or.inl ⟨rfl, rfl⟩

/-- **The leaf hash**: with the padding run `1, 0, 0, 0, 0` at `pr`, the digest is the row's,
`digestHalves (merkleLeafDigest (l0Row z b σ))`. -/
theorem l0Leaf_sound {z b pr kL : ℕ} (hz : z < 32)
    (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (hL : ∀ a, Stmt.atom a ∈ oqLeafT l0Oq (l0Cell z b) pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hzr : ∀ i < 4, σ (.n (pr + 1 + i)) = 0) :
    (σ (.n (l0Dig kL)), σ (.n (l0Dig kL + 1))) =
      digestHalves (merkleLeafDigest (l0Row z b σ)) := by
  have hn : l0Oq.ncells = 32 := rfl
  have h := oqLeaf_sound l0Oq_rowShape hL hpad hzr (cs := (List.range 32).map (rowCell (l0Row z b σ)))
    (by simp [hn])
    (fun j hj ↦ by
      rw [hn] at hj
      rw [(l0Prep_sound hz hP (oqLeaf_tops l0Oq_rowShape hL)).1 j hj]
      simp [List.getD_eq_getElem?_getD, hj])
    (cellsBytes_packed _ 32 (length_l0Row z b σ))
  have e1 : oqOut l0Oq kL (l0Oq.B - 1) 1 = l0Dig kL + 1 := by
    simp [l0Dig, oqOut, oqBs, Oq.B, Oq.ncells, Oq.I, l0Oq, rate]
  rw [e1] at h
  exact h

/-! ## The conjugate -/

/-- **`conjugate`'s limbs, pinned**: the hinted values are the word's two low limbs, the derived one its top
limb. -/
theorem conj_limbs {v k : ℕ} {c : E} (hA : ∀ a, Stmt.atom a ∈ conjT v k c → a.Holds rd σ) :
    σ (.n k) = ofK ((σ (.n v)).limb 0) ∧ σ (.n (k + 1)) = ofK ((σ (.n v)).limb 1) ∧
      σ (.n (k + 7)) = ofK ((σ (.n v)).limb 2) := by
  have a2 := hA (.add (.n (k + 2)) (.n v) (.n k)) (by simp [conjT])
  have c3 := hA (.const (.n (k + 3)) (word 1 0 1)) (by simp [conjT])
  have m4 := hA (.mul (.n (k + 4)) (.n (k + 2)) (.n (k + 3))) (by simp [conjT])
  have a5 := hA (.add (.n (k + 5)) (.n (k + 4)) (.n (k + 1))) (by simp [conjT])
  have c6 := hA (.const (.n (k + 6)) (word 1 0 1)) (by simp [conjT])
  have m7 := hA (.mul (.n (k + 7)) (.n (k + 5)) (.n (k + 6))) (by simp [conjT])
  have k1 := hA (.assertInK (.n k) (.n (k + 1))) (by simp [conjT])
  have k2 := hA (.assertInK (.n (k + 7)) (.n (k + 7))) (by simp [conjT])
  simp only [Atom.Holds] at a2 c3 m4 a5 c6 m7 k1 k2
  have h7 : σ (.n (k + 7)) = ((σ (.n v) + σ (.n k)) * y⁻¹ + σ (.n (k + 1))) * y⁻¹ := by
    rw [m7, a5, m4, a2, c3, c6, word_y_inv]
  obtain ⟨e0, e1⟩ := (limbs_iff _ _ _).mp ⟨k1.1, k1.2, h7 ▸ k2.1⟩
  exact ⟨e0, e1, by rw [h7, e0, e1, limbs_top]⟩

/-- **`conjugate`**: its value from the word's limbs. -/
theorem conj_value {v k : ℕ} {c : E} (hA : ∀ a, Stmt.atom a ∈ conjT v k c → a.Holds rd σ) :
    σ (.n (k + 13)) = ofK ((σ (.n v)).limb 0) + c * (ofK ((σ (.n v)).limb 1) + c * ofK ((σ (.n v)).limb 2)) := by
  obtain ⟨e0, e1, e7⟩ := conj_limbs hA
  have c8 := hA (.const (.n (k + 8)) c) (by simp [conjT])
  have c9 := hA (.const (.n (k + 9)) c) (by simp [conjT])
  have m10 := hA (.mul (.n (k + 10)) (.n (k + 9)) (.n (k + 7))) (by simp [conjT])
  have a11 := hA (.add (.n (k + 11)) (.n (k + 1)) (.n (k + 10))) (by simp [conjT])
  have m12 := hA (.mul (.n (k + 12)) (.n (k + 8)) (.n (k + 11))) (by simp [conjT])
  have a13 := hA (.add (.n (k + 13)) (.n k) (.n (k + 12))) (by simp [conjT])
  simp only [Atom.Holds] at c8 c9 m10 a11 m12 a13
  rw [a13, m12, a11, m10, c8, c9, e0, e1, e7]

/-! ## The fold -/

/-- A dot product of `m ≥ 1` terms: its last sum. -/
theorem l0Sum_sound {w m k : ℕ} {v : ℕ → ℕ} (hm : 1 ≤ m)
    (hA : ∀ a, Stmt.atom a ∈ l0SumT w v m k → a.Holds rd σ) :
    σ (.n (k + 2 * m - 2)) = ∑ i ∈ Finset.range m, σ (.n (w + i)) * σ (.n (v i)) := by
  have step : ∀ i < m, ∀ a, Stmt.atom a ∈ (if i = 0 then [Stmt.atom (.mul (.n k) (.n w) (.n (v 0)))]
      else [.atom (.mul (.n (k + 2 * i - 1)) (.n (w + i)) (.n (v i))),
        .atom (.add (.n (k + 2 * i)) (.n (k + 2 * i - 2)) (.n (k + 2 * i - 1)))]) → a.Holds rd σ :=
    fun i hi a h ↦ hA a (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩)
  have h := dotRun_eq (acc := fun i ↦ σ (.n (k + 2 * i))) (w := fun i ↦ σ (.n (w + i)))
    (v := fun i ↦ σ (.n (v i))) hm
    (step 0 (by omega) (.mul (.n k) (.n w) (.n (v 0))) (by simp)) fun i hi ↦ by
      have m1 := step (i + 1) hi (.mul (.n (k + 2 * (i + 1) - 1)) (.n (w + (i + 1))) (.n (v (i + 1)))) (by simp)
      have a1 := step (i + 1) hi (.add (.n (k + 2 * (i + 1))) (.n (k + 2 * (i + 1) - 2))
        (.n (k + 2 * (i + 1) - 1))) (by simp)
      simp only [Atom.Holds] at m1 a1
      rw [a1, m1, show k + 2 * (i + 1) - 2 = k + 2 * i by omega]
  rw [← h, show k + 2 * (m - 1) = k + 2 * m - 2 by omega]

/-- The cells of the groups up to `g`. -/
private theorem l0M_full {z g : ℕ} (hg : g + 1 < l0Gs z) : l0M z g = 8 := by
  unfold l0Gs at hg; unfold l0M; omega

private theorem l0M_pos {z g : ℕ} (hg : g < l0Gs z) : 1 ≤ l0M z g := by
  unfold l0Gs at hg; unfold l0M; omega

/-- **The groups of a dot product up to `g`**: the terms of their cells, each its two weights' product times its
cell. -/
theorem l0Tot_sound {z w b D : ℕ} (hA : ∀ a, Stmt.atom a ∈ l0DotT z w b D → a.Holds rd σ) :
    ∀ g < l0Gs z, σ (.n (l0Tot z D g)) = ∑ n ∈ Finset.range (8 * g + l0M z g),
      σ (.n (w + n % 8)) * σ (.n (w + 8 + n / 8)) * σ (.n (l0Cell z b (31 - n))) := by
  have grp : ∀ g < l0Gs z, ∀ a, Stmt.atom a ∈ l0GroupT z w b D g → a.Holds rd σ := fun g hg a h ↦
    hA a (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩, h⟩)
  -- a group's product
  have hgrp : ∀ g < l0Gs z, σ (.n (l0G D g + 2 * l0M z g - 1)) = ∑ i ∈ Finset.range (l0M z g),
      σ (.n (w + (8 * g + i) % 8)) * σ (.n (w + 8 + (8 * g + i) / 8)) *
        σ (.n (l0Cell z b (31 - (8 * g + i)))) := fun g hg ↦ by
    have hp := l0M_pos hg
    have hs := l0Sum_sound hp fun a h ↦ grp g hg a (by
      unfold l0GroupT; exact List.mem_append_left _ h)
    have m1 := grp g hg (.mul (.n (l0G D g + 2 * l0M z g - 1)) (.n (w + 8 + g))
      (.n (l0G D g + 2 * l0M z g - 1 - 1))) (by
        unfold l0GroupT; exact List.mem_append_right _ (List.mem_cons_self))
    simp only [Atom.Holds] at m1
    rw [m1, show l0G D g + 2 * l0M z g - 1 - 1 = l0G D g + 2 * l0M z g - 2 by omega, hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi8 : i < 8 := lt_of_lt_of_le (Finset.mem_range.mp hi) (by unfold l0M; omega)
    rw [show (8 * g + i) % 8 = i by omega, show (8 * g + i) / 8 = g by omega]
    ring
  intro g
  induction g with
  | zero =>
    intro h0
    have h := hgrp 0 h0
    simp only [Nat.mul_zero, Nat.zero_add] at h
    simpa [l0Tot] using h
  | succ g ih =>
    intro hg
    have hf := l0M_full hg
    have a1 := grp (g + 1) hg (.add (.n (l0G D (g + 1) + 2 * l0M z (g + 1) - 1 + 1)) (.n (l0Tot z D g))
      (.n (l0G D (g + 1) + 2 * l0M z (g + 1) - 1))) (by
        unfold l0GroupT
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (by simp)))
    simp only [Atom.Holds] at a1
    rw [show l0Tot z D (g + 1) = l0G D (g + 1) + 2 * l0M z (g + 1) - 1 + 1 by unfold l0Tot; omega, a1,
      ih (by omega), hgrp (g + 1) hg, hf, show 8 * g + 8 = 8 * (g + 1) by ring, Finset.sum_range_add]

/-- **A dot product of the row's cells**: over the `32 - z / 2` first of them from the last one down. -/
theorem l0Dot_sound {z w b D : ℕ} (hz : z < 32) (hA : ∀ a, Stmt.atom a ∈ l0DotT z w b D → a.Holds rd σ) :
    σ (.n (l0DotV z D)) = ∑ n ∈ Finset.range (l0N z),
      σ (.n (w + n % 8)) * σ (.n (w + 8 + n / 8)) * σ (.n (l0Cell z b (31 - n))) := by
  have hN : 17 ≤ l0N z := by unfold l0N; omega
  rw [l0DotV, l0Tot_sound hA (l0Gs z - 1) (by unfold l0Gs; omega),
    show 8 * (l0Gs z - 1) + l0M z (l0Gs z - 1) = l0N z by unfold l0M l0Gs; omega]

/-- **The fold**: where the values from `w` are the weights of the level's six challenges `alphas`, its
value is `foldRow` of the row's lanes at `alphas`. -/
theorem l0Fold_sound {z w b D : ℕ} (hz : z < 32)
    (hD : ∀ a, Stmt.atom a ∈ l0FoldT z w b D → a.Holds rd σ)
    (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (htop : ∀ c < 32, (σ (.n (l0Cell z b c))).limb 2 = 0)
    {alphas : List E} (hal : alphas.length = 6)
    (hW : ∀ k < 24, σ (.n (w + k)) = (l0Weights alphas).getD k 0) :
    σ (.n (l0Val z D)) = foldRow (lanesOf 1 (l0Row z b σ)) alphas := by
  have mem : ∀ {a}, (Stmt.atom a ∈ l0DotT z w b D ∨ Stmt.atom a ∈ l0DotT z (w + 12) b (l0D2 z D) ∨
      Stmt.atom a ∈ conjT (l0DotV z (l0D2 z D)) (l0Cj z D) (word 0 0 1) ∨
      a = .add (.n (l0Val z D)) (.n (l0DotV z D)) (.n (l0Cj z D + 13))) → a.Holds rd σ := fun h ↦ hD _ (by
    unfold l0FoldT; simp only [List.mem_append, List.mem_singleton, Stmt.atom.injEq]; tauto)
  have hcell := (l0Prep_sound hz hP htop).1
  -- a dot product over all the cells: those of zeros alone add nothing
  have hdot : ∀ u D', u ≤ 12 → (∀ a, Stmt.atom a ∈ l0DotT z (w + u) b D' → a.Holds rd σ) →
      σ (.n (l0DotV z D')) = ∑ n ∈ Finset.range 32, (l0Weights alphas).getD (u + n % 8) 0 *
        (l0Weights alphas).getD (u + 8 + n / 8) 0 * rowCell (l0Row z b σ) (31 - n) := fun u D' hu h ↦ by
    have hN : l0N z ≤ 32 := by unfold l0N; omega
    rw [l0Dot_sound hz h, ← Finset.sum_range_add_sum_Ico _ hN,
      Finset.sum_eq_zero (s := Finset.Ico (l0N z) 32) fun n hn ↦ by
        have hn' := Finset.mem_Ico.mp hn
        have hc : 31 - n < z / 2 := by have := hn'.1; unfold l0N at this; omega
        have h0 := hP _ (mem_l0PrepT_zero (b := b) hc)
        simp only [Atom.Holds] at h0
        rw [← hcell _ (by omega), l0Cell, ite_eq_left hc, h0, word_zero, mul_zero], add_zero]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn : n < 32 := lt_of_lt_of_le (Finset.mem_range.mp hn) hN
    rw [hcell _ (by omega), Nat.add_assoc w u, Nat.add_assoc w u, Nat.add_assoc w, hW _ (by omega),
      hW _ (by omega)]
  have hu := hdot 0 D (by omega) fun a h ↦ mem (Or.inl h)
  have hv := hdot 12 (l0D2 z D) le_rfl fun a h ↦ mem (Or.inr (Or.inl h))
  have hc := conj_value (c := word 0 0 1) fun a h ↦ mem (Or.inr (Or.inr (Or.inl h)))
  have hs := mem (Or.inr (Or.inr (Or.inr rfl)))
  simp only [Atom.Holds] at hs
  rw [show word 0 0 1 = E.ofLimbs 0 0 1 from rfl, conjK_eq] at hc
  rw [hs, hc, hu, hv]
  simp only [Nat.zero_add]
  rw [show lanesOf 1 (l0Row z b σ) = (l0Row z b σ).reverse.map ofK by simp [lanesOf],
    foldRow_eq_cells (length_l0Row z b σ) hal]

/-! ## The functions -/

/-- **What a row's call gives**, at `z` zero lanes and the weights at `eqw`: the row is `64`
words, its first `z` zero; `d0, d1` are its leaf digest's halves and `v` its fold at any six
challenges whose weights `eqw` holds. -/
def L0RowOk (rd : Reader) (z : ℕ) (eqw : E) (row : List K) (d0 d1 v : E) : Prop :=
  row.length = 64 ∧ row.take z = List.replicate z 0 ∧
    (d0, d1) = digestHalves (merkleLeafDigest row) ∧
    ∀ alphas : List E, alphas.length = 6 → FoldTabAt rd 1 eqw alphas →
      v = foldRow (lanesOf 1 row) alphas

/-- The weights loaded are the words at their pointer. -/
theorem l0Load_sound {p : V} {k : ℕ} (hA : ∀ a, Stmt.atom a ∈ l0LoadT p k eqw0 → a.Holds rd σ)
    {alphas : List E} (hal : alphas.length = 6) (hE : FoldTabAt rd 1 (σ p) alphas) :
    ∀ c < 24, σ (.n (k + c)) = (l0Weights alphas).getD c 0 := fun c hc ↦ by
  have hE' : WordsAt rd (σ p) (l0Weights alphas) := by simpa [FoldTabAt] using hE
  have h := hA (.load (.n (k + c)) p c) (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
  exact loadHolds_unique h (hE' c (by rw [length_l0Weights hal]; exact hc))

/-- A row's pieces give `L0RowOk`: its cells, its leaf hash and its fold. -/
theorem l0RowOk_of {z w D : ℕ} (hz : z < 32) {eqw : V} {b pr kL : ℕ}
    (hW : ∀ a, Stmt.atom a ∈ l0LoadT eqw w eqw0 → a.Holds rd σ)
    (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (hL : ∀ a, Stmt.atom a ∈ oqLeafT l0Oq (l0Cell z b) pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hzr : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hD : ∀ a, Stmt.atom a ∈ l0FoldT z w b D → a.Holds rd σ) :
    L0RowOk rd z (σ eqw) (l0Row z b σ) (σ (.n (l0Dig kL))) (σ (.n (l0Dig kL + 1)))
      (σ (.n (l0Val z D))) :=
  have htop := oqLeaf_tops l0Oq_rowShape hL
  ⟨length_l0Row z b σ, (l0Prep_sound hz hP htop).2, l0Leaf_sound hz hP hL hpad hzr,
    fun _ hal hE ↦ l0Fold_sound hz hD hP htop hal (l0Load_sound hW hal hE)⟩

/-! ### Where a piece's atoms sit in the bodies -/

theorem mem_l0RowA_load {z : ℕ} {s : Stmt} (h : s ∈ l0LoadT (.n 0) 2 eqw0) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_prep {z : ℕ} {s : Stmt} (h : s ∈ l0PrepT z l0B) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_pad {z : ℕ} {s : Stmt} (h : s ∈ oqPadT (l0K1 z l0B)) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_leaf {z : ℕ} {s : Stmt}
    (h : s ∈ oqLeafT l0Oq (l0Cell z l0B) (l0K1 z l0B) (l0K1 z l0B + 5)) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_fold {z : ℕ} {s : Stmt} (h : s ∈ l0FoldT z 2 l0B (l0F1 z)) :
    s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_store (z : ℕ) :
    Stmt.atom (.load (.n (l0Val z (l0F1 z))) (.n 1) qFold) ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append, List.mem_singleton]; tauto

theorem mem_l0RowsA_load {z : ℕ} {s : Stmt} (h : s ∈ l0LoadT (.n 0) 3 eqw0) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_prep0 {z : ℕ} {s : Stmt} (h : s ∈ l0PrepT z l0B0) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_pad {z : ℕ} {s : Stmt} (h : s ∈ oqPadT (l0K1 z l0B0)) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_leaf0 {z : ℕ} {s : Stmt}
    (h : s ∈ oqLeafT l0Oq (l0Cell z l0B0) (l0K1 z l0B0) (l0K1 z l0B0 + 5)) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_prep1 {z : ℕ} {s : Stmt} (h : s ∈ l0PrepT z (l0B1 z)) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_leaf1 {z : ℕ} {s : Stmt}
    (h : s ∈ oqLeafT l0Oq (l0Cell z (l0B1 z)) (l0K1 z l0B0) (l0K1 z (l0B1 z))) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_fold0 {z : ℕ} {s : Stmt} (h : s ∈ l0FoldT z 3 l0B0 (l0F2 z)) :
    s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_fold1 {z : ℕ} {s : Stmt} (h : s ∈ l0FoldT z 3 (l0B1 z) (l0F3 z)) :
    s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_store0 (z : ℕ) :
    Stmt.atom (.load (.n (l0Val z (l0F2 z))) (.n 1) qFold) ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append, List.mem_singleton]; tauto

theorem mem_l0RowsA_store1 (z : ℕ) :
    Stmt.atom (.load (.n (l0Val z (l0F3 z))) (.n 2) qFold) ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append, List.mem_singleton]; tauto

/-- **`level0_row`'s atoms** at `z` zero lanes: the row's fold is stored at the query's cell
`qFold`, and its leaf digest and fold are `L0RowOk`'s. -/
theorem l0RowA_sound {z : ℕ} (hz : z < 32) (hA : ∀ a, Stmt.atom a ∈ l0RowA z → a.Holds rd σ) :
    LoadHolds rd (σ (.n 1)) qFold (σ (.n (l0Val z (l0F1 z)))) ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z l0B σ) (σ (.n (l0Dig (l0K1 z l0B + 5))))
        (σ (.n (l0Dig (l0K1 z l0B + 5) + 1))) (σ (.n (l0Val z (l0F1 z)))) := by
  have hpadA := oqPad_values (rd := rd) (σ := σ) (pr := l0K1 z l0B) fun a ha ↦
    hA a (mem_l0RowA_pad ha)
  exact ⟨hA _ (mem_l0RowA_store z), l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowA_load ha))
    (fun a ha ↦ hA a (mem_l0RowA_prep ha))
    (fun a ha ↦ hA a (mem_l0RowA_leaf ha)) hpadA.1 hpadA.2 (fun a ha ↦ hA a (mem_l0RowA_fold ha))⟩

/-- **`level0_rows`' atoms** at `z` zero lanes: each row's fold is stored at its query's cell
`qFold`, and its leaf digest and fold are `L0RowOk`'s. -/
theorem l0RowsA_sound {z : ℕ} (hz : z < 32) (hA : ∀ a, Stmt.atom a ∈ l0RowsA z → a.Holds rd σ) :
    LoadHolds rd (σ (.n 1)) qFold (σ (.n (l0Val z (l0F2 z)))) ∧
      LoadHolds rd (σ (.n 2)) qFold (σ (.n (l0Val z (l0F3 z)))) ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z l0B0 σ) (σ (.n (l0Dig (l0K1 z l0B0 + 5))))
        (σ (.n (l0Dig (l0K1 z l0B0 + 5) + 1))) (σ (.n (l0Val z (l0F2 z)))) ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z (l0B1 z) σ)
        (σ (.n (l0Dig (l0K1 z (l0B1 z))))) (σ (.n (l0Dig (l0K1 z (l0B1 z)) + 1)))
        (σ (.n (l0Val z (l0F3 z)))) := by
  have hpadA := oqPad_values (rd := rd) (σ := σ) (pr := l0K1 z l0B0) fun a ha ↦
    hA a (mem_l0RowsA_pad ha)
  exact ⟨hA _ (mem_l0RowsA_store0 z), hA _ (mem_l0RowsA_store1 z),
    l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowsA_load ha))
      (fun a ha ↦ hA a (mem_l0RowsA_prep0 ha))
      (fun a ha ↦ hA a (mem_l0RowsA_leaf0 ha)) hpadA.1 hpadA.2
      (fun a ha ↦ hA a (mem_l0RowsA_fold0 ha)),
    l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowsA_load ha))
      (fun a ha ↦ hA a (mem_l0RowsA_prep1 ha))
      (fun a ha ↦ hA a (mem_l0RowsA_leaf1 ha)) hpadA.1 hpadA.2
      (fun a ha ↦ hA a (mem_l0RowsA_fold1 ha))⟩

/-- **`level0_row`'s body** at `z` zero lanes: it returns its row's leaf digest, the row's fold
at the query's cell `qFold`. -/
theorem l0Row_holds {C : CallRel} {z : ℕ} (hz : z < 32) {rets : List E}
    (h : Stmt.HoldsList C rd σ (l0RowT z) False (fun rs ↦ rs = rets)) :
    ∃ d0 d1 v, rets = [d0, d1] ∧ LoadHolds rd (σ (.n 1)) qFold v ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z l0B σ) d0 d1 v := by
  unfold l0RowT at h
  rw [holdsList_append, holdsList_atoms (l0RowA_atoms z)] at h
  obtain ⟨hA, hT⟩ := h
  simp only [l0RowE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hT
  obtain ⟨c0, c1, rfl⟩ := hT
  obtain ⟨hst, hok⟩ := l0RowA_sound hz hA
  refine ⟨_, _, _, rfl, hst, ?_⟩
  rw [c0, c1]
  exact hok

/-- **`level0_rows`' body** at `z` zero lanes: it returns each row's leaf digest, the row's fold
at its query's cell `qFold`. -/
theorem l0Rows_holds {C : CallRel} {z : ℕ} (hz : z < 32) {rets : List E}
    (h : Stmt.HoldsList C rd σ (l0RowsT z) False (fun rs ↦ rs = rets)) :
    ∃ a0 a1 b0 b1 v0 v1, rets = [a0, a1, b0, b1] ∧
      LoadHolds rd (σ (.n 1)) qFold v0 ∧ LoadHolds rd (σ (.n 2)) qFold v1 ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z l0B0 σ) a0 a1 v0 ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z (l0B1 z) σ) b0 b1 v1 := by
  unfold l0RowsT at h
  rw [holdsList_append, holdsList_atoms (l0RowsA_atoms z)] at h
  obtain ⟨hA, hT⟩ := h
  simp only [l0RowsE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hT
  obtain ⟨c0, c1, c2, c3, rfl⟩ := hT
  obtain ⟨hs0, hs1, hok0, hok1⟩ := l0RowsA_sound hz hA
  refine ⟨_, _, _, _, _, _, rfl, hs0, hs1, ?_, ?_⟩
  · rw [c0, c1]; exact hok0
  · rw [c2, c3]; exact hok1

/-! ## A call -/

/-- **The functions of `P` at `z` zero lanes**: entry `z` of `row` finds `level0_row`'s
specialization and entry `z` of `rows` `level0_rows`', with the templates' parameters and
bodies. Off the lists an entry reads `1`, `main`'s index, so every entry is a function's. -/
def L0FnsP (P : Program) (row rows : List FnId) (z : ℕ) : Prop :=
  ∃ fr frs : Fn, P.find? (row.getD z 1) = some fr ∧ fr.params = l0RowParams ∧
    fr.body = l0RowT z ∧
    P.find? (rows.getD z 1) = some frs ∧ frs.params = l0RowsParams ∧ frs.body = l0RowsT z

/-- **The level-0 rows' functions of `P`**: `row` and `rows` list `level0_row`'s and
`level0_rows`' `l0Zeros` specializations, each found with its template. -/
structure L0All (P : Program) (row rows : List FnId) : Prop where
  row_len : row.length = l0Zeros
  rows_len : rows.length = l0Zeros
  fns : ∀ z < l0Zeros, L0FnsP P row rows z

/-- **A call of `level0_row`'s specialization at `z`**: under a call relation unfolding at `V`, on
`[eqw, query]` returning `[d0, d1]` it stores the row's fold `v` at the query's cell `qFold`, with
`L0RowOk` of the row in the callee's frame. -/
theorem l0Row_call {P : Program} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V)
    {row rows : List FnId} {z : ℕ} (hz : z < 32) (hfn : L0FnsP P row rows z) {eqw query d0 d1 : E}
    (h : C (row.getD z 1) [eqw, query] [d0, d1]) :
    ∃ v, LoadHolds rd query qFold v ∧
      L0RowOk rd z eqw (l0Row z l0B (V (row.getD z 1) [eqw, query] [d0, d1])) d0 d1 v := by
  obtain ⟨fr, -, hfr, hpr, hbr, -⟩ := hfn
  obtain ⟨fn, hfn', hp, hb⟩ := hU _ _ _ h
  rw [hfr] at hfn'
  cases hfn'
  rw [hbr] at hb
  rw [hpr] at hp
  obtain ⟨e0, e1, v, he, hv, hok⟩ := l0Row_holds hz hb
  simp only [l0RowParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp he
  obtain ⟨rfl, rfl⟩ := he
  rw [hp.2] at hv
  rw [hp.1] at hok
  exact ⟨v, hv, hok⟩

/-- **A call of `level0_rows`' specialization at `z`**: under a call relation unfolding at `V`, on
`[eqw, qa, qb]` it stores each row's fold at its query's cell `qFold`, with `L0RowOk` of each row
in the callee's frame. -/
theorem l0Rows_call {P : Program} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V)
    {row rows : List FnId} {z : ℕ} (hz : z < 32) (hfn : L0FnsP P row rows z)
    {eqw qa qb a0 a1 b0 b1 : E} (h : C (rows.getD z 1) [eqw, qa, qb] [a0, a1, b0, b1]) :
    ∃ v0 v1, LoadHolds rd qa qFold v0 ∧ LoadHolds rd qb qFold v1 ∧
      L0RowOk rd z eqw
        (l0Row z l0B0 (V (rows.getD z 1) [eqw, qa, qb] [a0, a1, b0, b1])) a0 a1 v0 ∧
      L0RowOk rd z eqw
        (l0Row z (l0B1 z) (V (rows.getD z 1) [eqw, qa, qb] [a0, a1, b0, b1])) b0 b1 v1 := by
  obtain ⟨-, frs, -, -, -, hfr, hpr, hbr⟩ := hfn
  obtain ⟨fn, hfn', hp, hb⟩ := hU _ _ _ h
  rw [hfr] at hfn'
  cases hfn'
  rw [hbr] at hb
  rw [hpr] at hp
  obtain ⟨e0, e1, e2, e3, v0, v1, he, hv0, hv1, hok0, hok1⟩ := l0Rows_holds hz hb
  simp only [l0RowsParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  rw [hp.2.1] at hv0
  rw [hp.2.2] at hv1
  rw [hp.1] at hok0 hok1
  exact ⟨v0, v1, hv0, hv1, hok0, hok1⟩

end
end LeanVM.Guest.B1
