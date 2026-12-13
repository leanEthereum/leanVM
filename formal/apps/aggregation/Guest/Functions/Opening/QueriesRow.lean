/-
  Guest.Functions.Opening.QueriesRow

  A deeper position's row and its fold at the point.
-/

module

public import Guest.Functions.Opening.Interface
public import Guest.Functions.Common.Atoms
public import Guest.Functions.Opening.FoldAlg

/-!
# A deeper position's row and fold (`opening_query`)

* `oqRow s b σ` is a deeper level's row's `K` words: both limbs of each cell, `extRow`'s
  inverse.
* `oqFold_sound`: a deeper position's fold's value is `foldRowE` of the cells at the point, the
  rounds read at `coefs` (`FoldAlg.guestFold_value`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Pcs.Verifier Common.Parameters

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## Atoms -/

theorem oqRowT_atoms (b I : ℕ) : AllAtoms (oqRowT b I) := allAtoms_cons allAtoms_nil

theorem oqRoundT_atoms (s : Oq) (coefs x : V) (b F j : ℕ) : AllAtoms (oqRoundT s coefs x b F j) := by
  unfold oqRoundT
  refine allAtoms_append ?_ (allAtoms_map_flatten fun _ _ =>
    allAtoms_cons (allAtoms_cons allAtoms_nil))
  repeat' apply allAtoms_cons
  exact allAtoms_nil

theorem oqFoldT_atoms (s : Oq) (coefs x : V) (b F : ℕ) : AllAtoms (oqFoldT s coefs x b F) :=
  allAtoms_map_flatten fun _ _ => oqRoundT_atoms _ _ _ _ _ _

/-! ## The row and the packs -/

/-- A deeper level's row's `K` words: both limbs of each cell. -/
def oqRow (s : Oq) (b : ℕ) (σ : Val) : List K :=
  (List.range s.I).flatMap fun j ↦ [(σ (.n (b + j))).limb 0, (σ (.n (b + j))).limb 1]

/-- The row's cells, as hinted. -/
def oqCells (s : Oq) (b : ℕ) (σ : Val) : List E := (List.range s.I).map fun j ↦ σ (.n (b + j))

/-! ## The fold -/

theorem mem_oqFoldT_round {s : Oq} {coefs x : V} {b F j : ℕ} (hj : j < s.folds) {a : Atom}
    (h : Stmt.atom a ∈ oqRoundT s coefs x b F j) : Stmt.atom a ∈ oqFoldT s coefs x b F :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, h⟩

theorem mem_oqRoundT_head {s : Oq} {coefs x : V} {b F j : ℕ} {a : Atom}
    (h : Stmt.atom a ∈ [Stmt.atom (.load (.n (oqRK s F j)) coefs (2 * j)),
      .atom (.load (.n (oqRK s F j + 1)) coefs (2 * j + 1)),
      .atom (.mul (.n (oqRK s F j + 2)) (.n (oqRK s F j + 1)) x),
      .atom (.add (.n (oqRK s F j + 3)) (.n (oqRK s F j)) (.n (oqRK s F j + 2)))]) :
    Stmt.atom a ∈ oqRoundT s coefs x b F j := by
  unfold oqRoundT
  exact List.mem_append_left _ h

theorem mem_oqRoundT_out {s : Oq} {coefs x : V} {b F j m : ℕ} (hm : m < 2 ^ (s.folds - 1 - j))
    {a : Atom} (h : Stmt.atom a ∈ [Stmt.atom (.mul (.n (oqRO s F j + 2 * m)) (.n (oqRK s F j + 3))
        (.n (oqLoHi s b F j m).1)),
      .atom (.add (.n (oqRO s F j + 2 * m + 1)) (.n (oqLoHi s b F j m).2) (.n (oqRO s F j + 2 * m)))]) :
    Stmt.atom a ∈ oqRoundT s coefs x b F j := by
  unfold oqRoundT
  exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, h⟩)

/-- The rounds a fold reads: round `j`'s `α, β` at its values `K, K + 1`. -/
def oqRounds (s : Oq) (F : ℕ) (σ : Val) : List FoldRound :=
  (List.range s.folds).map fun j ↦ ⟨σ (.n (oqRK s F j)), σ (.n (oqRK s F j + 1))⟩

theorem oqRounds_getD {s : Oq} {F : ℕ} {σ : Val} {j : ℕ} (hj : j < s.folds) :
    (oqRounds s F σ).getD j ⟨0, 0⟩ = ⟨σ (.n (oqRK s F j)), σ (.n (oqRK s F j + 1))⟩ := by
  simp [oqRounds, List.getD_eq_getElem?_getD, hj]

/-- **The fold** (`opening_query`'s rounds): its value is `foldRowE` of the cells at the point,
the rounds read at `coefs`. -/
theorem oqFold_sound {s : Oq} (hf : 1 ≤ s.folds) {coefs x : V} {b F : ℕ}
    (hA : ∀ a, Stmt.atom a ∈ oqFoldT s coefs x b F → a.Holds rd σ) :
    RoundsAt rd (σ coefs) (oqRounds s F σ) ∧
      σ (.n (oqVal s F)) = foldRowE (oqCells s b σ) (σ x) (oqRounds s F σ) := by
  have hR : ∀ j < s.folds, ∀ a, Stmt.atom a ∈ oqRoundT s coefs x b F j → a.Holds rd σ :=
    fun j hj a h ↦ hA a (mem_oqFoldT_round hj h)
  -- each round's head
  have head : ∀ j < s.folds,
      LoadHolds rd (σ coefs) (2 * j) (σ (.n (oqRK s F j))) ∧
      LoadHolds rd (σ coefs) (2 * j + 1) (σ (.n (oqRK s F j + 1))) ∧
      σ (.n (oqRK s F j + 3)) = σ (.n (oqRK s F j)) + σ (.n (oqRK s F j + 1)) * σ x := by
    intro j hj
    have g : ∀ a, Stmt.atom a ∈ _ → a.Holds rd σ := fun a h ↦ hR j hj a (mem_oqRoundT_head h)
    have l0 := g _ (List.mem_cons_self ..)
    have l1 := g _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have m2 := g _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have a3 := g _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))
    simp only [Atom.Holds] at l0 l1 m2 a3
    exact ⟨l0, l1, by rw [a3, m2]⟩
  have hlen : (oqRounds s F σ).length = s.folds := by simp [oqRounds]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [hlen] at hj
    rw [oqRounds_getD hj]
    exact ⟨(head j hj).1, (head j hj).2.1⟩
  · have hI : s.I = 2 ^ s.folds := rfl
    refine guestFold_value hlen hf (by simp [oqCells, hI])
      (acc := fun j m ↦ σ (.n (oqAcc s F j m))) (ts := fun j ↦ σ (.n (oqRK s F j + 3)))
      (fun j hj ↦ by rw [oqRounds_getD hj]; exact (head j hj).2.2)
      (fun m hm ↦ ?_) (fun j hj m hm ↦ ?_)
    · have hm' : m < 2 ^ (s.folds - 1 - 0) := by simpa using hm
      have hmul := hR 0 (by omega) _ (mem_oqRoundT_out hm' (List.mem_cons_self ..))
      have hadd := hR 0 (by omega) _ (mem_oqRoundT_out hm' (List.mem_cons_of_mem _
        (List.mem_cons_self ..)))
      simp only [Atom.Holds] at hmul hadd
      simp only [oqAcc]
      rw [hadd, hmul]
      have h2m : 2 * m + 1 < s.I := by
        have : 2 ^ s.folds = 2 * 2 ^ (s.folds - 1) := by rw [← pow_succ']; congr 1; omega
        rw [hI]; omega
      unfold oqLoHi oqCells
      simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        show 2 * m < s.I by omega, h2m, Option.map_some, Option.getD_some, ← Nat.add_assoc]
    · have e : s.folds - 2 - j = s.folds - 1 - (j + 1) := by omega
      have hm' : m < 2 ^ (s.folds - 1 - (j + 1)) := by rw [← e]; exact hm
      have hmul := hR (j + 1) hj _ (mem_oqRoundT_out hm' (List.mem_cons_self ..))
      have hadd := hR (j + 1) hj _ (mem_oqRoundT_out hm' (List.mem_cons_of_mem _
        (List.mem_cons_self ..)))
      simp only [Atom.Holds] at hmul hadd
      simp only [oqAcc]
      rw [hadd, hmul]
      simp only [oqLoHi, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, oqAcc]

end
end LeanVM.Guest.Functions
