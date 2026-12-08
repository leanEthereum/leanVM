/-
  LeanVM.Guest.B1.KeccakGkr.VkCCK.Steps

  Where `verify_keccak`'s steps start, and what the kernel checks of its first record and steps.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.StoreFacts
public import LeanVM.Guest.B1.KeccakGkr.VkCSpec
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.KeccakGkr.EqTreeC
public import LeanVM.Guest.B1.KeccakGkr.LoadsC

/-!
# The steps' positions, and the kernel's checks

`vkStepB s`: where step `s` starts (the first step at `iota@1~0`, a later one at `stepLEnd` of the step
before). For a later step, `vkStepC s` and `vkStepO s` are the values its claim and next claim are
`KC_SIZE` words past (`stepLT`), so `vkStepsT` is the steps' blocks in order (`vkStepsT_eq`).

What the kernel checks: the loads of the first record (`vkFirstT`) that are not stores
(`vkFirst_ker`), and of each step's `ι` term (`vkSteps_ker`), with the steps' values in order.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1

@[expose] public section

/-- Where step `s` starts. -/
def vkStepB : ℕ → ℕ
  | 0 => val% «verify_keccak» "iota@1~0"
  | 1 => val% «verify_keccak» "claim_flips@1"
  | s + 2 => stepLEnd (s + 1) (vkStepB (s + 1))

/-- The value a later step's next claim is `KC_SIZE` words past. -/
def vkStepO : ℕ → ℕ
  | 0 => 0
  | 1 => iota0V (val% «verify_keccak» "iota@1~0") + 2
  | s + 2 => iotaLV (s + 1) (vkStepB (s + 1)) + 4

/-- The value a later step's claim is `KC_SIZE` words past. -/
def vkStepC : ℕ → ℕ
  | 0 => 0
  | 1 => val% «verify_keccak» "claims"
  | s + 2 => vkStepO (s + 1)

/-- The later steps from `s ≥ 1`, block by block. -/
theorem stepsLT_eq : ∀ (k s : ℕ), 1 ≤ s →
    stepsLT k s (vkStepB s) (vkStepC s) (vkStepO s) =
      (List.range k).flatMap fun j ↦ stepLT (s + j) (vkStepB (s + j)) (vkStepC (s + j)) (vkStepO (s + j))
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | k + 1, s + 1, _ => by
    rw [stepsLT, List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero]
    congr 1
    rw [show stepLEnd (s + 1) (vkStepB (s + 1)) = vkStepB (s + 1 + 1) from rfl,
      show vkStepO (s + 1) = vkStepC (s + 1 + 1) from rfl,
      show iotaLV (s + 1) (vkStepB (s + 1)) + 4 = vkStepO (s + 1 + 1) from rfl,
      stepsLT_eq k (s + 1 + 1) (by omega), List.flatMap_map]
    congr 1
    funext j
    rw [show s + 1 + 1 + j = s + 1 + (j + 1) by omega]

/-- **The steps**: the first, then the twenty-three others' blocks. -/
theorem vkStepsT_eq : vkStepsT = step0T (vkStepB 0) ++
    (List.range 23).flatMap fun j ↦ stepLT (1 + j) (vkStepB (1 + j)) (vkStepC (1 + j)) (vkStepO (1 + j)) := by
  rw [vkStepsT, ← stepsLT_eq 23 1 le_rfl]
  rfl

/-- The first record's dot product: the word table's first words and the output words. -/
abbrev vkFirstPD : List Stmt :=
  pairsDotT (.n (val% «verify_keccak» "word_tree")) (.n (val% «verify_keccak» "output_words"))
    (consecOffs 62 0 34) (val% «verify_keccak» "output@1~0")

/-- The pointers the first record's dot product reads through, and their ranges. -/
def vkFirstPs : List (V × ℕ × ℕ) :=
  [(.n (val% «verify_keccak» "word_tree"), 62, 126), (.n (val% «verify_keccak» "output_words"), 0, 34)]

/-- The pointer the first step's `ι` term reads through, and its range: the word table. -/
def vkStep0Ps : List (V × ℕ × ℕ) := [(.n (val% «verify_keccak» "word_tree"), 62, 126)]

/-- The loads of the first record that read memory: the points and the trees' earlier levels, the
instance weights copied, the word table and the output words of the dot product. -/
def vkFirstReads : List Atom :=
  eqtreeReads (.n (val% «verify_keccak» "chi")) (.n (val% «verify_keccak» "mu_tree")) 0
      (val% «verify_keccak» "mu_tree" + 1) 4 ++
    (List.range 16).map (fun i ↦ .load (.n (eqtreeS (val% «verify_keccak» "mu_tree" + 1) 4 + i))
      (.n (val% «verify_keccak» "mu_tree")) (14 + i)) ++
    eqtreeReads (.n (val% «verify_keccak» "r_word")) (.n (val% «verify_keccak» "word_tree")) 0
      (val% «verify_keccak» "word_tree" + 1) 6 ++
    resid (atomsL vkFirstPD)

/-- **The first record's reads are no stores**, and its dot product reads through `vkFirstPs`. -/
theorem vkFirst_ker : noneIn vkFirstReads vkSt = true ∧ vkFirstPD.all isAtom = true ∧
    (resid (atomsL vkFirstPD)).all (ldR vkFirstPs) = true ∧ noneIn (resid (atomsL vkFirstPD)) vkSt = true := by
  decide +kernel

/-- **The steps' `ι` terms read no stores**, the first through the word table, and a later step's
claim values come before it. -/
theorem vkSteps_ker :
    (constDotT (.n (val% «verify_keccak» "word_tree")) iota0Terms (vkStepB 0)).all isAtom = true ∧
      (resid (atomsL (constDotT (.n (val% «verify_keccak» "word_tree")) iota0Terms (vkStepB 0)))).all
        (ldR vkStep0Ps) = true ∧
      noneIn (resid (atomsL (constDotT (.n (val% «verify_keccak» "word_tree")) iota0Terms (vkStepB 0))))
        vkSt = true ∧
      val% «verify_keccak» "claims" < vkStepB 0 ∧
      ∀ s < 24, 1 ≤ s → noneIn (atomsL (iotaLT s (vkStepB s))) vkSt = true ∧
        vkStepC s < vkStepB s ∧ vkStepO s < vkStepB s := by
  decide +kernel

end
end LeanVM.Guest.B1.VerifySub
