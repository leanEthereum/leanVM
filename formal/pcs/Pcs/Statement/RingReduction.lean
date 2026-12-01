/-
  Pcs.Statement.RingReduction

  Ring switching as a claim reduction: from 64 bit-slice claims on a column of words to one
  weighted claim on the column, its relations, its honest script, and what it is to be sound and
  complete.
-/

module

public import Pcs.Statement.RingSwitch
public import Iop.Statement.Interface.ClaimReduction

/-!
# Ring switching as a claim reduction

The oracle is a column `col : ℕ → K` of words on `n + 6` variables (its first `2^(n + 6)` words). The statement is a point and 64 slice claims `(point, sv)`: slice `i` of the column, extended at `point`, is `sv[i]` (`bitSliceExt`, `RingSlicesHold`). The reduced statement is a target and a weight `(target, W)`: the column paired with the weight's values on the cube is the target (`RingClaimHolds`). The program is the verifier's `ringSwitch point sv` (`ringReduction`).

* `RingSwitchSound`: for every number of variables `n + 6` and follower allowance `τ`, ring switching is sound in every history (`Ctx := True`) from the slice claims to the weighted claim, with no error on its first round (the round before its proof of work) and `2^-13 · (2/|E| + τ)` on the round after it: the sixteen challenges of the map and the follower's first challenges (the stacked opening's batching challenge) are one group under the 13-bit grind. Slice claims of another length than 64 are not refuted (the program reads 64; the input relation holds of them).
* `RingSwitchComplete`: for every `n`, the honest script (`ringScript`: the grind, then the sixteen challenges) makes the program return a claim that holds wherever the slice claims are 64 and hold.
-/

@[expose] public section

namespace Pcs

open LeanVM.Parameters Pcs.Parameters Iop Iop.EndToEnd Pcs.Verifier
open Iop.Prover

/-- Bit slice `i` of a column of words on `n + 6` variables, extended at `point`:
`Σ_u eq(point, u) · bit_i(col u)` over the `2^(n + 6)` cube points. -/
def bitSliceExt (n : ℕ) (col : ℕ → K) (point : List E) (i : ℕ) : E :=
  ∑ u ∈ Finset.range (2 ^ (n + 6)),
    eqEval point (boolPoint (n + 6) u) * if (col u).toBitVec.getLsbD i then 1 else 0

/-- **The slice claims hold**: they are 64, and claim `i` is slice `i` of the column extended at
the point. -/
def RingSlicesHold (n : ℕ) : ClaimRel (ℕ → K) (List E × List E) := fun x col ↦
  x.2.length = 64 ∧ ∀ i < 64, x.2.getD i 0 = bitSliceExt n col x.1 i

/-- **The weighted claim holds**: the column paired with the weight's values on the cube is the
target. -/
def RingClaimHolds (n : ℕ) : ClaimRel (ℕ → K) (E × (List E → E)) := fun y col ↦
  ∑ u ∈ Finset.range (2 ^ (n + 6)), y.2 (boolPoint (n + 6) u) * ofK (col u) = y.1

/-- **Ring switching as a claim reduction**: the verifier's `ringSwitch` on the point and the
slice claims. -/
def ringReduction : ClaimReduction (List E × List E) (E × (List E → E)) where
  prog x := ringSwitch x.1 x.2
  scalarOnly x := by
    have hs : ∀ m, ScalarOnly (VerifierProgram.sampleChallenges m) := by
      intro m
      induction m with
      | zero => exact .ret _
      | succ m ih => exact .sample fun _ ↦ ih.bind fun _ ↦ .ret _
    have hg : ∀ b, ScalarOnly (VerifierProgram.grindProofOfWork b) := fun b ↦ by
      unfold VerifierProgram.grindProofOfWork
      split
      · exact .ret _
      · exact .grind _ (.ret _)
    show ScalarOnly (ringSwitch x.1 x.2)
    unfold ringSwitch
    exact (hg _).bind fun _ ↦ (hs _).bind fun _ ↦ .ret _

/-- **The honest script of ring switching**: the grind, then the map's sixteen challenges. -/
def ringScript (_ : List E × List E) (_ : ℕ → K) : Script Unit :=
  (Script.grindBits Whir.batchGrindingBits).bind fun _ ↦
    (Script.sampleN (2 * ringMapWidth)).bind fun _ ↦ .ret ()

/-- **Ring switching is sound**: for every column size and follower allowance `τ`, in every
history, from the slice claims (when they are 64) to the weighted claim, with error `0` on the
first round and `2^-13 · (2/|E| + τ)` on the round after the grind. -/
def RingSwitchSound : Prop :=
  ∀ (n : ℕ) (τ : ENNReal), ringReduction.Sound (fun _ ↦ True)
    (fun x col ↦ x.2.length = 64 → RingSlicesHold n x col) (RingClaimHolds n) 0
    ((2 : ENNReal)⁻¹ ^ Whir.batchGrindingBits * (2 / Fintype.card E + τ)) τ

/-- **Ring switching is complete**: for every column size, the honest script makes the program
return a weighted claim that holds wherever the slice claims hold. -/
def RingSwitchComplete : Prop :=
  ∀ n : ℕ, ringReduction.Complete (RingSlicesHold n) (RingClaimHolds n) ringScript

end Pcs

end
