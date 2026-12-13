/-
  Guest.Functions.Whir.Round

  The function level for `opening_round`: one fold round of the stacked WHIR opening.
-/

module

import Guest.Functions.Common.Run
public import Guest.Functions.Common.Sponge
import Mathlib.Tactic.Ring

/-!
# `opening_round` (`lean_ethereum.py`, G below)

One fold round of CWYZ26's affine combiner (`foldRound`, `Spec/Pcs/Whir.lean`): the
four scalars `u0, w, c0, c1`, a grind and `α`, then `β`; `α` stored for the point and, with
`β`, for the queries' row folds, and the claim folded at `α`.

* `MeaningOpeningRound`: what a round establishes, over the carried sponge (`rdS2`, `rdG2`,
  `Fs.squeeze`) from its state, on its words as the guest's function took them before it was
  inlined, the sponge after it held as a predicate says;
* `osRoundCore_mean` (`RoundSound.lean`): the round inline in `open_stacked` gives the meaning,
  on a memory image whose `tabs` holds the bit windows;
* `opening_round_run`: the meaning runs `foldRound st` for every `st` with that claim.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest
  LeanVM.Guest.Functions Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
  Pcs.Verifier Common.Parameters Common.Transcript
open Common

@[expose] public section

/-! ## The meaning -/

/-- The sponge before the grind: the four scalars waiting on the state `S`. -/
def rdS2 (S : KeccakState) (m : List E) : Fs := (⟨S, []⟩ : Fs).absorbAll m dsObserve

/-- `α` and the sponge after it. -/
def rdG2 (S : KeccakState) (m : List E) (n2 : E) : E × Fs :=
  (rdS2 S m).grindSqueeze Pcs.Parameters.Whir.foldGrindingBits n2

/-- The fold round's claim: `u0 + β c0 + α (u0 + claim + α w + β (c0 + c1))`. -/
def roundClaim (claim alpha beta u0 w c0 c1 : E) : E :=
  u0 + beta * c0 + alpha * (u0 + claim + alpha * w + beta * (c0 + c1))

/-- **`opening_round(sp, cursor, claim, tabs, alphas, coefs)`** inline, from the sponge's state
`S`: the five stream words at the cursor `u0, w, c0, c1, n2`; with nothing waiting, the four
scalars are absorbed, the grind passes and draws `α`, then `β` is squeezed; `α` is stored at
`alphas`, `α, β` at `coefs`; the sponge after `β` is `Out`'s (where it is held), and the round
leaves the cursor five words on and the folded claim. -/
def MeaningOpeningRound (rd : Reader) (S : KeccakState) (Out : KeccakState → Prop) :
    List E → List E → Prop
  | [cur, claim, _, gp, cp], rets =>
    ∃ u0 w c0 c1 n2 : E, ReadsAt rd cur [u0, w, c0, c1, n2] ∧
      let m := [u0, w, c0, c1]
      let ga := rdG2 S m n2
      let gb := ga.2.squeeze
      (rdS2 S m).GrindOk Pcs.Parameters.Whir.foldGrindingBits n2 ∧
        LoadHolds rd gp 0 ga.1 ∧ LoadHolds rd cp 0 ga.1 ∧ LoadHolds rd cp 1 gb.1 ∧
        Out gb.2.state ∧ rets = [cur * gen ^ 5, roundClaim claim ga.1 gb.1 u0 w c0 c1]
  | _, _ => False

/-! ## Soundness -/

variable {rd : Reader} {σ : Val}

/-- Four scalars absorbed from an empty queue: all four waiting. -/
theorem absorbAll_four (S : KeccakState) (a b c d : E) (t : ℕ) :
    (⟨S, []⟩ : Fs).absorbAll [a, b, c, d] t = ⟨S, [(a, t), (b, t), (c, t), (d, t)]⟩ := by
  simp [Fs.absorbAll, Fs.absorb, rateScalars]

/-! ## The run -/

/-- **`opening_round`'s meaning runs the Spec's `foldRound`**: from the carried state `S` with
nothing waiting, the five words read, the grind passing, `foldRound st` returns the state with the
claim folded at `α` and `α` appended, and the round's `α, β`; the sponge left is the one after
`β`. -/
theorem opening_round_run (st : WhirState) (S : KeccakState) (u0 w c0 c1 n2 : E)
    (h2 : (rdS2 S [u0, w, c0, c1]).GrindOk Pcs.Parameters.Whir.foldGrindingBits n2) :
    RunsTo (foldRound st) ⟨S, []⟩ [u0, w, c0, c1, n2]
      ({ st with
          claim := roundClaim st.claim (rdG2 S [u0, w, c0, c1] n2).1
            (rdG2 S [u0, w, c0, c1] n2).2.squeeze.1 u0 w c0 c1,
          alphas := st.alphas ++ [(rdG2 S [u0, w, c0, c1] n2).1] },
        ⟨(rdG2 S [u0, w, c0, c1] n2).1, (rdG2 S [u0, w, c0, c1] n2).2.squeeze.1⟩)
      (rdG2 S [u0, w, c0, c1] n2).2.squeeze.2 := by
  have hb : Pcs.Parameters.Whir.foldGrindingBits ≠ 0 := by decide
  have g2 := runsToG_grind hb (rdS2 S [u0, w, c0, c1]) n2 (h2.resolve_left hb)
  have e2 : rdG2 S [u0, w, c0, c1] n2 =
      (challengeOf ((rdS2 S [u0, w, c0, c1]).nonceState n2),
        ⟨(rdS2 S [u0, w, c0, c1]).nonceState n2, []⟩) := Fs.grindSqueeze_pos _ hb _
  have es : rdS2 S [u0, w, c0, c1] =
      ((((⟨S, []⟩ : Fs).absorb u0 dsObserve).absorb w dsObserve).absorb c0 dsObserve).absorb
        c1 dsObserve := rfl
  rw [e2]
  rw [es] at g2 ⊢
  have r := (runsTo_readE _ u0).bind (f := fun u0 => do
      let w ← VerifierProgram.readScalar
      let c0 ← VerifierProgram.readScalar
      let c1 ← VerifierProgram.readScalar
      VerifierProgram.grindProofOfWork Pcs.Parameters.Whir.foldGrindingBits
      let alpha ← VerifierProgram.sampleChallenge
      let beta ← VerifierProgram.sampleChallenge
      let claim := u0 + alpha * (u0 + st.claim) + alpha * alpha * w + beta * c0 +
        alpha * beta * (c0 + c1)
      return ({ st with claim := claim, alphas := st.alphas ++ [alpha] },
        (⟨alpha, beta⟩ : FoldRound)))
    ((runsTo_readE _ w).bind ((runsTo_readE _ c0).bind ((runsTo_readE _ c1).bind
      (g2.bindFrom ((runsFromG_sample _ _).bind ((runsTo_sampleE _).bind
        (runsTo_ret _ _)))))))
  refine RunsTo.of_eq r rfl rfl ?_ rfl
  simp only [Fs.squeeze, roundClaim]
  congr 2
  ring

end
end LeanVM.Guest.Functions.Whir
