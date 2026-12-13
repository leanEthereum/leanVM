/-
  Guest.Functions.FiatShamir.TailRoundP

  The function level for `opening_tail_round`: one round of a degree-two closing sumcheck, its meaning and the
  Spec run it is (`TailRound.lean`: its core IR computes it).
-/

module

public import Guest.Data.NameStrings
public import Guest.Functions.FiatShamir.Templates
import Mathlib.Tactic.Ring

/-!
# `opening_tail_round`

`opening_tail_round(fs0, cursor, claim, tabs)` (`guests/lean_ethereum.py`) reads
`c0`, `c2` at the cursor, absorbs them, and squeezes `r` after the round's grind
(`ROUND2_GRIND_BITS`, zero bits as deployed: a plain squeeze); `h(0) + h(1) = claim` fixes
the linear coefficient, so it returns a pointer to the next sponge, the cursor two words on,
`h(r) = c0 + r (claim + (1 + r) c2)` and `r`. That is one plain round of `sumcheck _ 3`
(`opening_tail_round_sound`).

Its body: the two stream words read and absorbed, the pad run, the permutation (the challenge its
first cell), the outputs. `vc` computes its condition, which the meaning is rewritten to.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open Common

@[expose] public section

/-- **`opening_tail_round(fs0, cursor, claim, tabs)`**: the two stream words `c0`, `c2` at the
cursor absorbed on the sponge of the five words loaded through `fs0`, the challenge `r` squeezed;
it returns a pointer to the squeeze's state, the cursor two words on, `c0 + r (claim + (1 + r)
c2)` and `r`. -/
def MeaningOpeningTailRound (rd : Reader) : List E → List E → Prop
  | [fs0, cur, claim, _], rets =>
      ∃ c0 c2 : E, ReadsAt rd cur [c0, c2] ∧ ∃ ws, CapAt rd fs0 ws ∧
        let s := ((Fs.ofWords ws).absorbAll [c0, c2] dsObserve).squeeze
        ∃ p, StateAt rd p s.2.state ∧ rets = [p, cur * gen ^ 2, c0 + s.1 * (claim + (1 + s.1) * c2), s.1]
  | _, _ => False

/-- `opening_tail_round`'s function in `P` is its meaning. -/
def opening_tail_round_SpecP (P : Program) : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    P.Rel rd fn_idx% «opening_tail_round» args rets ↔ MeaningOpeningTailRound rd args rets

/-- **`opening_tail_round` through a pointer naming `S`**: the two words absorbed on `⟨S, []⟩` and
the challenge squeezed; the returned pointer is a run of the state after it. -/
theorem MeaningOpeningTailRound.sound {rd : Reader} {fs0 cur claim tabs : E} {rets : List E}
    {S : KeccakState} (h : MeaningOpeningTailRound rd [fs0, cur, claim, tabs] rets)
    (ht : PtrOf rd fs0 S) :
    ∃ c0 c2 : E, ReadsAt rd cur [c0, c2] ∧
      let s := (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve
      ∃ p, StateAt rd p s.squeeze.2.state ∧ s.squeeze.2.pend = [] ∧
        rets = [p, cur * gen ^ 2, c0 + s.squeeze.1 * (claim + (1 + s.squeeze.1) * c2),
          s.squeeze.1] := by
  obtain ⟨c0, c2, hr, ws, hw, p, hp, rfl⟩ := h
  rw [hw.eq_capOf ht, ((sim_ofWords S).absorbAll [c0, c2] dsObserve).squeeze] at hp ⊢
  exact ⟨c0, c2, hr, p, hp, rfl, rfl⟩

/-- The round's polynomial at `r`, in the guest's form. -/
theorem tail_eval (c0 c2 claim r : E) :
    c0 + r * (claim + (1 + r) * c2) = polyEval [c0, claim + sumE [c2], c2] r := by
  simp only [polyEval, List.foldr, sumE, List.foldl, zero_add, zero_mul]
  ring

theorem word_four : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by decide)

end
end LeanVM.Guest.Functions
