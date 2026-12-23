/-
  LeanVM.Guest.B1.Fs.PlainRoundP

  B1 for `plain_round`: one round of a plain degree-two sumcheck, its meaning and the Spec run it
  is (`PlainRound.lean`: its core IR computes it).
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Fs.Templates
import Mathlib.Tactic.Ring

/-!
# `plain_round`

`plain_round(fs0, cursor, claim)` (`guests/lean_ethereum.py`) reads `c0`, `c2` at the cursor,
absorbs them (`fs_next`), and squeezes `r`; `h(0) + h(1) = claim` fixes the linear coefficient,
so it returns a pointer to the next sponge, the cursor two words on, `h(r) = c0 + r (claim +
(1 + r) c2)` and `r`. That is one round of `sumcheck _ 3` (`plain_eval`). The WHIR levels' fold
rounds, their closing rounds and `verify_tables`' bytecode rounds call it.

Its body: the two stream words read and packed (`fsNextT`), the five loads through `fs0`, the pad
run, the permutation, the challenge (`challengeT`), the outputs. `vc` computes its condition, which
the meaning is rewritten to.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`plain_round(fs0, cursor, claim)`**: the two stream words `c0`, `c2` at the cursor absorbed
on the sponge of the five words loaded through `fs0`, the challenge `r` squeezed; it returns a
pointer to the squeeze's state, the cursor two words on, `c0 + r (claim + (1 + r) c2)` and `r`. -/
def MeaningPlainRound (rd : Reader) : List E → List E → Prop
  | [fs0, cur, claim], rets =>
      ∃ c0 c2 : E, ReadsAt rd cur [c0, c2] ∧ ∃ ws, CapAt rd fs0 ws ∧
        let s := ((Fs.ofWords ws).absorbAll [c0, c2] dsObserve).squeeze
        ∃ p, StateAt rd p s.2.state ∧ rets = [p, cur * gen ^ 2, c0 + s.1 * (claim + (1 + s.1) * c2), s.1]
  | _, _ => False

/-- `plain_round`'s function in `P` is its meaning. -/
def plain_round_SpecP (P : Program) : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    P.Rel rd fn_idx% «plain_round» args rets ↔ MeaningPlainRound rd args rets

/-- **`plain_round` through a pointer naming `S`**: the two words absorbed on `⟨S, []⟩` and the
challenge squeezed; the returned pointer is a run of the state after it. -/
theorem MeaningPlainRound.sound {rd : Reader} {fs0 cur claim : E} {rets : List E}
    {S : KeccakState} (h : MeaningPlainRound rd [fs0, cur, claim] rets)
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
theorem plain_eval (c0 c2 claim r : E) :
    c0 + r * (claim + (1 + r) * c2) = polyEval [c0, claim + sumE [c2], c2] r := by
  simp only [polyEval, List.foldr, sumE, List.foldl, zero_add, zero_mul]
  ring

theorem word_four : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by native_decide)

end
end LeanVM.Guest.B1
