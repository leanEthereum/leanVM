/-
  LeanVM.Guest.B1.Fs.TailRoundP

  B1 for `opening_tail_round`: one round of a degree-two closing sumcheck, its meaning, the Spec
  run it is, and the proof that it computes it in every program that finds it. No guest data but
  its core module.
-/

module

public import LeanVM.Guest.CoreFind
import LeanVM.Guest.B1.Common.Vc
public import LeanVM.Guest.Pack.P13.Core
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.Vc
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# `opening_tail_round`

`opening_tail_round(fs0, cursor, claim, tabs)` (`guests/lean_ethereum.py`) reads
`c0`, `c2` at the cursor, absorbs them, and squeezes `r` after the round's grind
(`ROUND2_GRIND_BITS`, zero bits as deployed: a plain squeeze); `h(0) + h(1) = claim` fixes
the linear coefficient, so it returns the next token, the cursor two words on,
`h(r) = c0 + r (claim + (1 + r) c2)` and `r`. That is one plain round of `sumcheck _ 3`
(`opening_tail_round_sound`).

Its body: the two stream words read and absorbed, the pad run, the permutation (the challenge its
first cell), the outputs. `vc` computes its condition, which the meaning is rewritten to.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`opening_tail_round(fs0, cursor, claim, tabs)`**: the two stream words `c0`, `c2` at the
cursor absorbed on the state `fs0` names, the challenge `r` squeezed (`PermR`); it returns the
next token, the cursor two words on, `c0 + r (claim + (1 + r) c2)` and `r`. -/
def MeaningOpeningTailRound (rd : Reader) : List E → List E → Prop
  | [fs0, cur, claim, _], rets =>
      ∃ c0 c2 : E, ReadsAt rd cur [c0, c2] ∧
        ∃ r d t', PermR rd fs0 (obsMsgs [c0, c2] dsObserve) r d t' ∧
          rets = [t', cur * gen ^ 2, c0 + r * (claim + (1 + r) * c2), r]
  | _, _ => False

/-- `opening_tail_round`'s function in `P` is its meaning. -/
def opening_tail_round_SpecP (P : Program) : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    P.Rel rd fn_idx% «opening_tail_round» args rets ↔ MeaningOpeningTailRound rd args rets

/-- **`opening_tail_round` on a table's reader**: from a token naming `S`, the two words absorbed
and the challenge squeezed; the returned token names the state after it. -/
theorem MeaningOpeningTailRound.sound {rd : Reader} (hf : rd.free = false)
    (hrows : rd.rows ≤ 2 ^ 30) {fs0 cur claim tabs : E} {rets : List E} {S : KeccakState}
    (h : MeaningOpeningTailRound rd [fs0, cur, claim, tabs] rets) (ht : rd.TokenOf fs0 S) :
    ∃ c0 c2 t' : E, ReadsAt rd cur [c0, c2] ∧
      let s := (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve
      rd.TokenOf t' s.squeeze.2.state ∧ s.squeeze.2.pend = [] ∧
      rets = [t', cur * gen ^ 2, c0 + s.squeeze.1 * (claim + (1 + s.squeeze.1) * c2),
        s.squeeze.1] := by
  obtain ⟨c0, c2, hr, r, d, t', hp, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := hp.absorbSqueeze hf hrows (by simp) ht
  subst h1
  exact ⟨c0, c2, t', hr, h2, h3, rfl⟩

/-- The round's polynomial at `r`, in the guest's form. -/
theorem tail_eval (c0 c2 claim r : E) :
    c0 + r * (claim + (1 + r) * c2) = polyEval [c0, claim + sumE [c2], c2] r := by
  simp only [polyEval, List.foldr, sumE, List.foldl, zero_add, zero_mul]
  ring

theorem word_four : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by decide)

/-- **`opening_tail_round` is its meaning**, in every program that finds it. -/
theorem opening_tail_round_holdsP (P : Program)
    [Finds P fn_idx% «opening_tail_round» Fn.«opening_tail_round».core] : opening_tail_round_SpecP P := by
  intro rd args rets
  rw [rel_iff_fnSem (Finds.find (P := P) (fn := Fn.«opening_tail_round».core))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨claim, _ | ⟨tabs, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_four] <;>
    simp only [MeaningOpeningTailRound]
  simp only [ReadsAt, PermR, KeccakAt, obsMsgs, List.flatMap_cons, List.flatMap_nil,
    word_dsObserve, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, List.replicate, zero_add,
    List.getD_cons_succ, List.getD_cons_zero, true_and, forall_const,
    List.length_cons, List.length_nil, Nat.forall_lt_succ_left', Nat.not_lt_zero,
    IsEmpty.forall_iff, List.getElem_cons_zero, List.getElem_cons_succ, and_true,
    List.cons_append, List.nil_append, exists_and_left, and_assoc, @eq_comm _ rets,
    Nat.reduceLeDiff]

end
end LeanVM.Guest.B1
