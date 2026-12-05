/-
  LeanVM.Guest.B1.Fs.EchoRoundP

  B1 for `opening_echo_round`: the closing sumcheck's first round after the final queries' echo,
  its meaning, and the proof that it computes it in every program that finds it. No guest data
  but its core module.
-/

module

public import LeanVM.Guest.B1.Sumcheck.Run
public import LeanVM.Guest.CoreFind
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Vc
public import LeanVM.Guest.Pack.P18.Core

/-!
# `opening_echo_round`

`opening_echo_round(fs0..fs4, cursor, claim, tabs, first)` (`guests/lean_ethereum.py`) reads the
final queries' echo at the cursor, asserts it is `first` (the first challenge sampled for those
queries, `sampleFinalQueries`), then reads `c0`, `c2`, absorbs the three and squeezes `r` after
the round's grind (`ROUND2_GRIND_BITS`, zero bits as deployed: a plain squeeze). It returns the
capacity, the cursor three words on, `h(r) = c0 + r (claim + (1 + r) c2)` and `r`: the echo's read,
then one plain round of `sumcheck _ 3`, as `opening_tail_round`.

`vc` computes its body's condition, which the meaning is rewritten to.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`opening_echo_round(fs0..fs4, cursor, claim, tabs, first)`**: the stream words at the cursor
are `first` (the echo) and the round's `c0`, `c2`, absorbed on the carried capacity, the challenge
`r` squeezed; it returns the capacity after it, the cursor three words on,
`c0 + r (claim + (1 + r) c2)` and `r`. -/
def MeaningOpeningEchoRound (rd : Reader) : List E → List E → Prop
  | [f0, f1, f2, f3, f4, cur, claim, _, first], rets =>
      ∃ c0 c2 : E, ReadsAt rd cur [first, c0, c2] ∧
        let s := (⟨[f0, f1, f2, f3, f4], []⟩ : Fs).absorbAll [first, c0, c2] dsObserve
        rets = s.squeeze.2.cap ++ [cur * gen ^ 3,
          c0 + s.squeeze.1 * (claim + (1 + s.squeeze.1) * c2), s.squeeze.1]
  | _, _ => False

/-- `opening_echo_round`'s function in `P` is its meaning. -/
def opening_echo_round_SpecP (P : Program) : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    P.Rel rd fn_idx% «opening_echo_round» args rets ↔ MeaningOpeningEchoRound rd args rets

theorem word_eight : word 8 0 = gen ^ 3 := word_two_pow (a := 3) (by decide)

/-- The sponge of the round: three scalars waiting on the capacity. -/
theorem echo_sponge (cap : List E) (e c0 c2 : E) :
    (⟨cap, []⟩ : Fs).absorbAll [e, c0, c2] dsObserve =
      ⟨cap, [(e, dsObserve), (c0, dsObserve), (c2, dsObserve)]⟩ := by
  rw [absorbAll_short _ _ _ (by simp)]
  rfl

/-- **`opening_echo_round` is its meaning**, in every program that finds it. -/
theorem opening_echo_round_holdsP (P : Program)
    [Finds P fn_idx% «opening_echo_round» Fn.«opening_echo_round».core] :
    opening_echo_round_SpecP P := by
  intro rd args rets
  rw [rel_iff_fnSem (Finds.find (P := P) (fn := Fn.«opening_echo_round».core))]
  rcases args with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨cur, _ | ⟨claim, _ |
    ⟨tabs, _ | ⟨first, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    vc [keccakF_cells, word_zero, word_one, word_eight] <;>
    simp only [MeaningOpeningEchoRound]
  simp only [ReadsAt, echo_sponge, Fs.squeeze, capOf, perm_eq_cells, pendCells, List.flatMap_cons,
    List.flatMap_nil, List.replicate, scalarCells_eq, word_dsObserve, Keccak.challengeOf_cells,
    List.length_cons, List.length_nil, Nat.forall_lt_succ_left', Nat.not_lt_zero,
    IsEmpty.forall_iff, implies_true, List.getElem_cons_zero, List.getElem_cons_succ, and_true,
    List.cons_append, List.nil_append, exists_and_left, and_assoc, @eq_comm _ rets,
    Nat.reduceLeDiff, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
  constructor
  · rintro ⟨e, he, rfl, h⟩
    exact ⟨he, h⟩
  · intro h
    exact ⟨first, h.1, rfl, h.2⟩

end
end LeanVM.Guest.B1
