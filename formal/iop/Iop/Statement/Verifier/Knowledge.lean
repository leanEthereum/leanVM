/-
  Iop.Statement.Verifier.Knowledge

  Round-by-round knowledge soundness and round-by-round soundness of a verifier program, with a
  state function and a prefix extractor, as WHIR defines them (Arnon, Chiesa, Fenzi, Yogev,
  ePrint 2024/1586, §3), extended with proofs of work.
-/

module

public import Iop.Statement.Verifier.RoundByRound

/-!
# Round-by-round knowledge soundness, in WHIR's terms

WHIR (§3, "State function", "Round-by-round knowledge soundness") states round-by-round knowledge
soundness of an IOP with a *state function* and a deterministic *extractor* on partial
transcripts. This module states it for a verifier program `p` run after a history `h₀` (the
instance and the oracles the program reads are `p` and `h₀`), its runs the local histories `l`
of `VerifierProgram.Reach p h₀` (`Iop.Statement.Verifier.RoundByRound`):

* **the state function** (`StateFunction p h₀ Lang`): a predicate `St` on local histories, the
  state `1` where it holds, with WHIR's three properties: on the empty history it is `1` exactly
  when the instance is in the language (`Lang`); from state `0`, every prover move (`read`, a proof
  of work `grind`, a well-shaped `commit`) stays at `0`; where `p` accepts (returns), the state is
  `1` (WHIR: a full transcript at state `0` is rejected);
* **the flip probability** of a round (`VerifierProgram.flipProb`): from a history at which the
  prover has just moved, the probability over the verifier's uniform challenges until the next
  prover move or the verdict that the state there is `1`. The openings on the way are answered
  from the committed words (`answer`); an opening of a missing commitment ends nothing;
* **round-by-round knowledge soundness** (`RbrKnowledgeSound p h₀ Rel ε E`) for a relation `Rel`
  on witnesses, per-round errors `ε` and an extractor `E` on prefixes: for every reachable prefix
  `l` that is empty or ends in a prover move, at state `0`, if the round's flip probability,
  discounted by its proof of work, exceeds `ε l`, then `E l` is a witness;
* **round-by-round soundness** (`RbrSound p h₀ Lang ε`): the same with an unbounded extractor
  (WHIR: "if et is unbounded, then we omit the word knowledge"), which finds a witness exactly
  when the instance is in the language: a flip above the error implies `Lang`.
* **round-by-round soundness of a reduction** (`RbrSoundRel p h₀ Lang Out ε T`), the extension of `RbrSound` to a program that returns the statement it reduces to: the state function (`StateFunctionRel`) has state `1` at a return only where the returned value satisfies the output relation `Out` (the ArkLib/WHIR reduction convention), and a return at state `0` counts `min 1 T` in the flip probability (`flipProbCont`), `T` the continuation error: the chance that whatever runs next flips within the same group of challenges. Like the discount for proofs of work, the continuation error is an extension of WHIR's definition; it is how a group of challenges straddling two reductions (WHIR Theorem 7.5's last PIOP round with the batching challenge) is charged to the earlier one. At `Out` true and `T = 0` it is `RbrSound`.

**Rounds.** A round is a maximal run of the verifier's challenges between two prover moves (and
the openings among them, which are no moves): consecutive challenges with no prover message
between them are one verifier message, as WHIR's `α_i ∈ {0,1}^{r_i}` is, and as the BCS
transformation absorbs them. The prefixes are the empty history and the histories ending in a
prover move, WHIR's `tr = (π_1, α_1, …, π_i)`; the errors `ε l` are indexed by them rather than by
a round number, which also lets them depend on the transcript.

**Proofs of work.** WHIR's definition has none; this definition extends it. Here a round preceded
by a proof of work of `b` bits has its flip probability discounted by `2^-min(b, 64)`
(`grindDiscount`): the condition is `ε l < 2^-min(b, 64) · Pr[flip]`, so `ε l` is the round's
error after the discount. This is how the specifications (`Spec`, with `2^-b`) and the
Fiat-Shamir theorems charge a ground round: after Fiat-Shamir, each attempt at the round costs the
prover a proof of work, which a fresh permutation answer passes with probability `2^-min(b, 64)`
(the nonce is checked on 64 bits), so a query of the adversary wins the round with the flip
probability times that. Without the discount, a round's error would lose the bits ground before
it, and the deployed ground rounds (the bus, the WHIR queries, the out-of-domain point) would
not meet their `2^-125`.

**The empty history, for knowledge.** WHIR writes the empty-transcript property as "`State = 1`
if and only if the instance is in the language" for both notions. Read so for knowledge, a state
that is `1` throughout satisfies the definition on every instance in the language, and nothing
is asked of the extractor there; WHIR's own uses (Theorem 7.5's extractor at the PIOP's rounds,
Appendix A.1) need the extractor on true instances. `RbrKnowledgeSound` takes the state `0` on the
empty history (a state function for the empty language), which implies WHIR's reading (set the
state on the empty history to the language's membership); `RbrSound` keeps the equivalence.
-/

namespace Iop

open Common.Parameters

@[expose] public section

variable {α : Type}

/-- **The discount of a proof of work** ending the history `l`: `2^-min(b, 64)` after a proof of
work of `b` bits, `1` after any other event. -/
noncomputable def grindDiscount (l : List Ev) : ENNReal := (2 : ENNReal)⁻¹ ^ min (grindBits l) 64

namespace VerifierProgram

open Classical in
/-- **The flip probability** of the round that `q`, the program at the history `h₀ ++ l`, starts:
over the uniform challenges until the next prover move or the verdict (`q`'s nodes `sample`, the
openings `query` answered from the words committed in `h₀ ++ l`), the probability that the round
ends at a history where the state `St` is `1`. An opening of a missing commitment ends nothing. -/
noncomputable def flipProb (St : List Ev → Prop) (h₀ : List Ev) :
    VerifierProgram α → List Ev → ENNReal
  | sample k, l =>
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, flipProb St h₀ (k c) (l ++ [Ev.sample c])
  | query i ps k, l => match answer (h₀ ++ l) i ps with
    | some rows => flipProb St h₀ (k rows) (l ++ [Ev.query rows])
    | none => 0
  | _, l => if St l then 1 else 0

open Classical in
/-- **The flip probability with a continuation error** `T`: `flipProb`, except that a return at
state `0` counts `min 1 T`, the probability that whatever runs after `q` flips within the same
group of challenges. -/
noncomputable def flipProbCont (St : List Ev → Prop) (T : ENNReal) (h₀ : List Ev) :
    VerifierProgram α → List Ev → ENNReal
  | sample k, l =>
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, flipProbCont St T h₀ (k c) (l ++ [Ev.sample c])
  | query i ps k, l => match answer (h₀ ++ l) i ps with
    | some rows => flipProbCont St T h₀ (k rows) (l ++ [Ev.query rows])
    | none => 0
  | ret _, l => if St l then 1 else min 1 T
  | _, l => if St l then 1 else 0

end VerifierProgram

/-- **A state function** of `p` run after `h₀`, for the language `Lang` (WHIR §3): the state is
`1` on the local histories where `St` holds;

* empty transcript: the state of the empty history is `1` exactly when `Lang` holds;
* the prover moves: from state `0`, a prover's scalar, proof of work or well-shaped commitment
  keeps the state `0`;
* full transcript: where `p` accepts (returns), the state is `1`. -/
structure StateFunction (p : VerifierProgram α) (h₀ : List Ev) (Lang : Prop) where
  /-- The state is `1` where `St` holds. -/
  St : List Ev → Prop
  /-- Empty transcript. -/
  empty : St [] ↔ Lang
  /-- The prover moves keep the state `0`. -/
  move : ∀ {l : List Ev} {e : Ev}, p.Reach h₀ (l ++ [e]) → EndsMove [e] → ¬ St l →
    ¬ St (l ++ [e])
  /-- An accepted run has state `1`. -/
  full : ∀ {l : List Ev} {a : α}, p.Reach h₀ l → p.after l = some (.ret a) → St l

/-- **Round-by-round knowledge soundness** of `p` run after `h₀` (WHIR §3, with proofs of work),
for the relation `Rel` on witnesses, the per-round errors `ε` (after the discount of the round's
proof of work) and the extractor `E`: there is a state function, `0` on the empty history, such
that for every reachable prefix `l` that is empty or ends in a prover move, at state `0`, if
`ε l < 2^-min(b, 64) · Pr[the round from l ends at state 1]` (`b` the bits of the proof of work
ending `l`, `0` if none), then `E l` is a witness: `E l = some w` with `Rel w`. -/
def RbrKnowledgeSound {Wit : Type} (p : VerifierProgram α) (h₀ : List Ev) (Rel : Wit → Prop)
    (ε : List Ev → ENNReal) (E : List Ev → Option Wit) : Prop :=
  ∃ S : StateFunction p h₀ False, ∀ {l : List Ev} {q : VerifierProgram α}, p.Reach h₀ l →
    (l = [] ∨ EndsMove l) → p.after l = some q → ¬ S.St l →
    ε l < grindDiscount l * VerifierProgram.flipProb S.St h₀ q l → ∃ w, E l = some w ∧ Rel w

/-- **Round-by-round soundness** of `p` run after `h₀` for the language `Lang` (WHIR §3:
knowledge soundness with an unbounded extractor, which returns a witness exactly when there is
one), with per-round errors `ε` after the discount: there is a state function such that at every
reachable prefix that is empty or ends in a prover move, at state `0`, a discounted flip
probability above `ε l` implies `Lang`. Out of the language, every round flips within its
error. -/
def RbrSound (p : VerifierProgram α) (h₀ : List Ev) (Lang : Prop) (ε : List Ev → ENNReal) :
    Prop :=
  ∃ S : StateFunction p h₀ Lang, ∀ {l : List Ev} {q : VerifierProgram α}, p.Reach h₀ l →
    (l = [] ∨ EndsMove l) → p.after l = some q → ¬ S.St l →
    ε l < grindDiscount l * VerifierProgram.flipProb S.St h₀ q l → Lang

/-! ## Reductions -/

/-- **A state function of a reduction** `p` run after `h₀`, from the language `Lang` to the output
relation `Out` on its returned values: `StateFunction`, except that a return has state `1` only
where its value satisfies `Out` (the reduction's full transcript at state `0` has a false output
claim). At `Out` true it is a `StateFunction`. -/
structure StateFunctionRel (p : VerifierProgram α) (h₀ : List Ev) (Lang : Prop) (Out : α → Prop)
    where
  /-- The state is `1` where `St` holds. -/
  St : List Ev → Prop
  /-- Empty transcript. -/
  empty : St [] ↔ Lang
  /-- The prover moves keep the state `0`. -/
  move : ∀ {l : List Ev} {e : Ev}, p.Reach h₀ (l ++ [e]) → EndsMove [e] → ¬ St l →
    ¬ St (l ++ [e])
  /-- A return satisfying `Out` has state `1`. -/
  full : ∀ {l : List Ev} {a : α}, p.Reach h₀ l → p.after l = some (.ret a) → Out a → St l

/-- **Round-by-round soundness of a reduction** `p` run after `h₀`, from the language `Lang` to the
output relation `Out`, with per-round errors `ε` after the discount and the continuation error
`T`: `RbrSound` with a `StateFunctionRel`, a return at state `0` counting `min 1 T` in the flip
probability (`flipProbCont`), the chance that whatever runs next flips within the same group of
challenges. At `Out` true and `T = 0` it is `RbrSound`. -/
def RbrSoundRel (p : VerifierProgram α) (h₀ : List Ev) (Lang : Prop) (Out : α → Prop)
    (ε : List Ev → ENNReal) (T : ENNReal) : Prop :=
  ∃ S : StateFunctionRel p h₀ Lang Out, ∀ {l : List Ev} {q : VerifierProgram α}, p.Reach h₀ l →
    (l = [] ∨ EndsMove l) → p.after l = some q → ¬ S.St l →
    ε l < grindDiscount l * VerifierProgram.flipProbCont S.St T h₀ q l → Lang

end
end Iop
