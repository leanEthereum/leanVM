module

public import LeanVM.Privacy.Experiment
public import Security.LeanVmSoundness
import Mathlib.Algebra.BigOperators.Fin

/-!
# Binding the wrapper to its child

The privacy statements alone do not bind the published proof to the child: a wrapper that
ignores its child satisfies them. This module states the binding of
`doc/zk/recursion/paper/40-guest.md`, Definition 4.20 and Theorem 4.19, and composes it with
knowledge soundness (`LeanVM.KnowledgeSoundness`, `Security/LeanVmSoundness.lean`).

* `Wrapper.Extracts g decode`: every valid execution of the wrapper's program on the
  statement's public input, at any memory size, decodes to a child the statement accepts.
* `Wrapper.Extracts.sound`: with any extractor meeting `KnowledgeSoundness`, which
  `Security.Theorems` provides as its field `leanVmKnowledgeSoundness`, an adversary gets an
  accepted wrapper proof from which no accepted child is extracted and decoded with at most
  `knowledgeSoundnessBound Q` probability. The verifier and its assumptions are unchanged.
* `Wrapper.Uniform wrapperProgram g`: the wrapper's program is the one a public function of
  the statement gives, so that a wrapper cannot pick its program per statement.

The child is accepted by the concrete verifier over `keccakF1600` (`ChildStatement.Accepts`).
What an accepted child attests is the recursion assumption of `formal/LIMITATIONS.md`.
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Semantics LeanVM.Protocol.Compile

variable {s : ChildStatement} {R : Type}

/-- **The wrapper's program extracts a child** (`40-guest.md`, Definition 4.20): every valid
execution of the program on the statement's public input, at any memory size, decodes by the
deterministic `decode` to a proof the statement accepts. -/
def Wrapper.Extracts (g : Wrapper s R) (decode : Execution g.program → Proof) : Prop :=
  ∀ e : Execution g.program, ValidExecution g.program s.input e → s.Accepts (decode e)

/-- **Accepted wrapper proofs carry an extracted child**, for the extractor `extractor`: in the
knowledge-soundness experiment of `Security/LeanVmSoundness.lean`, an adversary of at most `Q`
queries to `π` and `π⁻¹` outputs a proof that the verifier accepts for the wrapper's program
and the statement's public input, while the execution `extractor` reads off its transcript and
proof is none or does not decode to a child the statement accepts, with probability at most
`knowledgeSoundnessBound Q`, against the lazily sampled permutation. -/
def Wrapper.ExtractionSound (g : Wrapper s R) (decode : Execution g.program → Proof)
    (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : RandomPermutationAdversary) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment adversary)) (fun outcome ↦
      outcome.accepted ∧ outcome.program = g.program ∧ outcome.input = s.input ∧
      ¬ ∃ e : Execution g.program,
        extractor g.program s.input outcome.transcript outcome.proof = some e ∧
          s.Accepts (decode e)) ≤
      knowledgeSoundnessBound Q

/-- An event implied by another has at most its probability. -/
private theorem pr_mono {α : Type} (c : Rpm.Coins α) {p q : α → Prop}
    (h : ∀ a, p a → q a) : Rpm.Pr c p ≤ Rpm.Pr c q := by
  induction c with
  | pure a =>
    simp only [Rpm.Pr]
    by_cases hp : p a
    · simp [hp, h a hp]
    · simp only [hp, ite_false]
      split <;> norm_num
  | query n k ih =>
    simp only [Rpm.Pr]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [List.sum_ofFn]
    exact Finset.sum_le_sum fun i _ ↦ ih i

/-- **Extraction composes with knowledge soundness.** If the wrapper's program extracts a
child, any extractor meeting `KnowledgeSoundness` gives `ExtractionSound`: accepted wrapper
proofs carry an accepted child, except with probability `knowledgeSoundnessBound Q`. -/
theorem Wrapper.Extracts.sound {g : Wrapper s R} {decode : Execution g.program → Proof}
    (hx : g.Extracts decode) {extractor : StraightLineExtractor}
    (hk : KnowledgeSoundness extractor) : g.ExtractionSound decode extractor := by
  intro adversary Q hQ
  refine le_trans (pr_mono _ ?_) (hk adversary Q hQ)
  rintro ⟨program, input, proof, accepted, transcript⟩ ⟨ha, hp, hi, hn⟩
  dsimp only at hp hi
  subst hp hi
  refine ⟨ha, ?_⟩
  rintro ⟨e, he, hv⟩
  exact hn ⟨e, he, hx e hv⟩

/-- **The wrapper's program is the public one**: a public function of the statement,
`wrapperProgram` (`none` on statements it does not support), gives the wrapper's program, so
the program depends on the statement alone (`40-guest.md`, Definition 4.6). -/
def Wrapper.Uniform (wrapperProgram : ChildStatement → Option LeanIsaProgram)
    (g : Wrapper s R) : Prop :=
  wrapperProgram s = some g.program

/-- Two wrappers for one statement that follow the same public function share their program. -/
theorem Wrapper.Uniform.program_eq {wrapperProgram : ChildStatement → Option LeanIsaProgram}
    {R' : Type} {g : Wrapper s R} {g' : Wrapper s R'} (h : g.Uniform wrapperProgram)
    (h' : g'.Uniform wrapperProgram) : g.program = g'.program :=
  Option.some.inj (h.symm.trans h')

/-- A valid execution of an extracting wrapper's program on the statement's input yields an
accepted child. -/
theorem Wrapper.Extracts.child {g : Wrapper s R} {decode : Execution g.program → Proof}
    (hx : g.Extracts decode) {e : Execution g.program}
    (he : ValidExecution g.program s.input e) : Nonempty (Child s) :=
  ⟨⟨decode e, hx e he⟩⟩

/-- `Extracts` rejects a wrapper whose program runs validly on the statement's input while the
statement has no accepted child, whatever the decoder. -/
theorem Wrapper.not_extracts (g : Wrapper s R) (hc : IsEmpty (Child s))
    (he : ∃ e : Execution g.program, ValidExecution g.program s.input e)
    (decode : Execution g.program → Proof) : ¬ g.Extracts decode := fun hx ↦
  hc.false (hx.child he.choose_spec).some

end LeanVM.Privacy

end
