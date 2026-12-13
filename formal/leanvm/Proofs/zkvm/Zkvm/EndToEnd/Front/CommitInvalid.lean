/-
  Zkvm.EndToEnd.Front.CommitInvalid

  The invalid state the stack's commitment creates: no stack the committed word binds satisfies the
  leanISA instance's relation. Its definition on histories, and the specification of the
  program's first two phases (the announced sizes and the stack's root) that creates it.
-/

module

public import Iop.RoundByRound.SpecRules.Leaves
public import Pcs.Whir.NovelBasis
public import Snark.Piop.Field
public import Zkvm.EndToEnd.Front.LayoutInstance
public import Snark.Compiler.Ood

/-!
# The commitment's invalid state

Steps 1 and 2 of the verifier program (`readAnnouncedSizes`, `commitStack`; `verify_execution`,
`crates/verifier/src/lib.rs` at leanVM `40f877dc`) read
the announced sizes and the stack's root. Before the root, nothing is at stake: the invalid-state
predicate is false, so no group of challenges is charged. The root creates the invalid state
`CommitInvalid`: for the sizes `s` the layout was built from, no candidate of the committed word
`W₀` (`Candidates`, at the Johnson threshold `A μ R`, a parameter) satisfies `Holds` of the
leanISA instance at `s` for the public input `input`.

* `CommitInvalid prog input A (layout, ρ) h`: the invalid state after the root, for the value
  `(layout, ρ)` `readAnnouncedSizes` returned, on the history's first commitment (`firstWord`).
* `readSizesSpec`, `commitStackSpec`: the specifications of the two steps, from no invalid state;
  the second ends in `CommitInvalid`. They compose with `Spec.bind` as the program does:
  `readSizesSpec.bind fun a ↦ (commitStackSpec a).bind fun _ ↦ …`.

Right after the root comes the commitment's OOD sample (`readOod`, `commitOodSpec`,
`Snark/Compiler/Ood.lean`): the grind, the point `z₀`, the answer `y₀`. Its invalid state keeps
`CommitInvalid` and adds that the root's candidates are separated at `z₀`, so that the phases
after it face the one candidate `oodCands` leaves.

The invalid state quantifies over the candidates; it says nothing about which candidate the
prover had in mind. Its negation, at the end of a run, is the knowledge statement: some candidate
satisfies the relation, and it is the extractor's output.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
  Pcs.Verifier Snark Common.Parameters
open _root_.Pcs (Candidates)
open LeanVM.Protocol.LeanIsa

@[expose] public section

/-- **The commitment's invalid state**, for the value `(layout, ρ)` the announced sizes gave:
`layout` is the verifier's layout at sizes `s`, the history's first commitment is the word `W₀`,
and no candidate of `W₀` (at the threshold `A μ ρ`) satisfies the leanISA relation at `s` for the
public input `input`. -/
def CommitInvalid (prog : LeanIsaProgram) (input : PublicInput) (A : ℕ → ℕ → ℕ)
    (a : Verifier.Layout × ℕ) (h : List Ev) : Prop :=
  ∃ s W₀, a.1 = verifierLayout prog s ∧ firstWord h = some W₀ ∧
    ∀ q ∈ Candidates (leanIsaμ prog s) a.2 (A (leanIsaμ prog s) a.2) W₀,
      ¬ (leanIsaInstance prog s).toOracle.Holds input q

/-- The commitment's invalid state is a property of the stack's root: later events keep it. -/
theorem CommitInvalid.append {prog : LeanIsaProgram} {input : PublicInput}
    {A : ℕ → ℕ → ℕ} {a : Verifier.Layout × ℕ} {h : List Ev}
    (hD : CommitInvalid prog input A a h) (l : List Ev) : CommitInvalid prog input A a (h ++ l) := by
  obtain ⟨s, W₀, hs, hW, hq⟩ := hD
  exact ⟨s, W₀, hs, firstWord_append hW l, hq⟩

variable {εmax T : ENNReal}

/-- **The announced sizes**: no invalid state, none created. -/
def readSizesSpec (bytecode : List K) (Post : Verifier.Layout × ℕ → List Ev → Prop) :
    Spec (readAnnouncedSizes bytecode) (fun _ ↦ False) Post εmax 0 0 :=
  Spec.dead

/-- **The stack's root**: from no invalid state to the commitment's invalid state. The boundary
after the root carries the continuation error `T`, so `T ≤ εmax`. -/
noncomputable def commitStackSpec (prog : LeanIsaProgram) (input : PublicInput)
    (A : ℕ → ℕ → ℕ) (a : Verifier.Layout × ℕ) (logN logInvRate lanes : ℕ) (hT : T ≤ εmax) :
    Spec (commitStack logN logInvRate lanes) (fun _ ↦ False)
      (fun _ h ↦ CommitInvalid prog input A a h) εmax 0 T :=
  Spec.bind (Spec.dead : Spec _ _ (fun _ _ ↦ False) εmax 0 0) fun config ↦ by
    cases config with
    | nil => exact Spec.fail
    | cons level _ =>
      exact Spec.commitP _ _ _ (fun _ _ h _ ↦ h.elim) hT

end
end LeanVM.Protocol.EndToEnd.Front
