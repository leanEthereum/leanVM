/-
  LeanVM.Protocol.ToArkLib.Typed.Front

  Front verifiers on ArkLib's typed interaction trees: the verifier that samples a fresh
  challenge at each of its nodes, reads the prover's moves, never queries an oracle, and returns
  a verdict of the path. Its challenge marginals. Candidate for ArkLib.
-/

module

public import ArkLib.Interaction.Oracle.Security.KnowledgeComposition

/-!
# Front verifiers

A verifier is *front* when it decides from the statement and the moves alone: it samples a
challenge at each of its own nodes, reads the prover's moves, makes no oracle query, and at the
leaf returns a verdict of the branch path. Every verifier of leanVM's oracle protocol before the
opening has this shape.

* `Samplers tree roles`: a sampler at each verifier node, constant across oracle messages (the
  verifier cannot see them);
* `Errors tree roles`: an error at each verifier node, with `Errors.along` their sum along a path
  and `Errors.Bounded` a bound on it over every path;
* `schedule`: the two as the `RoundExtractor.ChallengeSchedule` a knowledge certificate carries.

The ambient oracle is `unifSpec`, so the verifier's effects are probabilistic computations.
-/

namespace LeanVM.Protocol.Typed

open Interaction Interaction.TwoParty Interaction.Oracle Interaction.Oracle.Security
open OracleComp OracleSpec
open scoped NNReal ENNReal

@[expose] public section

/-! ## Samplers and errors -/

/-- A sampler at each verifier node of a tree. An oracle message cannot select the next sampler:
the verifier never sees its payload. -/
def Samplers : (tree : Oracle.TypeTree.{0}) → tree.RoleDecoration → Type
  | .done, _ => PUnit
  | .public Moves next, ⟨.sender, roles⟩ => (move : Moves) → Samplers (next move) (roles move)
  | .public Moves next, ⟨.receiver, roles⟩ =>
      ProbComp Moves × ((move : Moves) → Samplers (next move) (roles move))
  | .oracle _ next, roles => Samplers (next PUnit.unit) (roles.2 PUnit.unit)

/-- An error at each verifier node of a tree. -/
def Errors : (tree : Oracle.TypeTree.{0}) → tree.RoleDecoration → Type
  | .done, _ => PUnit
  | .public Moves next, ⟨.sender, roles⟩ => (move : Moves) → Errors (next move) (roles move)
  | .public Moves next, ⟨.receiver, roles⟩ =>
      ℝ≥0 × ((move : Moves) → Errors (next move) (roles move))
  | .oracle _ next, roles => Errors (next PUnit.unit) (roles.2 PUnit.unit)

/-- Errors pointwise at most others. -/
def Errors.Le : (tree : Oracle.TypeTree.{0}) → (roles : tree.RoleDecoration) →
    Errors tree roles → Errors tree roles → Prop
  | .done, _, _, _ => True
  | .public _ next, ⟨.sender, roles⟩, e, e' =>
      ∀ move, Errors.Le (next move) (roles move) (e move) (e' move)
  | .public _ next, ⟨.receiver, roles⟩, e, e' =>
      e.1 ≤ e'.1 ∧ ∀ move, Errors.Le (next move) (roles move) (e.2 move) (e'.2 move)
  | .oracle _ next, roles, e, e' => Errors.Le (next PUnit.unit) (roles.2 PUnit.unit) e e'

/-- Errors are at most themselves. -/
theorem Errors.Le.refl : (tree : Oracle.TypeTree.{0}) → (roles : tree.RoleDecoration) →
    (e : Errors tree roles) → Errors.Le tree roles e e
  | .done, _, _ => trivial
  | .public _ next, ⟨.sender, roles⟩, e => fun move ↦ Errors.Le.refl (next move) (roles move) (e move)
  | .public _ next, ⟨.receiver, roles⟩, e =>
      ⟨le_rfl, fun move ↦ Errors.Le.refl (next move) (roles move) (e.2 move)⟩
  | .oracle _ next, roles, e => Errors.Le.refl (next PUnit.unit) (roles.2 PUnit.unit) e

/-- The errors along a branch path, summed: the total error charged to the challenges a run along
the path draws. -/
def Errors.along : (tree : Oracle.TypeTree.{0}) → (roles : tree.RoleDecoration) →
    Errors tree roles → tree.BranchPath → ℝ≥0
  | .done, _, _, _ => 0
  | .public _ next, ⟨.sender, roles⟩, e, path =>
      Errors.along (next path.1) (roles path.1) (e path.1) path.2
  | .public _ next, ⟨.receiver, roles⟩, e, path =>
      e.1 + Errors.along (next path.1) (roles path.1) (e.2 path.1) path.2
  | .oracle _ next, roles, e, path => Errors.along (next PUnit.unit) (roles.2 PUnit.unit) e path.2

/-- Errors whose sum along every branch path is at most `c`. -/
def Errors.Bounded (tree : Oracle.TypeTree.{0}) (roles : tree.RoleDecoration)
    (e : Errors tree roles) (c : ℝ≥0) : Prop :=
  ∀ path, Errors.along tree roles e path ≤ c

/-- A bound is a bound at anything larger. -/
theorem Errors.Bounded.mono {tree : Oracle.TypeTree.{0}} {roles : tree.RoleDecoration}
    {e : Errors tree roles} {c c' : ℝ≥0} (h : Errors.Bounded tree roles e c) (hc : c ≤ c') :
    Errors.Bounded tree roles e c' :=
  fun path ↦ (h path).trans hc

/-- The samplers and the errors as a knowledge certificate's challenge schedule. -/
def schedule : (tree : Oracle.TypeTree.{0}) → (roles : tree.RoleDecoration) →
    Samplers tree roles → Errors tree roles → RoundExtractor.ChallengeSchedule tree roles
  | .done, _, _, _ => PUnit.unit
  | .public _ next, ⟨.sender, roles⟩, s, e =>
      ⟨PUnit.unit, fun move => schedule (next move) (roles move) (s move) (e move)⟩
  | .public _ next, ⟨.receiver, roles⟩, s, e =>
      ⟨(s.1, (e.1 : ℝ≥0∞)), fun move => schedule (next move) (roles move) (s.2 move) (e.2 move)⟩
  | .oracle _ next, roles, s, e =>
      fun _ => schedule (next PUnit.unit) (roles.2 PUnit.unit) s e

/-- A slot: a tree of public moves and oracle messages, who moves at each public node, the oracle
interface of each oracle message, and the challenge samplers. The schedule a component runs at. -/
structure Slot where
  /-- The interaction tree. -/
  tree : Oracle.TypeTree.{0}
  /-- Who moves at each public node. -/
  roles : tree.RoleDecoration
  /-- The oracle interface of each oracle message. -/
  oracles : tree.OracleDecoration
  /-- The challenge samplers. -/
  samplers : Samplers tree roles

/-! ## Honest runs -/

attribute [local implicit_reducible] Interaction.Oracle.TypeTree.runtimeLens

/-- The honest runs of a prover against fresh challenges from the samplers: the execution paths it
reaches, with its output at each. -/
def Runs : (tree : Oracle.TypeTree.{0}) → (roles : tree.RoleDecoration) → Samplers tree roles →
    {A : Type} → Prover.Strategy unifSpec tree roles (fun _ ↦ A) → tree.ExecutionPath → A → Prop
  | .done, _, _, _, p, _, a => a = p
  | .public _ next, ⟨.sender, roles⟩, s, _, p, path, a =>
      ∃ rest, Sigma.mk path.1 rest ∈ support p ∧
        Runs (next path.1) (roles path.1) (s path.1) rest path.2 a
  | .public _ next, ⟨.receiver, roles⟩, s, _, p, path, a =>
      path.1 ∈ support s.1 ∧ ∃ rest ∈ support (p path.1),
        Runs (next path.1) (roles path.1) (s.2 path.1) rest path.2 a
  | .oracle _ next, roles, s, _, p, path, a =>
      ∃ rest, Sigma.mk path.1 rest ∈ support p ∧
        Runs (next PUnit.unit) (roles.2 PUnit.unit) s rest path.2 a

end
end LeanVM.Protocol.Typed
