/-
  Iop.Statement.Interface.Iop

  An interactive oracle proof in WHIR's terms (Arnon, Chiesa, Fenzi, Yogev, ePrint 2024/1586, §3):
  a verifier program per statement, an honest prover per witness, a relation; its round-by-round
  knowledge soundness and its completeness.
-/

module

public import Iop.Statement.Verifier.Knowledge

/-!
# Interactive oracle proofs

**An IOP** (`Iop X W`) has statements `x : X` with witnesses `W x`: per statement a verifier program returning its verdict (`verifier x`, the verifier language of `Iop.Statement.Verifier`, its oracles the words the prover commits and opens), per witness an honest prover (`prover x w`, a script of the prover's moves, `Iop.Statement.Verifier.Script`), and the relation `rel`. The verifier accepts where it returns `true`; `accepts x` is the program that returns where the verifier returns `true` and fails elsewhere.

* **Round-by-round knowledge soundness** (`Iop.KnowledgeSound I ε E`): WHIR §3's definition (`RbrKnowledgeSound`, `Iop.Statement.Verifier.Knowledge`) of the accepting program from the empty history, per statement, with per-round errors `ε x` after the discount of the round's proof of work, consecutive challenges one round, and the extractor `E x` on prefixes. Its state function is `0` on the empty history and `1` where the verifier accepts.
* **Completeness** (`Iop.Complete I`): on every statement and witness in the relation, the honest prover makes the verifier accept for every choice of the challenges (`VerifierProgram.AlwaysAccepts`).
* **Agreement after extraction** (`Iop.AgreesAfter I E Good εmax`): for another extractor to inherit knowledge soundness from `E`, the runs past the first prefix at which `E` finds a witness (`FirstWitness`) are held round by round to a second invalid-state predicate whose accepting runs are good (`Good`): a specification of the verifier that need not start in an invalid state, every group within `εmax` after its grind, its invalid state holding at every first witness. Before that prefix the state function's rounds are charged, after it this invalid state's, so every group is charged once.
-/

@[expose] public section

open Common.Parameters
open Iop.Prover (Script)

/-- **An interactive oracle proof**: per statement a verifier program returning its verdict, per
witness an honest prover, and the relation. -/
structure Iop (X : Type) (W : X → Type) where
  /-- The verifier of a statement: `true` accepts. -/
  verifier : X → Iop.VerifierProgram Bool
  /-- The honest prover of a statement and a witness. -/
  prover : (x : X) → W x → Script Unit
  /-- The relation. -/
  rel : (x : X) → W x → Prop

namespace Iop

variable {X : Type} {W : X → Type} (I : Iop X W)

/-- **The accepting program** of a statement: the verifier, returning where it returns `true` and
failing where it returns `false`. -/
def accepts (x : X) : VerifierProgram Unit :=
  (I.verifier x).bind fun b ↦ VerifierProgram.require (b = true)

/-- **Round-by-round knowledge soundness** (WHIR §3, with proofs of work and grouped challenges):
for every statement, the accepting program from the empty history is round-by-round knowledge
sound for the relation, with the errors `ε x` and the extractor `E x` on prefixes. -/
def KnowledgeSound (ε : X → List Ev → ENNReal) (E : (x : X) → List Ev → Option (W x)) : Prop :=
  ∀ x, RbrKnowledgeSound (I.accepts x) [] (I.rel x) (ε x) (E x)

/-- **Completeness**: on every statement and witness in the relation, the honest prover makes the
verifier accept whatever the challenges. -/
def Complete : Prop :=
  ∀ x w, I.rel x w → (I.verifier x).AlwaysAccepts (I.prover x w)

/-- **The first witness**: `E` finds a witness at `h`, and at no shorter prefix of `h` that is
empty or ends in a prover move. -/
def FirstWitness (x : X) (E : List Ev → Option (W x)) (h : List Ev) : Prop :=
  (∃ w, E h = some w ∧ I.rel x w) ∧
    ∀ h', h' <+: h → h' ≠ h → (h' = [] ∨ EndsMove h') → ¬ ∃ w, E h' = some w ∧ I.rel x w

/-- **Agreement after extraction**, for the extractor `E` and the good runs `Good`: per
statement, a specification of the verifier that need not start in an invalid state, every group
within `εmax` after its grind and the empty history's within `εmax`, whose returns in an invalid
state reject or are good, and whose invalid state holds at every reachable prefix, empty or ending
in a prover move, at which `E` first finds a witness. -/
def AgreesAfter (E : (x : X) → List Ev → Option (W x)) (Good : X → List Ev → Prop)
    (εmax : ENNReal) : Prop :=
  ∀ x, ∃ S : Spec (I.verifier x) (fun _ ↦ False) (fun b h ↦ b = false ∨ Good x h) εmax 0 0,
    (S.Invalid [] [] → S.V [] [] ≤ εmax) ∧
    ∀ h, (I.verifier x).Reach [] h → (h = [] ∨ EndsMove h) → I.FirstWitness x (E x) h → S.Invalid [] h

end Iop

end
