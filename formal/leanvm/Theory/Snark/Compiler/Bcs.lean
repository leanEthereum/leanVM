/-
  Snark.Statement.Compiler.Bcs

  The BCS transformation of an interactive oracle proof in the random-permutation model: the
  Fiat-Shamir argument of an `Iop`, its knowledge soundness from round-by-round knowledge
  soundness for the paper's straight-line extractor, the transfer of knowledge soundness to any
  extractor that agrees with it on good runs, and completeness.
-/

module

public import Snark.Statement.Compiler.Snark
public import Snark.Statement.Compiler.SnarkTheory
public import Iop.Statement.Interface.Iop
public import Iop.Statement.Interface.FinalQuery

/-!
# The BCS transformation

**The argument of an IOP** (`Iop.argument I σ`) is the Fiat-Shamir argument (`Argument`, `Compiler/Snark.lean`) with the IOP's verifier programs and the seeding `σ`: every challenge squeezed from the duplex sponge over the permutation, every commitment a Merkle root, every opening authenticated.

**A final cut** (`Iop.FinalCut`, `FinalCut.Sound K δ E`): per statement, the verifier is a program returning the program left, then that program, then acceptance; what is left is a final query of error `δ` (`FinalQuery`, `Iop/Statement/Interface/FinalQuery.lean`: a proof of work, a challenge, a first opening at positions the challenge names); and the extractor `E` reads nothing past the cut. It is a fact about the IOP's verifier and the extractor of its knowledge soundness, not about a scheme's extractor.

**The paper's extractor** (`bcsExtractor I σ K E`) reads the statement, the proof and the adversary's transcript (`cutExtractor`, `Compiler/Snark.lean`): it seeds the sponge and replays the cut on the transcript's answers, recording the run (`traceFrom`), fills in the words under the roots read, inverted through the transcript's Keccak-256 evaluations (`fillWords`), and returns `E` at a prefix of the recorded run where it is a witness (`firstWitness`).

* `BcsKnowledgeSound`: for a round-by-round knowledge-sound IOP (`Iop.KnowledgeSound`, errors at most `εmax`), a final cut of error `δ`, a valid seeding (`Seeding.Valid`) and programs of cost `n` grinding at most `64` bits (`Resources`), an adversary of `Q` queries to `π` and `π⁻¹` makes the verifier accept while the paper's extractor returns no witness with probability at most `fsKnowledgeError εmax δ n Q`, the generic Fiat-Shamir error: `(Q + V)·(εmax + 5(Q + V)/2^256)` for the rounds of the adversary's and the verifier's queries, `δ` once for a fresh hit of the final query, `V·(n/2)/2^256` for a fresh root, `(Q + V·2^30)²/2^508` for the permutation, `V = 2 + n/4`.
* `BcsReturnsValidWitnesses`: the paper's extractor returns only witnesses of the IOP's relation (`ReturnsValidWitnesses`, `Compiler/Snark.lean`), on every statement, transcript and proof, with no hypothesis: `firstWitness` returns `E` only at a prefix where it is one.
* `ExtractorTransfer`: any extractor reading the replay of a cut (`cutExtractor σ cut extract`) that agrees with the paper's on good runs (`Iop.AgreesAfter`: past the first prefix where `E` finds a witness, a second invalid-state predicate, within `εmax` per group, whose accepting runs are good; on a good run, the extractor on the cut's data and the words committed up to the cut returns a witness) is knowledge sound with the same bound `fsKnowledgeError εmax δ n Q`. Every group is charged once: to the state function before the first witness, to the agreement's invalid state after it. A root the extractor reads that the adversary never queried, with paths that verify, is a predicted hash output (`V·(n/2)/2^256`); a challenge it reads that the adversary never computed puts the final proof of work's permutation in the verifier's fresh answers, a hit of the final query (`δ`). `BcsKnowledgeSound` is its instance at the paper's extractor.
* `BcsComplete`: for a valid seeding and a program whose first move is neither an acceptance (`.ret true`) nor a challenge (`.sample`), so that it rejects the empty proof without a call, of cost `n` and grinding at most `bits ≤ 64` bits, every script that wins the interactive run of the IOP's verifier for every choice of the challenges (`VerifierProgram.AlwaysAccepts`; for a complete IOP, `Iop.Complete`, its prover on a pair of the relation), compiled with at most `2^64` nonces per proof of work, is rejected with probability at most `fsCompletenessError height n bits fuel`.
-/

@[expose] public section

namespace Snark

open Common.Parameters Iop
open OracleComp OracleSpec
open Iop.Prover (Script)

variable {X : Type} {W : X → Type}

/-- **The Fiat-Shamir argument of an IOP** with the seeding `σ`. -/
abbrev _root_.Iop.argument (I : Iop X W) (σ : Seeding X) : Argument :=
  ⟨X, σ, I.verifier⟩

/-- **The program recording its run**: `p`, returning beside its value the events of its run
appended to `h`, each committed word left empty (the extractor reads it off the root). -/
def traceFrom {α : Type} : List Ev → VerifierProgram α → VerifierProgram (List Ev × α)
  | h, .ret a => .ret (h, a)
  | _, .fail => .fail
  | h, .read k => .read fun x ↦ traceFrom (h ++ [.read x]) (k x)
  | h, .sample k => .sample fun c ↦ traceFrom (h ++ [.sample c]) (k c)
  | h, .grind b k => .grind b (traceFrom (h ++ [.grind b]) k)
  | h, .commit ht w k => .commit ht w (traceFrom (h ++ [.commit ht w fun _ ↦ []]) k)
  | h, .query i ps k => .query i ps fun rows ↦ traceFrom (h ++ [.query rows]) (k rows)

/-- **The committed words filled in**: the `i`-th commitment of a recorded run holds the `i`-th
word given, while there is one. -/
def fillWords : List Ev → List (ℕ × ℕ × Word) → List Ev
  | [], _ => []
  | .commit ht w _ :: es, (_, _, W') :: ws => .commit ht w W' :: fillWords es ws
  | e :: es, ws => e :: fillWords es ws

open Classical in
/-- **A witness along a run**: `E` at a prefix of `h` where it returns a witness of `rel`, if
there is one. -/
noncomputable def firstWitness {Wx : Type} (rel : Wx → Prop) (E : List Ev → Option Wx)
    (h : List Ev) : Option Wx :=
  if hw : ∃ l, l <+: h ∧ ∃ w, E l = some w ∧ rel w then E hw.choose else none

/-- **A final cut of an IOP**: per statement, the program up to its final query, returning the
program left. -/
structure _root_.Iop.FinalCut (I : Iop X W) where
  /-- The verifier up to its final query. -/
  cut : X → VerifierProgram (VerifierProgram Unit)

/-- **The cut leaves a final query of error `δ`, past which `E` reads nothing**: the verifier is
the cut, then the program it returns, then acceptance; that program is a final query of error
`δ`; and `E` on a run past the cut is `E` at the cut. -/
structure _root_.Iop.FinalCut.Sound {I : Iop X W} (K : I.FinalCut) (δ : ENNReal)
    (E : (x : X) → List Ev → Option (W x)) : Prop where
  /-- The verifier is the cut, then the final query, then acceptance. -/
  program_eq : ∀ x, I.verifier x = (K.cut x).bind fun t ↦ t.bind fun _ ↦ .ret true
  /-- The program left is a final query. -/
  finalQuery : ∀ {x : X} {l : List Ev} {t : VerifierProgram Unit},
    (K.cut x).after l = some (.ret t) → FinalQuery δ t
  /-- The extractor reads nothing past the cut. -/
  extract_cut : ∀ {x : X} {l₁ : List Ev} {t : VerifierProgram Unit} (l₂ : List Ev),
    (K.cut x).after l₁ = some (.ret t) → E x (l₁ ++ l₂) = E x l₁

/-- **The paper's straight-line extractor**: the replay of the recorded cut on the adversary's
transcript, the roots' words filled in, and `E` at a prefix where it is a witness. -/
noncomputable def bcsExtractor (I : Iop X W) (σ : Seeding X) (K : I.FinalCut)
    (E : (x : X) → List Ev → Option (W x)) : StraightLineExtractor X W :=
  cutExtractor σ (fun x ↦ traceFrom [] (K.cut x)) fun x tr words ↦
    firstWitness (I.rel x) (E x) (fillWords tr words)

/-- **The paper's extractor returns only witnesses** of the IOP's relation, on every statement,
transcript and proof: see the module docstring. -/
def BcsReturnsValidWitnesses : Prop :=
  ∀ {X : Type} {W : X → Type} (I : Iop X W) (σ : Seeding X) (K : I.FinalCut)
    (E : (x : X) → List Ev → Option (W x)),
    ReturnsValidWitnesses I.rel (bcsExtractor I σ K E)

/-- **The BCS transformation is knowledge sound** in the random-permutation model, for the
paper's extractor: see the module docstring. -/
def BcsKnowledgeSound : Prop :=
  ∀ {X : Type} {W : X → Type} (I : Iop X W) (σ : Seeding X) (K : I.FinalCut)
    (ε : X → List Ev → ENNReal) (εmax δ : ENNReal) (E : (x : X) → List Ev → Option (W x))
    (height n : ℕ),
    σ.Valid → I.KnowledgeSound ε E → (∀ x l, ε x l ≤ εmax) → K.Sound δ E →
    (∀ x, Resources (I.verifier x) height n 64) →
    (I.argument σ).KnowledgeSound I.rel (bcsExtractor I σ K E) (fsKnowledgeError εmax δ n)

/-- **Knowledge soundness transfers to an extractor that agrees with the paper's on good runs**:
see the module docstring. -/
def ExtractorTransfer : Prop :=
  ∀ {X : Type} {W : X → Type} (I : Iop X W) (σ : Seeding X) {D : Type}
    (cut : X → VerifierProgram (D × VerifierProgram Unit))
    (extract : (x : X) → D → List (ℕ × ℕ × Word) → Option (W x))
    (ε : X → List Ev → ENNReal) (εmax δ : ENNReal) (E : (x : X) → List Ev → Option (W x))
    (Good : X → List Ev → Prop) (height n : ℕ),
    σ.Valid → I.KnowledgeSound ε E → (∀ x l, ε x l ≤ εmax) →
    (∀ x, I.verifier x = (cut x).bind fun r ↦ r.2.bind fun _ ↦ .ret true) →
    (∀ {x : X} {l : List Ev} {r : D × VerifierProgram Unit},
      (cut x).after l = some (.ret r) → FinalQuery δ r.2) →
    I.AgreesAfter E Good εmax →
    (∀ {x : X} {l₁ l₂ : List Ev} {r : D × VerifierProgram Unit},
      (cut x).after l₁ = some (.ret r) → (r.2.bind fun _ ↦ .ret true).after l₂ = some (.ret true) →
      Good x (l₁ ++ l₂) → ∃ w, extract x r.1 (commits l₁) = some w ∧ I.rel x w) →
    (∀ x, Resources (I.verifier x) height n 64) →
    (I.argument σ).KnowledgeSound I.rel (cutExtractor σ cut extract) (fsKnowledgeError εmax δ n)

/-- **The BCS transformation keeps completeness**, for every script that always wins: see the
module docstring. -/
def BcsComplete : Prop :=
  ∀ {X : Type} {W : X → Type} (I : Iop X W) (σ : Seeding X) (height n bits : ℕ), bits ≤ 64 →
    σ.Valid → ∀ x, (I.verifier x ≠ .ret true ∧ ∀ k, I.verifier x ≠ .sample k) →
    Resources (I.verifier x) height n bits →
    ∀ script : Script Unit, (I.verifier x).AlwaysAccepts script → ∀ fuel ≤ 2 ^ 64,
    Pr{let v ← (I.argument σ).completenessExperiment script x fuel}[v = false] ≤
      fsCompletenessError height n bits fuel

end Snark

end
