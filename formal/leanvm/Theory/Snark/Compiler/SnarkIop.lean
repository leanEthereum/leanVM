/-
  Theory.Snark.Compiler.SnarkIop

  The SNARK of a polynomial IOP (an announcement, then the compiled IOP) as an interactive oracle
  proof in WHIR's terms: its round-by-round knowledge soundness with WHIR's extractor, the
  agreement of the scheme's extractor with WHIR's on good runs, and the argument's knowledge
  soundness for an extractor reading the program's cut, through the BCS transformation.
-/

module

public import Theory.Snark.Compiler.Whir
public import Theory.Snark.Compiler.Bcs
public import Theory.Iop.Interface.ExtractorAgrees

/-!
# The SNARK of a polynomial IOP in WHIR's terms

A SNARK-ready polynomial IOP (`SnarkPiop`, `Compiler/Snark.lean`) runs an announcement, then the IOP compiled with a scheme `C` with its check after the opening (`compileChecked`). With an honest prover it is an IOP (`SnarkPiop.toIop`), whose argument is the SNARK's. The check fails or returns (`SnarkPiop.Sound`), so it only rejects more: the theorems below hold as for the IOP compiled without it.

**A challenge-free announcement** (`ReadsOnly`): the announcement reads scalars and checks proofs of work only; it draws no challenge, commits nothing and opens nothing, so it is no round.

**WHIR's extractor after the announcement** (`SnarkPiop.whirExt`): where the announcement returned `a` along the history (`SnarkPiop.annSplit`), WHIR's extractor (`whirExtractor`) on the rest, at `a`'s sizes, then the decoder; the errors (`SnarkPiop.whirErrs`) are `whirErrors` on the rest, `0` during the announcement.

**The scheme's extractor finds a witness** (`SnarkPiop.SchemeWitness`): past the announcement `a` and the compiled IOP of the linear Σ-IOP (`SnarkPiop.lsi`) up to the opening, returning the claims `cs`, the scheme's extractor (`PolyCommitment.ext`) on the claims, the history before the opening and the opening's transcript returns a stack that decodes to a witness.

For a scheme ready for WHIR's compiler with its extractor (`PolyCommitment.WhirReady C dec`), `C.err ≤ ε` and the IOP SNARK-ready for `C` with error `ε` (`SnarkPiop.Sound`: the linear Σ-IOPs sound as claim reductions with an entry error `L ≤ ε` and the opening's entry error as continuation error, returning fewer than `C.maxClaims` claims with multiaffine weights):

* `SnarkIopKnowledgeSound` (WHIR Theorem 7.5 past an announcement): the IOP is round-by-round knowledge sound (`Iop.KnowledgeSound`) with WHIR's extractor after the announcement and the errors `whirErrs ε ε`, all within `ε`, for proofs of work of at most `64` bits;
* `SnarkIopAgrees`: the scheme's extractor agrees with WHIR's on good runs (`Iop.AgreesAfter`, good runs `SchemeWitness`, every group within `ε`): from the out-of-domain answer at which WHIR's extractor first finds a witness, the reduction refutes nothing and the opening, by the scheme's agreement (`PolyCommitment.ExtractorAgrees`) for the out-of-domain claim, returns in an invalid state only where the scheme's extractor returns WHIR's stack;
* `SnarkArgumentKnowledgeSound`: for a valid seeding, programs of cost `n` grinding at most `64` bits, and a cut of the program available within `δ` (`CutAvailable`) whose extractor returns a witness where the scheme's extractor does on the whole run, the SNARK's argument is knowledge sound for that extractor with the bound `fsKnowledgeError ε δ n` (`ExtractorTransfer`).
-/

@[expose] public section

namespace Snark

open Common.Parameters Iop
open Iop.PolyCommitment (oodError)
open Iop.Prover (Script)

/-- **A program that reads scalars and checks proofs of work only**: no challenge, no commitment,
no opening. -/
inductive ReadsOnly {α : Type} : VerifierProgram α → Prop where
  | ret (a : α) : ReadsOnly (.ret a)
  | fail : ReadsOnly .fail
  | read {k : E → VerifierProgram α} : (∀ x, ReadsOnly (k x)) → ReadsOnly (.read k)
  | grind (bits : ℕ) {k : VerifierProgram α} : ReadsOnly k → ReadsOnly (.grind bits k)

namespace SnarkPiop

variable (S : SnarkPiop) (C : PolyCommitment)

/-- **The IOP of the SNARK** with the scheme `C` and an honest prover. -/
def toIop (prover : (x : S.Statement) → S.Witness x → Script Unit) :
    Iop S.Statement S.Witness :=
  ⟨S.program C, prover, S.Relation⟩

open Classical in
/-- **The announcement along a history**: where the announcement returned along `h`, its value,
the history up to there and the rest (unique where it exists); `none` before. -/
noncomputable def annSplit (x : S.Statement) (h : List Ev) :
    Option (S.Announcement × List Ev × List Ev) :=
  if hs : ∃ s : S.Announcement × List Ev × List Ev,
      h = s.2.1 ++ s.2.2 ∧ (S.announce x).after s.2.1 = some (.ret s.1) then
    some hs.choose
  else none

/-- **WHIR's extractor after the announcement**, then the decoder. -/
noncomputable def whirExt (dec : ListDecoder) (x : S.Statement) (h : List Ev) :
    Option (S.Witness x) :=
  match S.annSplit x h with
  | some (a, _, l) =>
    (whirExtractor C dec (S.stackLog x a) (S.rate x a) (S.lanes x a) l).bind (S.decode x a)
  | none => none

/-- **The errors after the announcement**: `whirErrors` on the rest, `0` during the
announcement. -/
noncomputable def whirErrs (L ε : ENNReal) (x : S.Statement) (h : List Ev) : ENNReal :=
  match S.annSplit x h with
  | some (a, _, l) => whirErrors C (S.stackLog x a) (S.rate x a) (S.lanes x a) L ε l
  | none => 0

/-- **The scheme's extractor finds a witness on the run `h`**: see the module docstring. -/
def SchemeWitness (x : S.Statement) (h : List Ev) : Prop :=
  ∃ (a : S.Announcement) (cs : List StackClaim) (l₀ l' l : List Ev), h = l₀ ++ l' ++ l ∧
    (S.announce x).after l₀ = some (.ret a) ∧
    (openingClaims C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)).after l' =
      some (.ret cs) ∧
    ∃ q w, C.ext (S.stackLog x a) (S.rate x a) cs (l₀ ++ l') l = some q ∧
      S.decode x a q = some w ∧ S.Relation x w

end SnarkPiop

/-- **The SNARK's IOP is round-by-round knowledge sound in WHIR's sense**: see the module
docstring. -/
def SnarkIopKnowledgeSound : Prop :=
  ∀ (S : SnarkPiop) (C : PolyCommitment) (dec : ListDecoder) (ε : ENNReal), C.WhirReady dec →
    C.err ≤ ε → S.Sound C ε → (∀ x, ReadsOnly (S.announce x)) →
    (∀ x l b k, (S.program C x).after l = some (.grind b k) → b ≤ 64) →
    ∀ prover, (S.toIop C prover).KnowledgeSound (S.whirErrs C ε ε) (S.whirExt C dec)

/-- **The scheme's extractor agrees with WHIR's on good runs**: see the module docstring. -/
def SnarkIopAgrees : Prop :=
  ∀ (S : SnarkPiop) (C : PolyCommitment) (dec : ListDecoder) (ε : ENNReal), C.WhirReady dec →
    C.err ≤ ε → S.Sound C ε → (∀ x, ReadsOnly (S.announce x)) →
    ∀ prover, (S.toIop C prover).AgreesAfter (S.whirExt C dec) (S.SchemeWitness C) ε

/-- **The SNARK's argument is knowledge sound for an extractor of its cut** that returns a witness
where the scheme's extractor does: see the module docstring. -/
def SnarkArgumentKnowledgeSound : Prop :=
  ∀ (S : SnarkPiop) (C : PolyCommitment) (dec : ListDecoder) {D : Type}
    (cut : S.Statement → VerifierProgram (D × VerifierProgram Unit))
    (extract : (x : S.Statement) → D → List (ℕ × ℕ × Word) → Option (S.Witness x))
    (ε δ : ENNReal) (height n : ℕ),
    C.WhirReady dec → C.err ≤ ε → S.Sound C ε → (∀ x, ReadsOnly (S.announce x)) →
    S.seeding.Valid → (∀ x, Resources (S.program C x) height n 64) →
    (∀ x, S.program C x = (cut x).bind fun r ↦ r.2.bind fun _ ↦ .ret true) →
    (S.argument C).CutAvailable cut δ →
    (∀ {x : S.Statement} {l₁ l₂ : List Ev} {r : D × VerifierProgram Unit},
      (cut x).after l₁ = some (.ret r) → (r.2.bind fun _ ↦ .ret true).after l₂ = some (.ret true) →
      S.SchemeWitness C x (l₁ ++ l₂) → ∃ w, extract x r.1 (commits l₁) = some w ∧ S.Relation x w) →
    (S.argument C).KnowledgeSoundVcv S.Relation (cutExtractor S.seeding cut extract)
      (fsKnowledgeError ε δ n)

end Snark

end
