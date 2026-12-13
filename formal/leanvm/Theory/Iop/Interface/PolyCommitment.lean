/-
  Theory.Iop.Interface.PolyCommitment

  The interface a polynomial commitment scheme gives a polynomial IOP compiler (`snark`'s
  `Theory.Snark.Compiler.Iop`): one committed stack, the opening of claims on it, list binding
  with an extractor, its round-by-round soundness and its completeness.
-/

module

public import Theory.Iop.Verifier.RoundByRound
public import Theory.Iop.Stack
public import Mathlib.Data.Set.Card

/-!
# Polynomial commitment schemes

A **polynomial commitment scheme** (`PolyCommitment`) commits one stack `q : Column μ`, the values
of a multilinear on the cube, and opens claims on it (`StackClaim`: a weight `w` and a value `t`,
holding of `q` when `Σ_x w(x)·q(x) = t`, `StackClaim.Holds`). Its sizes are the stack's variable
count `μ` and a parameter `R` of the scheme (a rate), at which it is `Admissible`. It gives

* **the commitment** `commit μ R lanes`, at admissible sizes one commitment of the shape
  `rootShape μ R` (height and width of the committed word), a proof carrying the last
  `rootRow μ R lanes` words of a leaf: `lanes` is the polynomial IOP's, the part of the stack it
  fills (`FitsLanes μ lanes q`: the stack holds nothing past it), so the others are zero;
* **the opening** `opening μ R claims` of at most `maxClaims` claims, run after the commitment
  with nothing committed in between: its contract is stated after any history whose only
  commitment is the root (`OnlyRoot`), which is the run's first commitment;
* **the honest prover**: the committed word of a stack (`word`, its commitment script
  `honestCommit`) and the opening's script (`honestOpening`);
* **list binding**: the candidates of a committed word (`cands`), the stacks the commitment binds
  the prover to, at most `listMax μ R` of them, and an extractor `ext` reading, from the history
  `h₀` before the opening and the opening's transcript `l`, a stack;
* **the round-by-round errors**: every group of challenges of the opening is held to `err` after
  its grind, the batching of `J` claims asks the program run before the opening for the entry
  error `entryError μ R J` in its last group of challenges, and the compiler's out-of-domain
  sample of the root grinds `oodGrind` bits.

**Soundness** (`PolyCommitment.Sound`): at admissible sizes the commitment is one commitment of
the root's shape, the candidates of a word are finitely many and at most `listMax μ R`, and the
OOD error `C(L, 2)·μ/|E|` of `L = listMax μ R` candidates (`oodError`) is below `1` and within
`err` after `oodGrind` bits; the batching entry error grows with the number of claims; and the
opening of claims with multiaffine weights is round-by-round knowledge sound for any bad stacks
`Bad`: from the pooled relation (`Pooled`: the root alone, and every bad candidate of its word
violates one of the claims), every group of challenges leaves the invalid state within `err`
after its grind, with entry error `entryError μ R J`, and where the opening accepts in an invalid
state the extractor returns a candidate that is not bad (`ExtractsGood`). Binding is by lists,
not unique: at most one candidate is left only after the out-of-domain sample, which is the
compiler's.

**Completeness** (`PolyCommitment.Complete`): at admissible sizes the commitment is one
commitment of the root's shape, the honest word is well shaped and, of a stack that fits `lanes`,
its leaves start with the zeros the proof leaves out (`word_rowShaped`), and the honest opening of
at most `maxClaims` claims with multilinear weights that hold of `q` makes the opening accept
after any history whose only commitment is `q`'s honest root, whatever the challenges.
-/

@[expose] public section

namespace Iop.PolyCommitment

open Common.Parameters

/-- The OOD error, `C(L, 2)·μ/|E|`: the probability that a uniform point of `E^μ` fails to separate
the multilinear extensions of `L` distinct stacks (Schwartz-Zippel, pair by pair). -/
noncomputable def oodError (L μ : ℕ) : ENNReal := ((L.choose 2 * μ : ℕ) : ENNReal) / Fintype.card E

end Iop.PolyCommitment

namespace Iop

open Common.Parameters
open Iop.PolyCommitment (oodError)
open Iop.Prover (Script)

/-- **The root alone**: the commitments are one word, of height `ht` and width `w`, well
shaped. -/
def OnlyRoot (ht w : ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  cs.length = 1 ∧ ∃ W, cs[0]? = some (ht, w, W) ∧ WellShaped w W

/-- **A polynomial commitment scheme** on one stack: see the module docstring. -/
structure PolyCommitment where
  /-- The sizes `(μ, R)` the contracts hold at. -/
  Admissible : ℕ → ℕ → Prop
  /-- The commitment of a stack of `μ` variables that fits `lanes` (the third argument). -/
  commit : ℕ → ℕ → ℕ → VerifierProgram Unit
  /-- The height and width of the committed word. -/
  rootShape : ℕ → ℕ → ℕ × ℕ
  /-- The words of a leaf of the committed word a proof carries, its last, for a stack that fits
  `lanes` (the third argument); the others are zero. -/
  rootRow : ℕ → ℕ → ℕ → ℕ
  /-- The stack fits `lanes` (the second argument): it holds nothing past them. -/
  FitsLanes : (μ : ℕ) → ℕ → Column μ → Prop
  /-- The opening of the claims. -/
  opening : ℕ → ℕ → List StackClaim → VerifierProgram Unit
  /-- The most claims one opening takes. -/
  maxClaims : ℕ
  /-- The honest prover's committed word of a stack. -/
  word : (μ R : ℕ) → Column μ → Word
  /-- The honest prover's opening of the claims on a stack. -/
  honestOpening : (μ R : ℕ) → Column μ → List StackClaim → Script Unit
  /-- The candidates of a committed word: the stacks it binds the prover to. -/
  cands : (μ R : ℕ) → Word → Set (Column μ)
  /-- The list bound. -/
  listMax : ℕ → ℕ → ℕ
  /-- The extractor: from the claims, the history before the opening and the opening's
  transcript, a stack, or nothing. -/
  ext : (μ R : ℕ) → List StackClaim → List Ev → List Ev → Option (Column μ)
  /-- The entry error the opening of `J` claims asks of the program run before it. -/
  entryError : ℕ → ℕ → ℕ → ENNReal
  /-- The error every group of challenges of the opening is held to after its grind. -/
  err : ENNReal
  /-- The grind before the root's out-of-domain point. -/
  oodGrind : ℕ

namespace PolyCommitment

variable (C : PolyCommitment)

/-- **The honest commitment** of the stack `q`: its word. -/
def honestCommit (μ R : ℕ) (q : Column μ) : Script Unit := Script.commitS (C.word μ R q)

/-- **The honest root** of the stack `q`, as `commits` lists it: the root's shape and `q`'s
word. -/
def honestRoot (μ R : ℕ) (q : Column μ) : ℕ × ℕ × Word :=
  ((C.rootShape μ R).1, (C.rootShape μ R).2, C.word μ R q)

/-- **The pooled relation** the opening starts from, relative to the bad stacks `Bad`: the root
alone, and every bad candidate of its word violates one of the claims. -/
def Pooled (μ R : ℕ) (claims : List StackClaim) (Bad : Column μ → Prop)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  OnlyRoot (C.rootShape μ R).1 (C.rootShape μ R).2 cs ∧ ∀ W, firstWordC cs = some W →
    ∀ q ∈ C.cands μ R W, Bad q → ∃ c ∈ claims, ¬ StackClaim.Holds μ c q

/-- **The extractor finds a good stack** on the history `h`: `h` is `h₀` followed by the opening's
transcript `l`, and the extractor reads from them a candidate of the root's word that is not
bad. -/
def ExtractsGood (μ R : ℕ) (claims : List StackClaim) (Bad : Column μ → Prop) (h₀ h : List Ev) :
    Prop :=
  ∃ l, h = h₀ ++ l ∧ ∃ W, firstWordC (commits h) = some W ∧
    ∃ q, C.ext μ R claims h₀ l = some q ∧ q ∈ C.cands μ R W ∧ ¬ Bad q

/-- **The scheme is sound by list decoding**: see the module docstring. -/
structure Sound : Prop where
  /-- The commitment is one commitment of the root's shape. -/
  commit_eq : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ lanes,
    C.commit μ R lanes = VerifierProgram.readCommitment (C.rootShape μ R).1 (C.rootShape μ R).2
      (C.rootRow μ R lanes)
  /-- Finitely many stacks are candidates of a word. -/
  cands_finite : ∀ {μ R : ℕ} (W : Word), C.Admissible μ R → (C.cands μ R W).Finite
  /-- **The list bound.** -/
  card_cands_le : ∀ {μ R : ℕ} (W : Word), C.Admissible μ R → (C.cands μ R W).ncard ≤ C.listMax μ R
  /-- The OOD error of the list is below `1`. -/
  ood_lt_one : ∀ {μ R : ℕ}, C.Admissible μ R → oodError (C.listMax μ R) μ < 1
  /-- **The OOD row**: the OOD error of the list, after the root's out-of-domain grind, is within
  `err`. -/
  ood_row : ∀ {μ R : ℕ}, C.Admissible μ R →
    (2 : ENNReal)⁻¹ ^ C.oodGrind * oodError (C.listMax μ R) μ ≤ C.err
  /-- The batching entry error grows with the number of claims. -/
  lead_mono : ∀ {μ R J J' : ℕ}, J ≤ J' → C.entryError μ R J ≤ C.entryError μ R J'
  /-- **The opening**, run after any history `h₀`, for multiaffine weights and any bad stacks:
  from the pooled relation, every group of challenges within `err` after its grind, entry error
  `entryError μ R J` for `J` claims, and where it accepts in an invalid state the extractor finds
  a good stack. -/
  opening : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (claims : List StackClaim),
    claims.length ≤ C.maxClaims → (∀ c ∈ claims, IsMultiaffine μ c.1) →
    ∀ (Bad : Column μ → Prop) (h₀ : List Ev),
    Nonempty (Spec (C.opening μ R claims)
      (fun h ↦ h = h₀ ∧ C.Pooled μ R claims Bad (commits h))
      (fun _ h ↦ C.ExtractsGood μ R claims Bad h₀ h) C.err (C.entryError μ R claims.length) 0)

/-- **The scheme is complete**: see the module docstring. -/
structure Complete : Prop where
  /-- The commitment is one commitment of the root's shape. -/
  commit_eq : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ lanes,
    C.commit μ R lanes = VerifierProgram.readCommitment (C.rootShape μ R).1 (C.rootShape μ R).2
      (C.rootRow μ R lanes)
  /-- The honest word is well shaped. -/
  word_wellShaped : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ q : Column μ,
    WellShaped (C.rootShape μ R).2 (C.word μ R q)
  /-- **The honest word fits the root's row**: of a stack that fits `lanes`, every leaf of the
  honest word starts with the zeros the proof leaves out (`RowShaped`). -/
  word_rowShaped : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (lanes : ℕ) (q : Column μ),
    C.FitsLanes μ lanes q → RowShaped (C.rootShape μ R).2 (C.rootRow μ R lanes) (C.word μ R q)
  /-- **The honest opening** of at most `maxClaims` claims with multilinear weights that hold of
  `q` is accepted after any history whose only commitment is `q`'s honest root, whatever the
  challenges. -/
  opening : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (q : Column μ) (claims : List StackClaim),
    claims.length ≤ C.maxClaims → (∀ c ∈ claims, StackClaim.Holds μ c q) →
    (∀ c ∈ claims, IsMultilinearFn μ c.1) → ∀ (chal : List Ev → E) (h : List Ev),
    commits h = [C.honestRoot μ R q] →
    (C.opening μ R claims).interact chal (C.honestOpening μ R q claims) h = some ()

end PolyCommitment

end Iop

end
