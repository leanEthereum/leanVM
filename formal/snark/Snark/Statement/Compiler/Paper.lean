/-
  Snark.Statement.Compiler.Paper

  The polynomial IOP compiler in WHIR's terms (Arnon, Chiesa, Fenzi, Yogev, ePrint 2024/1586,
  Construction 7.4 and Theorem 7.5): a polynomial commitment scheme whose opening is
  round-by-round sound with a list decoder, the compiled IOP round-by-round knowledge sound with
  WHIR's extractor, and the agreement of that extractor with the scheme's on good runs.
-/

module

public import Snark.Statement.Compiler.Iop
public import Common.Statement.Verifier.Knowledge

/-!
# The compiler in WHIR's terms

`Compiler/Iop.lean` states the compiler with the scheme's *knowledge* contract
(`PolyCommitment.Sound`: the opening's specification ends with the scheme's extractor). WHIR's
compiler (Construction 7.4, Theorem 7.5) asks less of the scheme and builds its extractor itself.
This module states that reading, in the round-by-round language of
`Common.Statement.Verifier.Knowledge` (`RbrKnowledgeSound`, `RbrSound`: WHIR §3's definitions,
each round's flip probability discounted by its proof of work, consecutive challenges one round).

**A scheme in WHIR's sense** (`PolyCommitment.PaperSound C dec`): its commitment is one
commitment of the root's shape; `dec` is a list decoder of the committed words (`ListDecodes`:
`dec μ R W` lists the candidates `C.cands μ R W`, the codewords within the proximity bound, by
any means, unbounded and noncomputable allowed), and the list has at most `C.listMax μ R` members
(list decodability, WHIR Definition 3.2); the batching lead grows with the number of claims; the
opening draws a challenge before it accepts; and the opening of claims with multiaffine weights,
after any history whose only commitment is the root, is **round-by-round sound** (no extractor)
for the proximity claim (`ProximityClaim`: some candidate of the root's word satisfies every
claim, WHIR's `Δ(f, CRS[…]) ≤ δ`), with errors `openingErrors`: the lead `C.lead μ R J` on its
first round (the batching challenge, which the compiled verifier draws in the reduction's last
round), `C.err` on every other, each after its proof of work's discount.

**WHIR's extractor** (`paperExtractor`), at a prefix past the root's out-of-domain answer: list
decode the root's word (`dec`), keep the candidates consistent with the out-of-domain claim
(Lemma 7.6), return the unique one if there is exactly one (`oodDecode`); before the answer,
nothing. The reduction's own extractor is the stack itself (its relation is on stacks), followed
by a decoder of witnesses.

**The compiler theorem** (`PaperCompiledKnowledgeSound`): for a scheme in WHIR's sense and a
reduction round-by-round knowledge sound for `Valid` (`Reduction.Sound`, error `ε` after the
grind, lead `L`), the compiled verifier `compile C P μ R` (the same construction as
`Compiler/Iop.lean`'s) is round-by-round knowledge sound from the empty history for any relation
`Rel` into which a decoder takes every valid stack, with WHIR's extractor followed by the
decoder, and per-round errors (`paperErrors`, after the discount):

* before the out-of-domain answer, `2^-g·C(L, 2)·μ/|E|` with `g = C.oodGrind`, `L = C.listMax μ R`
  (Theorem 7.5's `ε^out`; Schwartz-Zippel over the pairs of the list, the pairs bound in place of
  `L²/2`);
* at the out-of-domain answer, the reduction's lead `L` (its first round, `ε^piop_1`);
* after it, `ε`, which bounds the reduction's rounds (`ε^piop_i`), the reduction's last round
  merged with the opening's batching challenge (`ε^com`: the reduction's certificate carries the
  opening's lead `C.lead μ R C.maxClaims` under its last grind), and the opening's rounds
  (`ε^prx_i`, `C.err ≤ ε`).

It needs every proof of work of the compiled verifier to have at most `64` bits, as the
Fiat-Shamir theorems do. Mutual correlated agreement is not a hypothesis: it is inside the
opening's round-by-round soundness, which the scheme proves (for stacked WHIR, pcs's contract).
One committed stack, as in `Compiler/Iop.lean`.

**The extractors agree** (`ExtractorsAgree`): on a run of the compiled verifier past the point
`h₀` where `openingClaims` returned the claims `cs ++ [ood]`, if the scheme's extractor finds
there a candidate of the root's word consistent with the out-of-domain claim (the postcondition of
`PolyCommitment.Sound`'s opening contract, `ExtractsGood`, for the bad stacks those violating
`ood`, which the contract gives wherever the opening accepts in its doom: from the root alone the
pooled relation for those bad stacks holds, `ood` being one of the claims), and at most one
candidate is consistent with `ood` (the out-of-domain point separated the list), then the
composed extractor of `Compiler/Iop.lean` (`compiledExtractor`, the scheme's) returns WHIR's
extractor's stack.
-/

@[expose] public section

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front (firstWordC oodError oodClaim)

/-! ## A polynomial commitment scheme in WHIR's sense -/

/-- **A list decoder** of committed words: at sizes `(μ, R)`, the stacks a word decodes to. -/
abbrev ListDecoder : Type := (μ R : ℕ) → Word → List (Column μ)

namespace PolyCommitment

variable (C : PolyCommitment)

/-- **`dec` list decodes the scheme's words**: at admissible sizes, the stacks `dec μ R W` lists
are the candidates of `W`. -/
def ListDecodes (dec : ListDecoder) : Prop :=
  ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (W : Word) (q : Column μ), q ∈ dec μ R W ↔ q ∈ C.cands μ R W

/-- **The proximity claim** of an opening of `claims` after the history `h₀`: some candidate of
the root's word satisfies every claim. -/
def ProximityClaim (μ R : ℕ) (claims : List StackClaim) (h₀ : List Ev) : Prop :=
  ∃ W, firstWordC (commits h₀) = some W ∧ ∃ q ∈ C.cands μ R W, ∀ c ∈ claims, StackClaim.Holds μ c q

open Classical in
/-- **The opening's per-round errors**, for `J` claims: the lead `C.lead μ R J` on the round
starting the opening, `C.err` on every other. -/
noncomputable def openingErrors (μ R J : ℕ) (l : List Ev) : ENNReal :=
  if l = [] then C.lead μ R J else C.err

/-- **A polynomial commitment scheme in WHIR's sense**, with the list decoder `dec`: see the
module docstring. -/
structure PaperSound (dec : ListDecoder) : Prop where
  /-- The commitment is one commitment of the root's shape. -/
  commit_eq : ∀ {μ R : ℕ}, C.Admissible μ R →
    C.commit μ R = VerifierProgram.readCommitment (C.rootShape μ R).1 (C.rootShape μ R).2
  /-- `dec` list decodes the words. -/
  decodes : C.ListDecodes dec
  /-- **List decodability**: at most `listMax μ R` candidates. -/
  card_cands_le : ∀ {μ R : ℕ} (W : Word), C.Admissible μ R → (C.cands μ R W).ncard ≤ C.listMax μ R
  /-- The batching lead grows with the number of claims. -/
  lead_mono : ∀ {μ R J J' : ℕ}, J ≤ J' → C.lead μ R J ≤ C.lead μ R J'
  /-- The opening draws a challenge before it accepts. -/
  opening_samples : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (claims : List StackClaim) (l : List Ev),
    (C.opening μ R claims).after l = some (.ret ()) → ∃ c, Ev.sample c ∈ l
  /-- **The opening is round-by-round sound** for the proximity claim, after any history whose
  only commitment is the root, for at most `maxClaims` claims with multiaffine weights. -/
  opening : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (claims : List StackClaim),
    claims.length ≤ C.maxClaims → (∀ c ∈ claims, IsMultiaffine μ c.1) → ∀ h₀ : List Ev,
    OnlyRoot (C.rootShape μ R).1 (C.rootShape μ R).2 (commits h₀) →
    RbrSound (C.opening μ R claims) h₀ (C.ProximityClaim μ R claims h₀)
      (C.openingErrors μ R claims.length)

end PolyCommitment

/-! ## WHIR's extractor -/

/-- **The root and its out-of-domain sample**, the compiled verifier's first part: the scheme's
commitment, then `oodSample`, returning the out-of-domain claim. -/
def rootOod (C : PolyCommitment) (μ R : ℕ) : VerifierProgram StackClaim :=
  (C.commit μ R).bind fun _ ↦ oodSample C.oodGrind μ

open Classical in
/-- **The out-of-domain answer along a history**: where `rootOod` returned along `h`, the claim it
returned, the history up to there and the rest (unique where it exists); `none` before. -/
noncomputable def oodSplit (C : PolyCommitment) (μ R : ℕ) (h : List Ev) :
    Option (StackClaim × List Ev × List Ev) :=
  if hs : ∃ s : StackClaim × List Ev × List Ev,
      h = s.2.1 ++ s.2.2 ∧ (rootOod C μ R).after s.2.1 = some (.ret s.1) then
    some hs.choose
  else none

open Classical in
/-- **The decoded candidate consistent with a claim** (WHIR Lemma 7.6): the stack of the list
`dec μ R W` that satisfies the claim `c`, if exactly one does. -/
noncomputable def oodDecode (dec : ListDecoder) (μ R : ℕ) (W : Word) (c : StackClaim) :
    Option (Column μ) :=
  if hu : ∃! q, q ∈ dec μ R W ∧ StackClaim.Holds μ c q then some hu.exists.choose else none

/-- **WHIR's extractor** (Theorem 7.5) on a prefix `h`: past the out-of-domain answer, the
decoded candidate of the root's word consistent with the out-of-domain claim; before it,
nothing. -/
noncomputable def paperExtractor (C : PolyCommitment) (dec : ListDecoder) (μ R : ℕ)
    (h : List Ev) : Option (Column μ) :=
  match oodSplit C μ R h with
  | some (ood, l₁, _) => (firstWordC (commits l₁)).bind fun W ↦ oodDecode dec μ R W ood
  | none => none

/-- **The compiled verifier's per-round errors** (after the discount): before the out-of-domain
answer, the out-of-domain point's `2^-g·C(L, 2)·μ/|E|`; at the answer, the reduction's lead `L`;
after it, `ε`. -/
noncomputable def paperErrors (C : PolyCommitment) (μ R : ℕ) (L ε : ENNReal) (h : List Ev) :
    ENNReal :=
  match oodSplit C μ R h with
  | none => (2 : ENNReal)⁻¹ ^ C.oodGrind * oodError (C.listMax μ R) μ
  | some (_, _, []) => L
  | some _ => ε

/-! ## The theorems -/

/-- **The compiled IOP is round-by-round knowledge sound in WHIR's sense** (Theorem 7.5), for every
scheme in WHIR's sense: at admissible sizes, a reduction sound for `Valid` with error `ε`, lead
`L` and the opening's lead for `C.maxClaims` claims after it, with `C.err ≤ ε`, an out-of-domain
error below `1`, and every proof of work of the compiled verifier at most `64` bits, compiles to a
verifier round-by-round knowledge sound from the empty history, for every relation `Rel` into
which `decode` takes every valid stack, with WHIR's extractor followed by `decode` and the errors
`paperErrors C μ R L ε`. -/
def PaperCompiledKnowledgeSound : Prop :=
  ∀ (C : PolyCommitment) (dec : ListDecoder), C.PaperSound dec → ∀ {μ R : ℕ}, C.Admissible μ R →
    ∀ (P : Reduction) (Valid : Column μ → Prop) (ε L : ENNReal),
      P.Sound C.maxClaims μ Valid ε L (C.lead μ R C.maxClaims) → C.err ≤ ε →
      oodError (C.listMax μ R) μ < 1 →
      (∀ l b k, (compile C P μ R).after l = some (.grind b k) → b ≤ 64) →
      ∀ {Wit : Type} (Rel : Wit → Prop) (decode : Column μ → Option Wit),
        (∀ q, Valid q → ∃ w, decode q = some w ∧ Rel w) →
        RbrKnowledgeSound (compile C P μ R) [] Rel (paperErrors C μ R L ε)
          fun h ↦ (paperExtractor C dec μ R h).bind decode

/-- **The extractors agree on good runs**, for every sound scheme and every list decoder of its
words: where `openingClaims` returned `cs ++ [ood]` at `h₀`, and on the run `h₀ ++ l` the scheme's
extractor finds a candidate of the root's word consistent with `ood` (`ExtractsGood` for the bad
stacks violating `ood`), of which there is at most one, the composed extractor
(`compiledExtractor`) and WHIR's extractor (`paperExtractor`) return the same stack. -/
def ExtractorsAgree : Prop :=
  ∀ (C : PolyCommitment), C.Sound → ∀ (dec : ListDecoder), C.ListDecodes dec →
    ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (P : Reduction) (cs : List StackClaim) (ood : StackClaim)
      (h₀ l : List Ev),
      (openingClaims C P μ R).after h₀ = some (.ret (cs ++ [ood])) →
      C.ExtractsGood μ R (cs ++ [ood]) (fun q ↦ ¬ StackClaim.Holds μ ood q) h₀ (h₀ ++ l) →
      (∀ W, firstWordC (commits h₀) = some W → ∀ q ∈ C.cands μ R W, ∀ q' ∈ C.cands μ R W,
        StackClaim.Holds μ ood q → StackClaim.Holds μ ood q' → q = q') →
      compiledExtractor C P μ R (h₀ ++ l) = paperExtractor C dec μ R (h₀ ++ l)

end LeanVM.Protocol.Compiler

end
