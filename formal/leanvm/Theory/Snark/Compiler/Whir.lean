/-
  Theory.Snark.Compiler.Whir

  The polynomial IOP compiler in WHIR's terms (Arnon, Chiesa, Fenzi, Yogev, ePrint 2024/1586,
  Construction 7.4 and Theorem 7.5): a polynomial commitment scheme whose opening is
  round-by-round sound with a list decoder, the compiled IOP round-by-round knowledge sound with
  WHIR's extractor.
-/

module

public import Theory.Snark.Compiler.Iop
public import Theory.Iop.Interface.WhirSound

/-!
# The compiler in WHIR's terms

`Compiler/Iop.lean` states the compiler with the scheme's *knowledge* contract
(`PolyCommitment.Sound`: the opening's specification ends with the scheme's extractor). WHIR's
compiler (Construction 7.4, Theorem 7.5) asks less of the scheme and builds its extractor itself.
This module states that reading, in the round-by-round language of
`Theory.Iop.Verifier.Knowledge` (`RbrKnowledgeSound`, `RbrSound`: WHIR §3's definitions,
each round's flip probability discounted by its proof of work, consecutive challenges one round).

**A scheme in WHIR's sense** (`PolyCommitment.WhirSound C dec`, `Theory.Iop.Interface.WhirSound`): its opening round-by-round sound for the proximity claim (`ProximityClaim`) with the errors `openingErrors`, its words list decoded by `dec` (`ListDecodes`) into at most `C.listMax μ R` candidates.

**WHIR's extractor** (`whirExtractor`), at a prefix past the root's out-of-domain answer: list
decode the root's word (`dec`), keep the candidates consistent with the out-of-domain claim
(Lemma 7.6), return the unique one if there is exactly one (`oodDecode`); before the answer,
nothing. The reduction's own extractor is the stack itself (its relation is on stacks), followed
by a decoder of witnesses.

**The compiler theorem** (`WhirCompiledKnowledgeSound`): for a scheme in WHIR's sense and a
linear Σ-IOP from no statement (`LinearSigmaIop Unit`) sound as a claim reduction from `Valid` to
its stack claims holding (`ClaimReduction.Sound` after any history with a commitment, entry error
`L`, error `ε` after the grind, the opening's entry error as continuation error), returning fewer
than `C.maxClaims` claims with multiaffine weights, the compiled verifier `compile C P μ R lanes` (the
same construction as `Compiler/Iop.lean`'s) is round-by-round knowledge sound from the empty
history for any relation `Rel` into which a decoder takes every valid stack, with WHIR's extractor
followed by the decoder, and per-round errors (`whirErrors`, after the discount):

* before the out-of-domain answer, `2^-g·C(L, 2)·μ/|E|` with `g = C.oodGrind`, `L = C.listMax μ R`
  (Theorem 7.5's `ε^out`; Schwartz-Zippel over the pairs of the list, the pairs bound in place of
  `L²/2`);
* at the out-of-domain answer, the reduction's entry error `L` (its first round, `ε^piop_1`);
* after it, `ε`, which bounds the reduction's rounds (`ε^piop_i`), the reduction's last round
  merged with the opening's batching challenge (`ε^com`: the reduction's certificate carries the
  opening's entry error `C.entryError μ R C.maxClaims` under its last grind), and the opening's
  rounds (`ε^prx_i`, `C.err ≤ ε`).

It needs every proof of work of the compiled verifier to have at most `64` bits, as the
Fiat-Shamir theorems do. Mutual correlated agreement is not a hypothesis: it is inside the
opening's round-by-round soundness, which the scheme proves (for stacked WHIR, pcs's contract).
One committed stack, as in `Compiler/Iop.lean`.
-/

@[expose] public section

namespace Snark

open Common.Parameters Iop
open Iop (firstWordC)
open Iop.PolyCommitment (oodError)

/-! ## WHIR's extractor -/

/-- **The root and its out-of-domain sample**, the compiled verifier's first part: the scheme's
commitment, then `oodSample`, returning the out-of-domain claim. -/
def rootOod (C : PolyCommitment) (μ R lanes : ℕ) : VerifierProgram StackClaim :=
  (C.commit μ R lanes).bind fun _ ↦ oodSample C.oodGrind μ

open Classical in
/-- **The out-of-domain answer along a history**: where `rootOod` returned along `h`, the claim it
returned, the history up to there and the rest (unique where it exists); `none` before. -/
noncomputable def oodSplit (C : PolyCommitment) (μ R lanes : ℕ) (h : List Ev) :
    Option (StackClaim × List Ev × List Ev) :=
  if hs : ∃ s : StackClaim × List Ev × List Ev,
      h = s.2.1 ++ s.2.2 ∧ (rootOod C μ R lanes).after s.2.1 = some (.ret s.1) then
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
noncomputable def whirExtractor (C : PolyCommitment) (dec : ListDecoder) (μ R lanes : ℕ)
    (h : List Ev) : Option (Column μ) :=
  match oodSplit C μ R lanes h with
  | some (ood, l₁, _) => (firstWordC (commits l₁)).bind fun W ↦ oodDecode dec μ R W ood
  | none => none

/-- **The compiled verifier's per-round errors** (after the discount): before the out-of-domain
answer, the out-of-domain point's `2^-g·C(L, 2)·μ/|E|`; at the answer, the reduction's entry
error `L`; after it, `ε`. -/
noncomputable def whirErrors (C : PolyCommitment) (μ R lanes : ℕ) (L ε : ENNReal) (h : List Ev) :
    ENNReal :=
  match oodSplit C μ R lanes h with
  | none => (2 : ENNReal)⁻¹ ^ C.oodGrind * oodError (C.listMax μ R) μ
  | some (_, _, []) => L
  | some _ => ε

/-! ## The theorems -/

/-- **The compiled IOP is round-by-round knowledge sound in WHIR's sense** (Theorem 7.5), for every
scheme in WHIR's sense: at admissible sizes, a linear Σ-IOP sound from `Valid` to its claims
holding after a commitment, with entry error `L`, error `ε` and the opening's entry error for
`C.maxClaims` claims as continuation error, returning fewer than `C.maxClaims` claims with
multiaffine weights, with `C.err ≤ ε`, an out-of-domain error below `1`, and every proof of work
of the compiled verifier at most `64` bits, compiles to a verifier round-by-round knowledge sound
from the empty history, for every relation `Rel` into which `decode` takes every valid stack, with
WHIR's extractor followed by `decode` and the errors `whirErrors C μ R lanes L ε`. -/
def WhirCompiledKnowledgeSound : Prop :=
  ∀ (C : PolyCommitment) (dec : ListDecoder), C.WhirSound dec → ∀ {μ R : ℕ}, C.Admissible μ R →
    ∀ (lanes : ℕ) (P : LinearSigmaIop Unit) (Valid : Column μ → Prop) (ε L : ENNReal),
      P.Sound (fun h ↦ commits h ≠ []) (fun _ q ↦ Valid q) (StackClaims μ) L ε
        (C.entryError μ R C.maxClaims) →
      (∀ l cs, (P.prog ()).after l = some (.ret cs) →
        cs.length < C.maxClaims ∧ ∀ c ∈ cs, IsMultiaffine μ c.1) →
      C.err ≤ ε → oodError (C.listMax μ R) μ < 1 →
      (∀ l b k, (compile C P μ R lanes).after l = some (.grind b k) → b ≤ 64) →
      ∀ {Wit : Type} (Rel : Wit → Prop) (decode : Column μ → Option Wit),
        (∀ q, Valid q → ∃ w, decode q = some w ∧ Rel w) →
        RbrKnowledgeSound (compile C P μ R lanes) [] Rel (whirErrors C μ R lanes L ε)
          fun h ↦ (whirExtractor C dec μ R lanes h).bind decode

end Snark

end
