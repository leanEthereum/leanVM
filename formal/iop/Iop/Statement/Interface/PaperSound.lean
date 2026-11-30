/-
  Iop.Statement.Interface.PaperSound

  A polynomial commitment scheme in WHIR's terms (Arnon, Chiesa, Fenzi, Yogev, ePrint 2024/1586,
  Construction 7.4): its opening round-by-round sound for the proximity claim, its words list
  decoded.
-/

module

public import Iop.Statement.Interface.PolyCommitment
public import Iop.Statement.Verifier.Knowledge

/-!
# A polynomial commitment scheme in WHIR's sense

`PolyCommitment.Sound` is the scheme's *knowledge* contract: the opening's specification ends with the scheme's extractor. WHIR's compiler (Construction 7.4, Theorem 7.5) asks less of the scheme and builds its extractor itself; this module states what it asks, in the round-by-round language of `Iop.Statement.Verifier.Knowledge` (`RbrSound`: WHIR §3's definition, each round's flip probability discounted by its proof of work, consecutive challenges one round).

**A scheme in WHIR's sense** (`PolyCommitment.PaperSound C dec`): its commitment is one commitment of the root's shape; `dec` is a list decoder of the committed words (`ListDecodes`: `dec μ R W` lists the candidates `C.cands μ R W`, the codewords within the proximity bound, by any means, unbounded and noncomputable allowed), and the list has at most `C.listMax μ R` members (list decodability, WHIR Definition 3.2); the batching lead grows with the number of claims; the opening draws a challenge before it accepts; and the opening of claims with multiaffine weights, after any history whose only commitment is the root, is **round-by-round sound** (no extractor) for the proximity claim (`ProximityClaim`: some candidate of the root's word satisfies every claim, WHIR's `Δ(f, CRS[…]) ≤ δ`), with errors `openingErrors`: the lead `C.lead μ R J` on its first round (the batching challenge, which the compiled verifier draws in the reduction's last round), `C.err` on every other, each after its proof of work's discount.
-/

@[expose] public section

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front (firstWordC)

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

end LeanVM.Protocol.Compiler

end
