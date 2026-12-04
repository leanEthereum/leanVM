module

public import Zkvm.Cost.Extractor.CompiledEntry
public import Zkvm.Cost.Price.Extractor.AsmNodes
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Compiled prices: the transcript's and the descent's bounds

The bounds of the compiled extractor's parts that the transcript's index and the descent provide,
on the arguments `extractFD` passes from the empty dictionary (`N` queries, `N ≤ 2^128`):

* the forward index `fwdIndexD` and the transcript's index `transcriptIndexD`: linear in `N`;
* a preimage lookup on that index: `preimageInM len` (`AsmNodes.lean`);
* the descent `descTraceF` with erasure decoding: `C·μ·2^μ + C₀` on an admissible shape, a
  trace and words of its shape (`TraceShaped`, `WordsShaped`);
* the stack `stackA`: `C·μ·2^μ + C₀` on an admissible shape;
* the constant tables `hatTable`, `derivConsts`.

`LinkParts` collects them, its constants named; the extractor's total
(`LinkAsmEntry.lean`) takes an instance.
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram

open LeanVM.Ram.Extractor LeanVM.Semantics LeanVM.Protocol _root_.Pcs Pcs.Whir.Fast Common
open LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

/-- The trace's levels from `i` on fit the shape `(μ, ρ)`: each level within the shape's levels,
its rounds at most `ℓ_i` (`lvC`), its high part or final polynomial at most `64` coefficients. -/
def TraceShaped (μ ρ : ℕ) : Whir.Sound.WhirTrace → ℕ → Prop
  | .final rounds folded, i => i < (Whir.Params.levelsOf μ ρ).length ∧
      rounds.length ≤ (Whir.Sound.lvC μ ρ i).2.2.1 ∧ folded.length ≤ 64
  | .mid rounds high rest, i => i < (Whir.Params.levelsOf μ ρ).length ∧
      rounds.length ≤ (Whir.Sound.lvC μ ρ i).2.2.1 ∧ high.length ≤ 64 ∧
      TraceShaped μ ρ rest (i + 1)

/-- The words' rows fit the shape: row `x` of word `i` has at most `2^ℓ_i` entries. -/
def WordsShaped (μ ρ : ℕ) (words : List Whir.Sound.AV) : Prop :=
  ∀ i x, ((words.getD i #[]).getD x #[]).size ≤ 2 ^ (Whir.Sound.lvC μ ρ i).2.2.1

/-- **The transcript's and the descent's bounds**, constants named. -/
structure LinkParts (cFwd cFwd₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables : ℕ) : Prop where
  /-- The forward index from the empty dictionary. -/
  fwd : ∀ qs : List (PermutationQuery KeccakState × KeccakState), qs.length ≤ 2 ^ 128 →
    fwdIndexDC.price qs Cost.Ram.Dict.empty ≤ cFwd * qs.length + cFwd₀
  /-- The transcript's index on the forward index, at a lookup cap of at most `512` bytes. -/
  index : ∀ (qs : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ),
    qs.length ≤ 2 ^ 128 → L ≤ 512 →
    transcriptIndexDC.price qs L (fwdIndexD qs Cost.Ram.Dict.empty) ≤ cIdx * qs.length + cIdx₀
  /-- A preimage lookup on that index. -/
  preimage : ∀ (qs : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ) (dg : Digest256)
    (len : ℕ), qs.length ≤ 2 ^ 128 → L ≤ 512 →
    preimageInDC.price (transcriptIndexD qs L (fwdIndexD qs Cost.Ram.Dict.empty)) dg len ≤
      preimageInM len
  /-- The descent with erasure decoding, on an admissible shape, a trace and words of its
  shape. -/
  desc : ∀ (μ ρ : ℕ) (words : List Whir.Sound.AV) (tr : Whir.Sound.WhirTrace),
    Pcs.Parameters.Whir.Admissible μ ρ → TraceShaped μ ρ tr 0 → WordsShaped μ ρ words →
    descTraceFC.price (erasureDecWith Prover.hatTable derivConsts)
        (fun n d m a a₁ ↦
          finishFC.lam0.price Prover.hatTable derivConsts n d m a a₁ + Price.capture 2)
        Prover.hatTable μ ρ words tr 0 ≤ cDesc * μ * 2 ^ μ + cDesc₀
  /-- The stack, on an admissible shape. -/
  stack : ∀ (μ ρ : ℕ) (v : Whir.Sound.AV), Pcs.Parameters.Whir.Admissible μ ρ →
    stackAC.price μ v ≤ cStack * μ * 2 ^ μ + cStack₀
  /-- The constant tables. -/
  tables : hatTableC.price + derivConstsC.price ≤ cTables

end

end LeanVM.Ram.Price.Ext
