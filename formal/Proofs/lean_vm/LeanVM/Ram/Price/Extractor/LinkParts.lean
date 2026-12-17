module

public import LeanVM.Ram.Extractor.CompiledEntry
public import LeanVM.Ram.Price.Extractor.AsmNodes

/-!
# Compiled prices: the transcript's and the descent's bounds

The bounds of the compiled extractor's parts that the transcript's index and the descent provide,
on the arguments `extractFDL` passes from the empty dictionary (`N` queries, `N ≤ 2^128`):

* the transcript's replay with its bookings (`replayF0D`), its paths' inputs' index
  (`inpIndexD`) and its preimage index (`preIndexD`): linear in `N`;
* a preimage lookup on that index: `preimageInM len` (`AsmNodes.lean`);
* the descent `descTraceFL` with erasure decoding, its first `kn < 2^64` rounds known:
  `C·μ·2^μ + C₀` on an admissible shape, a trace and words of its shape (`TraceShaped`,
  `WordsShaped`);
* the stack `stackA`: `C·μ·2^μ + C₀` on an admissible shape;
* the constant tables `hatTable`, `derivConsts`.

`LinkParts` collects them, its constants named; the extractor's total
(`LinkAsmEntry.lean`) takes an instance.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Extractor LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction.AS.Direct Common
open LeanVM.Ram.Auto.LeanVM.Extraction.AS.Direct

@[expose] public section

/-- The trace's levels from `i` on fit the shape `(μ, ρ)`: each level within the shape's levels,
its rounds at most `ℓ_i` (`lvC`), its final polynomial at most `64` coefficients. -/
def TraceShaped (μ ρ : ℕ) : Whir.Sound.WhirTrace → ℕ → Prop
  | .final rounds folded, i => i < (Whir.Params.certsOf μ ρ).length ∧
      rounds.length ≤ (Whir.Sound.lvC μ ρ i).2.2.1 ∧ folded.length ≤ 64
  | .mid rounds rest, i => i < (Whir.Params.certsOf μ ρ).length ∧
      rounds.length ≤ (Whir.Sound.lvC μ ρ i).2.2.1 ∧ TraceShaped μ ρ rest (i + 1)

/-- The words' rows fit the shape: row `x` of word `i` has at most `2^ℓ_i` entries. -/
def WordsShaped (μ ρ : ℕ) (words : List Whir.Sound.AV) : Prop :=
  ∀ i x, ((words.getD i #[]).getD x #[]).size ≤ 2 ^ (Whir.Sound.lvC μ ρ i).2.2.1

/-- **The transcript's replay** from the empty dictionary, its `F` answers booked (`replayF0D`):
the dictionary and its paths' count. -/
abbrev replayedD (qs : List (PermutationQuery KeccakState × KeccakState)) : Ram.Dict × ℕ :=
  replayF0D qs (replayInitD Ram.Dict.empty).1 (replayInitD Ram.Dict.empty).2

/-- The replay with its paths' inputs indexed (`inpIndexD`). -/
abbrev indexedD (qs : List (PermutationQuery KeccakState × KeccakState)) : Ram.Dict :=
  inpIndexD (replayedD qs).2 (replayedD qs).1

/-- **The transcript's and the descent's bounds**, constants named. -/
structure LinkParts (cInp cInp₀ cRep cRep₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables : ℕ) :
    Prop where
  /-- The paths' inputs' index on the replay. -/
  inp : ∀ qs : List (PermutationQuery KeccakState × KeccakState), qs.length ≤ 2 ^ 128 →
    inpIndexDC.price (replayedD qs).2 (replayedD qs).1 ≤ cInp * qs.length + cInp₀
  /-- The transcript's replay, its root and its queries with their bookings. -/
  replay : ∀ qs : List (PermutationQuery KeccakState × KeccakState), qs.length ≤ 2 ^ 128 →
    replayInitD.c0.price Ram.Dict.empty +
      replayF0D.c0.price qs (replayInitD Ram.Dict.empty).1 (replayInitD Ram.Dict.empty).2 ≤
        cRep * qs.length + cRep₀
  /-- The preimage index on the indexed replay, at a lookup cap of at most `512` bytes. -/
  index : ∀ (qs : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ),
    qs.length ≤ 2 ^ 128 → L ≤ 512 →
    preIndexD.c0.price L (replayedD qs).2 (indexedD qs) ≤ cIdx * qs.length + cIdx₀
  /-- A preimage lookup on that index. -/
  preimage : ∀ (qs : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ) (dg : Digest256)
    (len : ℕ), qs.length ≤ 2 ^ 128 → L ≤ 512 →
    preimageInDC.price (preIndexD L (replayedD qs).2 (indexedD qs)) dg len ≤ preimageInM len
  /-- The descent with erasure decoding and the first `kn` rounds known, on an admissible
  shape, a trace and words of its shape. -/
  desc : ∀ (μ ρ : ℕ) (words : List Whir.Sound.AV) (kn : ℕ) (tr : Whir.Sound.WhirTrace),
    kn < 2 ^ 64 → LeanVM.Parameters.Whir.Admissible μ ρ → TraceShaped μ ρ tr 0 →
    WordsShaped μ ρ words →
    descTraceFLC.price (erasureDecWith Prover.hatTable derivConsts)
        (fun n d m a a₁ ↦
          finishFLC.lam0.price Prover.hatTable derivConsts n d m a a₁ + Price.capture 2)
        Prover.hatTable μ ρ words kn tr 0 ≤ cDesc * μ * 2 ^ μ + cDesc₀
  /-- The stack, on an admissible shape. -/
  stack : ∀ (μ ρ : ℕ) (v : Whir.Sound.AV), LeanVM.Parameters.Whir.Admissible μ ρ →
    stackAC.price μ v ≤ cStack * μ * 2 ^ μ + cStack₀
  /-- The constant tables. -/
  tables : hatTableC.price + derivConstsC.price ≤ cTables

end

end LeanVM.Ram.Price.Ext
