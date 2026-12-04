module

public import Zkvm.Cost.Price.Extractor.LinkTranscript
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Compiled prices: the transcript's parts from the empty dictionary

The transcript's bounds on the arguments the extractor passes (`LinkParts`'s fields `fwd`,
`index` and `preimage`): `N ≤ 2^128` queries from the empty dictionary, a lookup cap `L ≤ 512`.
The values then stay below `2^1600` and the counts and lengths below `2 + rate·N < 2^188`
(`Tr.Vals`), the paths extend their parents by a block and the preimage table names paths of
at most a block more than the length it is read at (`Tr.PathsOK`, `Tr.PreOK`, from the replay's
invariant `WF`):

* **`fwdIndexD_empty_price_le`**: `22537·N + 54`;
* **`transcriptIndexD_empty_price_le`**: on the forward index, `69415·N + 23960`;
* **`preimageInD_empty_price_le`**: a lookup of `len` bytes on that index, within
  `preimageInM len` (`AsmNodes.lean`).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram

open LeanVM.Ram LeanVM.Ram.Extractor LeanVM.Semantics LeanVM.Protocol Common
open LeanVM.Extraction.AgreementSet.Direct Tr
open Common.KeccakHash
open Common.KeccakHash (rate)

public section

variable (qs : List (PermutationQuery KeccakState × KeccakState))

theorem vals_fwdIndexD_empty : Vals (fwdIndexD qs Dict.empty) 2 :=
  vals_fwdIndexD qs (vals_empty 2)

theorem fresh_fwdIndexD_empty {t : ℕ} (ht : t < 256) (hf : t ≠ tagFwd) :
    Fresh (fwdIndexD qs Dict.empty) t :=
  (keeps_fwdIndexD qs Dict.empty).fresh ht (by simpa using hf) (fresh_empty t)

theorem fresh_replayTags : ∀ t ∈ replayTags, Fresh (fwdIndexD qs Dict.empty) t := by
  intro t ht
  simp only [replayTags, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> exact fresh_fwdIndexD_empty qs (by decide) (by decide)

/-- **The forward index from the empty dictionary.** -/
theorem fwdIndexD_empty_price_le (_ : qs.length ≤ 2 ^ 128) :
    fwdIndexDC.price qs Dict.empty ≤ 22537 * qs.length + 54 :=
  fwdIndexD_price_le qs (vals_empty 0)

/-- **The transcript's index on the forward index.** -/
theorem transcriptIndexD_empty_price_le (L : ℕ) (hq : qs.length ≤ 2 ^ 128) (hL : L ≤ 512) :
    transcriptIndexDC.price qs L (fwdIndexD qs Dict.empty) ≤ 69415 * qs.length + 23960 :=
  transcriptIndexD_price_le (vals_fwdIndexD_empty qs) le_rfl (by omega)
    (by simp only [show rate = 136 from rfl]; omega)

/-- **A preimage lookup on that index.** -/
theorem preimageInD_empty_price_le (L : ℕ) (dg : Digest256) (len : ℕ) (hq : qs.length ≤ 2 ^ 128)
    (hL : L ≤ 512) :
    preimageInDC.price (transcriptIndexD qs L (fwdIndexD qs Dict.empty)) dg len ≤
      preimageInM len := by
  have hr : rate = 136 := rfl
  have hn : pathCount qs (fwdIndexD qs Dict.empty) ≤
      (replayInitD (fwdIndexD qs Dict.empty)).2 + qs.length := replayD_paths_le _ _ _
  have h1 : (replayInitD (fwdIndexD qs Dict.empty)).2 = 1 := rfl
  exact preimageInD_price_le (transcriptIndexD_vals (vals_fwdIndexD_empty qs) le_rfl)
    (by rw [hr]; omega) (n := pathCount qs (fwdIndexD qs Dict.empty)) (by omega)
    (pathsOK_transcriptIndexD qs L (fresh_replayTags qs))
    (preOK_transcriptIndexD qs L (fresh_fwdIndexD_empty qs (by decide) (by decide)))
    (by omega) dg len

end

end LeanVM.Ram.Price.Ext
