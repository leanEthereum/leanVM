module

public import LeanVM.Ram.Price.Extractor.LinkTranscript
public import LeanVM.Ram.Price.Extractor.LinkReplayF0
public import LeanVM.Ram.Price.Extractor.LinkAsmHash
public import LeanVM.Ram.Price.Extractor.LinkParts

/-!
# Compiled prices: the transcript's parts from the empty dictionary

The transcript's bounds on the arguments the extractor passes (`LinkParts`'s fields `fwd`,
`replay`, `index` and `preimage`): `N ≤ 2^128` queries from the empty dictionary, a lookup cap
`L ≤ 512`.
The values then stay below `2^1600` and the counts and lengths below `2 + rate·N < 2^188`
(`Tr.Vals`), the paths extend their parents by a block and the preimage table names paths of
at most a block more than the length it is read at (`Tr.PathsOK`, `Tr.PreOK`, from the replay's
invariant `WF`):

* **`fwdHIndexD_empty_price_le`**: the hash's index, `22537·N + 54`;
* **`replay_empty_price_le`**: the replay with its bookings, `104000·N + 8516`;
* **`preIndexD_empty_price_le`**: the preimage index on the replay, `15088·N + 15166`;
* **`preimageInD_empty_price_le`**: a lookup of `len` bytes on that index, within
  `preimageInM len` (`AsmNodes.lean`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram LeanVM.Ram.Extractor LeanVM.Semantics LeanVM.Protocol
open LeanVM.Extraction.AS.Direct Common Tr
open LeanVM.Ram.Auto.LeanVM.Extraction.AS.Direct
open LeanVM.Protocol.KeccakHash (rate)

public section

variable (qs : List (PermutationQuery KeccakState × KeccakState))

theorem vals_fwdHIndexD_empty : Vals (fwdHIndexD qs Dict.empty) 2 :=
  vals_fwdHIndexD qs (vals_empty 2)

theorem keeps_fwdHIndexD_empty :
    LeanVM.Extraction.AS.Direct.Keeps [tagHash] Dict.empty (fwdHIndexD qs Dict.empty) := by
  rw [fwdHIndexD_eq]
  exact keeps_foldl_fwdHStepD qs Dict.empty

theorem fresh_fwdHIndexD_empty {t : ℕ} (ht : t < 256) (hf : t ≠ tagHash) :
    Fresh (fwdHIndexD qs Dict.empty) t :=
  (keeps_fwdHIndexD_empty qs).fresh ht (by simpa using hf) (fresh_empty t)

theorem fresh_replayTags : ∀ t ∈ replayTags, Fresh (fwdHIndexD qs Dict.empty) t := by
  intro t ht
  simp only [replayTags, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> exact fresh_fwdHIndexD_empty qs (by decide) (by decide)

theorem vals_replayInit_empty :
    Vals (replayInitD (fwdHIndexD qs Dict.empty)).1 2 :=
  vals_replayInitD (vals_fwdHIndexD_empty qs) (by omega)

/-- The replay's values and paths' count. -/
theorem vals_replayedD :
    Vals (replayedD qs).1 (2 + rate * qs.length) ∧ (replayedD qs).2 + 1 ≤ 2 + rate * qs.length :=
  vals_replayF0D qs (vals_replayInit_empty qs) (n := 1) le_rfl

theorem replayedD_paths_le : (replayedD qs).2 ≤ 1 + qs.length :=
  replayF0D_paths_le qs _ _

/-- The replay's invariant. -/
theorem wf_replayedD : WF (replayedD qs).1 (replayedD qs).2 :=
  (replayF0D_sim (B := 0) qs (Sim.init 0 (fresh_replayTags qs)) (WF.init (fresh_replayTags qs))).2

theorem keeps_replayedD :
    LeanVM.Extraction.AS.Direct.Keeps (tagHash :: tagFwd :: replayTags) Dict.empty
      (replayedD qs).1 :=
  ((keeps_fwdHIndexD_empty qs).mono (by simp)).trans
    (((LeanVM.Extraction.AS.Direct.Keeps.set (ts := tagFwd :: replayTags) (by decide) (by simp)
      _ _ _).trans (keeps_replayF0D qs _ _)).mono (by simp))

/-- **The hash's index from the empty dictionary.** -/
theorem fwdHIndexD_empty_price_le (_ : qs.length ≤ 2 ^ 128) :
    fwdHIndexD.c0.price qs Dict.empty ≤ 22537 * qs.length + 54 :=
  fwdHIndexD_price_le qs fwdHOK_empty

/-- **The transcript's replay with its bookings**, from the hash's index. -/
theorem replay_empty_price_le (hq : qs.length ≤ 2 ^ 128) :
    replayInitD.c0.price (fwdHIndexD qs Dict.empty) +
      replayF0D.c0.price qs (replayInitD (fwdHIndexD qs Dict.empty)).1
        (replayInitD (fwdHIndexD qs Dict.empty)).2 ≤ 104000 * qs.length + 8516 := by
  have h1 := replayInitD_price_le (fwdHIndexD qs Dict.empty)
  have h2 := replayF0D_price_le qs (vals_replayInit_empty qs) (n := 1) le_rfl
    (by simp only [show rate = 136 from rfl]; omega)
  have : (replayInitD (fwdHIndexD qs Dict.empty)).2 = 1 := rfl
  rw [this]
  omega

/-- **The preimage index on the replay.** -/
theorem preIndexD_empty_price_le (L : ℕ) (hq : qs.length ≤ 2 ^ 128) (hL : L ≤ 512) :
    preIndexD.c0.price L (replayedD qs).2 (replayedD qs).1 ≤ 15088 * qs.length + 15166 := by
  obtain ⟨hv, hn⟩ := vals_replayedD qs
  have hp := replayedD_paths_le qs
  have := preIndexD_price_le (m := 2 + rate * qs.length) (L := L) (by omega)
    (by simp only [show rate = 136 from rfl]; omega) _ hv hn
  omega

/-- **A preimage lookup on that index.** -/
theorem preimageInD_empty_price_le (L : ℕ) (dg : Digest256) (len : ℕ) (hq : qs.length ≤ 2 ^ 128)
    (hL : L ≤ 512) :
    preimageInDC.price (preIndexD L (replayedD qs).2 (replayedD qs).1) dg len ≤
      preimageInM len := by
  have hr : rate = 136 := rfl
  obtain ⟨hv, hn⟩ := vals_replayedD qs
  have hp := replayedD_paths_le qs
  have hpre : Fresh (replayedD qs).1 tagPre :=
    (keeps_replayedD qs).fresh (by decide) (by decide) (fresh_empty _)
  exact preimageInD_price_le (vals_preIndexD _ hv hn) (by rw [hr]; omega)
    (n := (replayedD qs).2) (by omega) (pathsOK_preIndexD_of_wf (wf_replayedD qs) L)
    (preOK_preIndexD_of_fresh L hpre) (by omega) dg len

end

end LeanVM.Ram.Price.Ext
