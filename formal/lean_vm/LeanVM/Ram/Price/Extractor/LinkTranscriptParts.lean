module

public import LeanVM.Ram.Price.Extractor.LinkTranscript
public import LeanVM.Ram.Price.Extractor.AsmNodes

/-!
# Compiled prices: the transcript's parts from the empty dictionary

The transcript's bounds on the arguments the extractor passes (`LinkParts`'s fields `fwd`,
`index` and `preimage`): `N ≤ 2^128` queries from the empty dictionary, a lookup cap `L ≤ 512`.

* **`fwdIndexD_empty_price_le`**: `fwdIndexDC.price qs Dict.empty ≤ 28841·N + 54`;
* **`transcriptIndexN_empty_price_le`**: on the forward index, `1154995·N + 1094872`;
* **`preimageInN_empty_price_le`**: a lookup of `len` bytes within `preimageInM len`
  (`AsmNodes.lean`): a length the table names (at most `L`) walks at most `len / 136 + 1` blocks
  (`preimageInN_price_le`), any other costs its key alone (`preimageInN_price_le_absent`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Semantics LeanVM.Protocol LeanVM.Extraction.AS.Direct
open LeanVM.Machine (limbs)
open LeanVM.Protocol.KeccakHash (rate)

public section

theorem fresh_fwdIndexD_empty (qs : List (Common.PermutationQuery KeccakState × KeccakState))
    {t : ℕ} (ht : t < 256) (hf : t ≠ tagFwd) : Fresh (fwdIndexD qs Dict.empty) t := fun k ↦ by
  rw [keeps_fwdIndexD qs Dict.empty t ht (by simpa using hf) k]
  rfl

/-- **The forward index from the empty dictionary.** -/
theorem fwdIndexD_empty_price_le (qs : List (Common.PermutationQuery KeccakState × KeccakState))
    (_ : qs.length ≤ 2 ^ 128) :
    LeanVM.Ram.Extractor.fwdIndexDC.price qs Dict.empty ≤ 28841 * qs.length + 54 := by
  have := fwdIndexD_price_le (m := 0) (by positivity) qs vals_empty
  rwa [fwdIndexDM_eq] at this

/-- **The transcript's index on the forward index.** -/
theorem transcriptIndexN_empty_price_le
    (qs : List (Common.PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    (hq : qs.length ≤ 2 ^ 128) (hL : L ≤ 512) :
    LeanVM.Ram.Extractor.transcriptIndexNC.price qs L (fwdIndexD qs Dict.empty) ≤
      1154995 * qs.length + 1094872 := by
  have hr : rate = 136 := rfl
  have := transcriptIndexN_price_le (L := L) (vals_fwdIndexD qs vals_empty) (by rw [hr]; omega)
    hq (by omega)
  rwa [transcriptIndexNM_eq] at this

/-- `preimageInM` in closed form. -/
theorem preimageInM_eq (len : ℕ) : preimageInM len = 634057 * (len / 136) + 439 * len + 707163 := by
  have h0 : preimageInM 0 = 707163 := by decide +kernel
  have hs : 5 * nodeDM + num + case + call 2 + blockBytesM + nth 136 + call 3 + body = 634057 := by
    decide +kernel
  have e : preimageInM len + (5 * nodeDM + num + case + call 2 + blockBytesM + nth 136 + call 3 +
      body) = (5 * nodeDM + num + case + call 2 + blockBytesM + nth 136 + call 3 + body) *
        (len / 136 + 1) + 439 * len + preimageInM 0 := by
    unfold preimageInM
    rw [pathBytesM_eq, pathBytesM_eq, Nat.zero_div]
    generalize 5 * nodeDM + num + case + call 2 + blockBytesM + nth 136 + call 3 + body = S
    simp only [nth, loop_eq]
    ring
  rw [hs, h0] at e
  omega

/-- **A preimage lookup on that index.** -/
theorem preimageInN_empty_price_le
    (qs : List (Common.PermutationQuery KeccakState × KeccakState)) (L : ℕ) (dg : Digest256)
    (len : ℕ) (hq : qs.length ≤ 2 ^ 128) (hL : L ≤ 512) :
    LeanVM.Ram.Extractor.preimageInNC.price (transcriptIndexN qs L (fwdIndexD qs Dict.empty)) dg
      len ≤ preimageInM len := by
  have hr : rate = 136 := rfl
  have hm := preimageInM_eq len
  have hv := (vals_transcriptIndexN (L := L) (vals_fwdIndexD qs vals_empty) (T := qs)
    (by omega)).lt (by rw [hr]; omega)
  have hP := pathsOK_transcriptIndexN qs L (d := fwdIndexD qs Dict.empty)
    (fresh_fwdIndexD_empty qs (by decide) (by decide))
    (fresh_fwdIndexD_empty qs (by decide) (by decide))
  have hQ := preOK_transcriptIndexN qs L (d := fwdIndexD qs Dict.empty)
    (fresh_fwdIndexD_empty qs (by decide) (by decide))
  have hn := pathCount_le qs (fwdIndexD qs Dict.empty)
  by_cases h2 : 2 ≤ (transcriptIndexN qs L (fwdIndexD qs Dict.empty)).get
    (tagKey tagPre (digestKey dg len))
  · have hlen := (hQ dg len h2).1
    have := preimageInN_price_le hv (by omega) hP hQ dg (len := len) (by omega)
    rw [preimageInNM_eq, hr] at this
    omega
  · have := preimageInN_price_le_absent (d := transcriptIndexN qs L (fwdIndexD qs Dict.empty)) dg
      (len := len) (by omega)
    rw [preimageInNM_eq] at this
    rcases Nat.eq_zero_or_pos len with rfl | hpos
    · have : limbs 0 = 1 := rfl
      omega
    · have := limbs_le_self hpos
      omega

end

end LeanVM.Ram.Price.Ext
