module

public import LeanVM.Ram.Price.Extractor.LinkPartsDescent
public import LeanVM.Ram.Price.Extractor.LinkTranscriptParts

/-!
# `LinkParts`: the transcript's and the descent's bounds

The instance of `LinkParts` (`LinkTranscriptParts.lean`, `LinkPartsDescent.lean`), and the
descent's and transcript's share of the extractor's price on `N ≤ 2^128` queries at an admissible
shape, a trace and words of its shape: the forward index, the transcript's index, the descent,
the stack and the tables within `262301·μ²·2^μ + 1183836·N + 261420555`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Parameters LeanVM.Ram.Extractor LeanVM.Extraction.AS.Direct
open LeanVM.Protocol.Whir.Sound (AV WhirTrace)

public section

/-- **The transcript's and the descent's bounds.** -/
theorem linkParts :
    LinkParts 28841 54 1154995 1094872 (2 ^ 18) 0 2500 0 260325629 where
  fwd := fun qs h ↦ fwdIndexD_empty_price_le qs h
  index := transcriptIndexN_empty_price_le
  preimage := fun qs L dg len hq hL ↦ preimageInN_empty_price_le qs L dg len hq hL
  desc := linkParts_desc
  stack := linkParts_stack
  tables := linkParts_tables

/-- **The descent's and transcript's share of the extractor's price**: `O(μ²·2^μ + N)`. -/
theorem descTranscript_price_le {μ ρ L : ℕ} (h : Whir.Admissible μ ρ)
    (qs : List (Common.PermutationQuery LeanVM.Semantics.KeccakState ×
      LeanVM.Semantics.KeccakState))
    (hq : qs.length ≤ 2 ^ 128) (hL : L ≤ 512) (words : List AV) (tr : WhirTrace) (v : AV)
    (ht : TraceShaped μ ρ tr 0) (hw : WordsShaped μ ρ words) :
    fwdIndexDC.price qs Ram.Dict.empty +
        transcriptIndexNC.price qs L (fwdIndexD qs Ram.Dict.empty) +
        descTraceFC.price (LeanVM.Protocol.Whir.Fast.erasureDecWith LeanVM.Prover.hatTable
            LeanVM.Protocol.Whir.Fast.derivConsts)
          (fun n d m a a₁ ↦ finishFC.lam0.price LeanVM.Prover.hatTable
            LeanVM.Protocol.Whir.Fast.derivConsts n d m a a₁ + Price.capture 2)
          LeanVM.Prover.hatTable μ ρ words tr 0 +
        stackAC.price μ v + (hatTableC.price + derivConstsC.price) ≤
      262301 * μ ^ 2 * 2 ^ μ + 1183836 * qs.length + 261420555 := by
  have h1 := linkParts.fwd qs hq
  have h2 := linkParts.index qs L hq hL
  have h3 := linkParts.desc μ ρ words tr h ht hw
  have h4 := linkParts.stack μ ρ v h
  have h5 := linkParts.tables
  have hμ : 16 ≤ μ := h.1
  have h6 : 2500 * μ * 2 ^ μ ≤ 157 * μ ^ 2 * 2 ^ μ := by
    have : 2500 * μ ≤ 157 * μ ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ this
  have e1 : 2 ^ 18 * μ ^ 2 * 2 ^ μ = 262144 * (μ ^ 2 * 2 ^ μ) := by ring
  have e2 : 157 * μ ^ 2 * 2 ^ μ = 157 * (μ ^ 2 * 2 ^ μ) := by ring
  have e3 : 262301 * μ ^ 2 * 2 ^ μ = 262301 * (μ ^ 2 * 2 ^ μ) := by ring
  rw [e1] at h3
  rw [e2] at h6
  rw [e3]
  omega

end

end LeanVM.Ram.Price.Ext
