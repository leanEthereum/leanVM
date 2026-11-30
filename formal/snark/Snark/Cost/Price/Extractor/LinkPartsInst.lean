module

public import Snark.Cost.Price.Extractor.LinkPartsDescent
public import Snark.Cost.Price.Extractor.LinkTranscriptParts

/-!
# `LinkParts`: the transcript's and the descent's bounds

The instance of `LinkParts` (`LinkTranscriptParts.lean`, `LinkPartsDescent.lean`): the forward
index `22537·N`, the transcript's index `69415·N`, the descent `2^17·μ²·2^μ`, the stack
`2500·μ·2^μ`, the tables.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Parameters LeanVM.Ram.Extractor LeanVM.Extraction.AgreementSet.Direct

public section

/-- **The transcript's and the descent's bounds.** -/
theorem linkParts :
    LinkParts 22537 54 69415 23960 (2 ^ 17) 0 2500 0 260325629 where
  fwd := fun qs h ↦ fwdIndexD_empty_price_le qs h
  index := fun qs L hq hL ↦ transcriptIndexD_empty_price_le qs L hq hL
  preimage := fun qs L dg len hq hL ↦ preimageInD_empty_price_le qs L dg len hq hL
  desc := linkParts_desc
  stack := linkParts_stack
  tables := linkParts_tables

end

end LeanVM.Ram.Price.Ext
