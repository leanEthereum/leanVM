module

import LeanVM.Ram.Price.Extractor.LinkPartsDescent
import LeanVM.Ram.Price.Extractor.LinkTranscriptParts
public import LeanVM.Ram.Price.Extractor.LinkParts
import LeanVM.Ram.Price.Extractor.LinkDescentTrace

/-!
# `LinkParts`: the transcript's and the descent's bounds

The instance of `LinkParts` (`LinkTranscriptParts.lean`, `LinkPartsDescent.lean`): the paths'
inputs' index `1000·N`, the replay with its bookings `104000·N`, the preimage index `15088·N`, the
descent `1740000·μ·2^μ`, the stack `2500·μ·2^μ`, the tables.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Parameters LeanVM.Ram.Extractor LeanVM.Extraction.AS.Direct

public section

/-- **The transcript's and the descent's bounds.** -/
theorem linkParts :
    LinkParts 1000 1100 104000 8516 15088 15166 1740000 0 2500 0 260325629 where
  inp := fun qs h ↦ inpIndexD_empty_price_le qs h
  replay := fun qs h ↦ replay_empty_price_le qs h
  index := fun qs L hq hL ↦ preIndexD_empty_price_le qs L hq hL
  preimage := fun qs L dg len hq hL ↦ preimageInD_empty_price_le qs L dg len hq hL
  desc := linkParts_desc
  stack := linkParts_stack
  tables := tables_le

end

end LeanVM.Ram.Price.Ext
