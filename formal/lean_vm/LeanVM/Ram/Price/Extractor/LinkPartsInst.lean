module

public import LeanVM.Ram.Price.Extractor.LinkPartsDescent

/-!
# `LinkParts`: the transcript's and the descent's bounds

The instance of `LinkParts`: the store of the transcript's sponge graph `48400·N + 3700`
(`LinkGraph.lean`), a preimage lookup `preimageM len` (`LinkPreimage.lean`), the descent
`2^17·μ²·2^μ`, the stack `2500·μ·2^μ`, the tables (`LinkPartsDescent.lean`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Parameters LeanVM.Ram.Extractor LeanVM.Extraction.AS.Direct

public section

/-- **The transcript's and the descent's bounds.** -/
theorem linkParts : LinkParts 48400 3700 (2 ^ 17) 0 2500 0 260325629 where
  graph := fun T h ↦ by
    have := Gr.transcriptGraphOn256C_price_le T h
    omega
  preimage := fun T dg len hT hl ↦ Gr.graphPreimageC_price_le T hT dg hl
  desc := linkParts_desc
  stack := linkParts_stack
  tables := linkParts_tables

end

end LeanVM.Ram.Price.Ext
