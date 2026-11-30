module

public import LeanVM.Ram.Price.Extractor.LinkAsmTotal
public import LeanVM.Ram.Price.Extractor.LinkPartsInst

/-!
# Compiled prices: the extractor's closed bound

`extractorFlatD_price_le` at the parts' bounds (`linkParts`): on the input of an accepted proof,
`N ≤ 2^128` queries and a program within the announced stack `μ`, the compiled extractor costs at
most `2^36 + 261420555 + 33819076·μ²·2^μ + 1234836·N` (**`extractorFlatDC_price_le`**).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Extractor LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Sound Common

@[expose] public section

/-- **The compiled extractor's price**, closed. -/
theorem extractorFlatDC_price_le (prog : LeanIsaProgram) (input : PublicInput)
    (T : OracleQueryLog) (π : Proof)
    (hacc : true ∈ support (leanVmVerifier queryPermutation prog input π))
    (hN : (permutationQueries T).length ≤ 2 ^ 128)
    (hℓ : prog.logSize ≤ Machine.announcedStackLog prog π) :
    extractorFlatDC.price Ram.Dict.empty
        (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray ≤
      2 ^ 36 + 261420555 +
        33819076 * Machine.announcedStackLog prog π ^ 2 * 2 ^ Machine.announcedStackLog prog π +
        1234836 * (permutationQueries T).length :=
  extractorFlatD_price_le linkParts prog input T π hacc hN hℓ

end

end LeanVM.Ram.Price.Ext
