module

public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import Zkvm.Cost.Price.Extractor.LinkPartsDescent
import Zkvm.Cost.Price.Extractor.LinkTranscriptParts
public import Zkvm.Cost.Price.Extractor.LinkParts

/-!
# `LinkParts`: the transcript's and the descent's bounds

The instance of `LinkParts` (`LinkTranscriptParts.lean`, `LinkPartsDescent.lean`): the hash's
index `22537·N`, the replay with its bookings `104000·N`, the preimage index `15088·N`, the
descent `1740000·μ·2^μ`, the stack `2500·μ·2^μ`, the tables.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Parameters LeanVM.Ram.Extractor LeanVM.Extraction.AgreementSet.Direct

public section

/-- **The transcript's and the descent's bounds.** -/
theorem linkParts :
    LinkParts 22537 54 104000 8516 15088 15166 1740000 0 2500 0 260325629 where
  fwd := fun qs h ↦ fwdHIndexD_empty_price_le qs h
  replay := fun qs h ↦ replay_empty_price_le qs h
  index := fun qs L hq hL ↦ preIndexD_empty_price_le qs L hq hL
  preimage := fun qs L dg len hq hL ↦ preimageInD_empty_price_le qs L dg len hq hL
  desc := linkParts_desc
  stack := linkParts_stack
  tables := linkParts_tables

end

end LeanVM.Ram.Price.Ext
