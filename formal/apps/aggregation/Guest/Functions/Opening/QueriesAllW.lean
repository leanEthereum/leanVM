/-
  Guest.Functions.Opening.QueriesAllW

  Every deployed specialization of `opening_queries` is sound with its queries named.
-/

module

public import Guest.Functions.Opening.QueriesFns
public import Guest.Functions.Opening.QueriesMainW

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

/-- `Witness.lean`'s statement at the guest's `coreProgram`, every specialization. -/
abbrev opening_queries_all_sound_w_Spec : Prop := opening_queries_all_sound_w_SpecP coreProgram

/-- **Every deployed `opening_queries` is sound with its queries named**: its base's theorem at
its functions (`oqFns_all`) and its shape's facts (`oqSide_all`). -/
theorem opening_queries_all_sound_w : opening_queries_all_sound_w_Spec := by
  intro p hp
  obtain ⟨fm, fl, hfm, hpm, hbm, hfl, hpl, hbl⟩ := oqFns_all p hp
  obtain ⟨hs, hfin, hb⟩ := oqSide_all p hp
  rcases hb with hb0 | ⟨hb1, hnf⟩
  · exact oqMain0_sound_w hs hfin hb0 hfm hpm hbm hfl hpl (hbl.trans (oqLoopT_zero hb0 _))
  · exact oqMain1_sound_w hs hfin hb1 hnf hfm hpm hbm hfl hpl (hbl.trans (oqLoopT_one hb1 _))

end
end LeanVM.Guest.Functions
