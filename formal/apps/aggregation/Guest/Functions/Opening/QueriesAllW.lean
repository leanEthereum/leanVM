/-
  Guest.Functions.Opening.QueriesAllW

  Every deployed specialization of `opening_queries` is sound with its opened positions named.
-/

module

import Guest.Functions.Opening.QueriesFns
import Guest.Functions.Opening.Level0Fns
import Guest.Functions.Opening.QueriesMainW
public import Guest.Functions.Opening.Witness
public import Guest.CoreData

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

/-- **Every deployed `opening_queries` is sound with its opened positions named**: its base's
theorem at its functions (`oqFns_all`) and its shape's facts (`oqSide_all`). -/
theorem opening_queries_all_sound : opening_queries_all_sound_SpecP coreProgram := by
  intro p hp
  obtain ⟨fm, fl, hfm, hpm, hbm, hfl, hpl, htail⟩ := oqFns_all p hp
  obtain ⟨hs, hb, hpd, -, hpd24⟩ := oqSide_all p hp
  unfold OqTail at htail
  rcases hb with hb0 | hb1
  · rw [hb0] at htail
    exact oqMain0_sound hs hb0 hpd hpd24 hfm hpm hbm hfl hpl htail
  · rw [hb1] at htail
    obtain ⟨hbl, ff, hff, hpf, hbf⟩ := htail
    have hf6 : p.2.2.2.folds = 6 := by
      rcases hs with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd ((show p.2.2.2.base = 0 from h).symm.trans hb1) (by decide)
    exact oqMain1_sound hb1 hf6 hpd hpd24 l0All hfm hpm hbm hfl hpl hbl hff hpf hbf

end
end LeanVM.Guest.Functions
