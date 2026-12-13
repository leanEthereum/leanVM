/-
  Guest.Fast.SphincsTablesCheck

  leanSPHINCS's owner tables hold the links' owners, decided.
-/

module

public import Guest.Fast.SphincsTables
public import Guest.Functions.Sig.SphincsLinks
public import Guest.Functions.Sig.SpLayerLinks
import Guest.Functions.Sig.SphincsLinks5
import Guest.Functions.Sig.SpLayerLinks3

/-!
# leanSPHINCS's owner tables, checked

The literal tables of `Fast/SphincsTables.lean` (`scripts/decoder-owners`) hold the owners of the
names leanSPHINCS's reader reads, in `main_loop3`'s link's map `sphMap` and in `sp_layer`'s own
`slMap`, by kernel evaluation of the decided check (`sphincsOwnB`: one pass over each table).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Functions.Sig

public section

theorem sphincsOwnB_maps : sphincsOwnB sphMap slMap spTabs = true := by decide +kernel

/-- **The tables hold the maps' owners.** -/
theorem sphincsOwn_maps : SphincsOwn sphMap slMap spTabs := sphincsOwn_of rfl sphincsOwnB_maps

/-- The maps' owners are distinct. -/
theorem sphincs_maps_distinct : distinct sphMap.ent 0 = true ∧ distinct slMap.ent 0 = true :=
  ⟨sph_distinct, sl_distinct⟩

end
end LeanVM.Guest.Fast
