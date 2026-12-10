/-
  LeanVM.Guest.Fast.SphincsTablesCheck

  leanSPHINCS's owner tables hold the links' owners, decided; a layer's call's frame satisfies it.
-/

module

public import LeanVM.Guest.Fast.SphincsTables
public import LeanVM.Guest.B1.Sig.SphincsLinks
public import LeanVM.Guest.B1.Sig.SpLayerLinksAll
import LeanVM.Guest.B1.Sig.SphincsLinks2
import LeanVM.Guest.B1.Sig.SpLayerLinks5

/-!
# leanSPHINCS's owner tables, checked

The literal tables of `Fast/SphincsTables.lean` (`scripts/decoder-owners`) hold the owners of the
names leanSPHINCS's reader reads, in `main_loop3`'s link's map `sphMap` and in `sp_layer`'s own
`slMap`, by kernel evaluation of the decided check (`sphincsOwnB`: one pass over each table).

`spLayerAt_frame`: where `main_loop3`'s names satisfy the check's commands, calls under a call
relation that unfolds at a frame map `V`, the names of the frame `V` gives layer `l`'s call, at the
call's words (`spLayerArgs l`, its returns `t l 0`, `t l 1`, which the reader reads as
`spLayerArgsA`, `spLayerRetsA`), satisfy the call (`SpLayerAt`), as `spValsA_fits` asks.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.B1.Sig

public section

theorem sphincsOwnB_maps : sphincsOwnB sphMap slMap spTabs = true := by decide +kernel

/-- **The tables hold the maps' owners.** -/
theorem sphincsOwn_maps : SphincsOwn sphMap slMap spTabs := sphincsOwn_of rfl sphincsOwnB_maps

/-- The maps' owners are distinct. -/
theorem sphincs_maps_distinct : distinct sphMap.ent 0 = true ∧ distinct slMap.ent 0 = true :=
  ⟨sph_distinct, sl_distinct⟩

/-- **Layer `l`'s call is a call of the relation** where the check's commands hold. -/
theorem sphincs_layer_call {C : CallRel} {rd : Reader} {ρ : SphName → E} (hs : Cmd.SatListC C rd ρ sphincsRef)
    {l : ℕ} (hl : l < 3) :
    C fn_idx% «sp_layer» ((spLayerArgs l).map (Tm.eval ρ)) [ρ (.t l 0), ρ (.t l 1)] := by
  have he : sphincsRef = (spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey) ++ (spLayers ++ spDigest) := by
    simp only [sphincsRef, List.append_assoc]
  rw [he] at hs
  have h := ((Cmd.satListC_append _ _).mp ((Cmd.satListC_append _ _).mp hs).2).1
  simp only [spLayers, List.cons_append, Cmd.satListC_cons, Cmd.SatC] at h
  obtain _ | _ | _ | l := l
  · exact h.1
  · exact h.2.2.1
  · exact h.2.2.2.2.1
  · omega

/-- **Layer `l`'s call's frame satisfies the call.** -/
theorem spLayerAt_frame {P : Program} {C : CallRel} {rd : Reader} {V : B1.FrameMap}
    (hP : P.find? fn_idx% «sp_layer» = some Fn.«sp_layer».core) (hU : B1.UnfoldsVP P rd C V)
    {ρ : SphName → E} (hs : Cmd.SatListC C rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    SpLayerAt rd ρ l
      (slMap.rho (V fn_idx% «sp_layer» ((spLayerArgs l).map (Tm.eval ρ)) [ρ (.t l 0), ρ (.t l 1)])) :=
  sp_layer_frame hP hU (sphincs_layer_call hs hl)

end
end LeanVM.Guest.Fast
