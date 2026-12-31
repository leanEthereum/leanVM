/-
  LeanVM.Guest.B1.Sig.SphincsGlueLayers

  The layers' part of `verify_lean_sphincs`'s parts: each `sp_layer` call's frame gives the
  premises of `sl_sound`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsGlueCells
public import LeanVM.Guest.B1.Sig.SharedSpe
public import LeanVM.Guest.B1.Sig.SpLayerMeaning
import LeanVM.Core.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# A layer's call, in the check's parts

A call of `sp_layer` at layer `l` has valuation `ρ'` with `sp_layer`'s parameters the call's
arguments (`spLayerArgs l`): the hashes' word `0`, the layer's word `1`, the signed word and the counter.
Its words are `P ‖ ADRS` of the layer's position (`spg_key_cells`) and its counter is below `2^32`
(`sp_range_words`), so `sl_sound` gives the layer's WOTS+C signature.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-- **Layer `l`'s call** at the valuation `ρ'` of `sp_layer`'s names: its parameters are the call's
arguments, its body holds, it returns the layer's leaf. -/
def SpLayerAt (rd : Reader) (ρ : SphName → E) (l : ℕ) (ρ' : LName → E) : Prop :=
  spLayerRef.params.map ρ' = (spLayerArgs l).map (Tm.eval ρ) ∧ Cmd.SatList rd ρ' spLayerRef.body ∧
    spLayerRef.rets.map (Tm.eval ρ') = [ρ (.leaf l)]

/-- **A layer's call's WOTS+C signature reaches its leaf**, from its signed value. -/
theorem spg_wots1 (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) {ρ' : LName → E}
    (hc : SpLayerAt rd ρ l ρ') :
    Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 (spHint ρ).pBytes l
      (Sphincs.position (spIndexOf ρ) l).1 (Sphincs.position (spIndexOf ρ) l).2
      (wordValue (ρ (.signed l))) (spCounterBytes (ρ (.ctr l)) ++ spChainBytes ρ')) =
      some (wordValue (ρ (.leaf l))) := by
  obtain ⟨hpar, hbody, hret⟩ := hc
  simp only [spLayerRef, spLayerParams, spLayerArgs, List.map_cons, List.map_nil, List.cons.injEq,
    and_true, Tm.eval, lv, sv] at hpar hret
  obtain ⟨hc0, ht, hm, hctr⟩ := hpar
  have h := sl_sound hbody (by rw [hctr]; exact (sp_range_words hs).2.2.2 l hl)
    (by rw [hc0, ht]; exact spg_key_cells hs hl)
  rwa [hm, hctr, hret] at h

end
end LeanVM.Guest.B1.Sig
