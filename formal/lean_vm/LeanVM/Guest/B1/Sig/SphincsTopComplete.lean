/-
  LeanVM.Guest.B1.Sig.SphincsTopComplete

  A layer of `verify_sig_lean_sphincs` (`sp_layer`, `lean_ethereum.py`)
  is complete for an honest signature: the root it reaches is EthLib's.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsBottomComplete
public import LeanVM.Guest.B1.Sig.SphincsHtComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sig_lean_sphincs»
public import LeanVM.Guest.Data.NameStrings

/-!
# A layer of an honest signature, complete

`layer_stage_vals`: when EthLib's layer `L` reaches `r` from the bytes of a cell `S`
(`LayerReaches`), and the valuation holds what the stages before leave (`BottomPost`), layer `L`'s
key's address cells and `S` where the layer reads them, the layer completes with its root cell
`layerRootCell` (whose bytes are `r`), its counter hinted as `BE_32` of the signature's, the call of
`sp_wots` holding by `SpWotsCalls`, its path hinted as the signature's, and the call's arguments and
return the honest call's (`LayerCallAt`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (eOfNat)
open EthLib.Cryptography.Sphincs (PublicKey Signature Layer OtsKey)

open LeanVM.Guest.Memory (SplicePops)

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-- **Layer `L`'s entries**, signing the value of `S`, its call's `k` spliced in: its counter, the call's, then its path's children. -/
def layerPops (pk : PublicKey) (m : HashSig.Message) (sig : Signature) (L : Layer) (S : E)
    (k : List Pop) : List Pop :=
  counterPop (sigLayer sig L).counter.toNat :: (k ++ climbPops "siblings"
    (pNodeE (dc pk.pkSeed) (adrsCell0 L.toNat (layerTreeN (digestT pk m sig) L.toNat))
      (layerLeafN (digestT pk m sig) L.toNat) (layerSibCell (sigLayer sig L)))
    (layerLeafN (digestT pk m sig) L.toNat).testBit (layerSibCell (sigLayer sig L)) (sHeightOf L.toNat) 0
    (dc (layerLeaf pk (digestIdx pk m sig) (sigLayer sig L) S)))

/-- Layer `l`'s call of `sp_wots`: its arguments. -/
def sCallArgs (l : Nat) : List V := [sPP, sA0Of l, sA1Of l, sEncOf l]

/-- The arguments of layer `L`'s honest call of `sp_wots`, signing the value of `S`. -/
def spCallArgs (pk : PublicKey) (m : HashSig.Message) (sig : Signature) (L : Layer) (S : E) :
    List E :=
  [dc pk.pkSeed, adrsCell0 L.toNat (OtsKey.ofIndex L (digestIdx pk m sig)).tree,
    adrsCell1 0 (OtsKey.ofIndex L (digestIdx pk m sig)).leaf 0 0,
    layerEnc pk (digestIdx pk m sig) (sigLayer sig L) S]

/-- **Layer `L`'s call of `sp_wots` under `σ`**, signing the value of `S`: its arguments and its return are the honest
call's. -/
def LayerCallAt (pk : PublicKey) (m : HashSig.Message) (sig : Signature) (σ : Val) (L : Layer)
    (S : E) : Prop :=
  (sCallArgs L.toNat).map σ = spCallArgs pk m sig L S ∧
    σ (sLeafOf L.toNat) = dc (layerLeaf pk (digestIdx pk m sig) (sigLayer sig L) S)

theorem LayerCallAt.congr {pk : PublicKey} {m : HashSig.Message} {sig : Signature} {σ σ' : Val}
    {L : Layer} {S : E} {K : Nat} (h : LayerCallAt pk m sig σ L S)
    (hK : sLayerBase L.toNat + 48 + 2 * a0W (sAcOf L.toNat) ≤ K)
    (ha : ∀ k < K, σ' (.n k) = σ (.n k)) : LayerCallAt pk m sig σ' L S := by
  have Sh := layerShape (EthLib.Cryptography.Sphincs.Layer.toNat_lt L)
  have t : ∀ v : V, NBv K v → σ' v = σ v := fun v ⟨k, hk, ek⟩ => by rw [ek]; exact ha k hk
  obtain ⟨h1, h2⟩ := h
  have ha0 : NBv K (sA0Of L.toNat) := by
    rw [← sA0Of_cell (EthLib.Cryptography.Sphincs.Layer.toNat_lt L)]
    rcases hac : sAcOf L.toNat with _ | c
    · exact (Sh.a0 hac).mono' (by omega)
    · rw [hac] at hK
      exact ⟨_, by simp only [a0W] at hK ⊢; omega, rfl⟩
  refine ⟨?_, by rw [t (sLeafOf L.toNat) ⟨sLayerBase L.toNat + 47 + 2 * a0W (sAcOf L.toNat), by omega, rfl⟩]; exact h2⟩
  rw [← h1]
  simp only [sCallArgs, List.map_cons, List.map_nil]
  rw [t sPP ⟨2, by have := Sh.digest; omega, rfl⟩, t _ ha0, t _ (Sh.a1.mono' (by omega)),
    t (sEncOf L.toNat) ⟨sLayerBase L.toNat + 46 + a0W (sAcOf L.toNat), by omega, rfl⟩]

/-- **Layer `L` of an honest signature completes** to the root cell of EthLib's layer, its call of `sp_wots`
the honest one. -/
theorem layer_stage_vals (hB : SphincsBlocksComplete) (hC : SpWotsCalls C) (hm : MemOK rd 256) {bb : E}
    (hbb : ByteBits rd bb) {pk : PublicKey} {m : HashSig.Message} {sig : Signature}
    (L : Layer) {S : E} {r : EthLib.Cryptography.Sphincs.Digest}
    (hr : LayerReaches pk.pkSeed (digestIdx pk m sig) L (sigLayer sig L) (sd S) r)
    (σ : Val) (h1 : σ (.n (val% «verify_sig_lean_sphincs» "byte_bits")) = bb) (hbot : BottomPost bb pk m sig σ)
    (ha0 : a0Val σ (sA0Of L.toNat) (sAcOf L.toNat) = adrsCell0 L.toNat (layerTreeN (digestT pk m sig) L.toNat))
    (ha1 : σ (sA1Of L.toNat) = adrsCell1 0 (layerLeafN (digestT pk m sig) L.toNat) 0 0)
    (hsg : σ (sSignedOf L.toNat) = S) :
    r = sd (layerRootCell pk (digestIdx pk m sig) (sigLayer sig L) S) ∧
      Completes C rd (sLayerBase L.toNat) (sLayerBlk L.toNat).2.1 (sLayerBlk L.toNat).1 σ (fun σ' =>
        σ' (sLayerBlk L.toNat).2.2 = layerRootCell pk (digestIdx pk m sig) (sigLayer sig L) S ∧
          TablePtrs bb σ' (sLayerBlk L.toNat).1 ∧
          (∀ k, SplicePops rd σ' (sLayerBlk L.toNat).1 [k] (layerPops pk m sig L S k)) ∧
          LayerCallAt pk m sig σ' L S) := by
  have hl := EthLib.Cryptography.Sphincs.Layer.toNat_lt L
  obtain ⟨hV, hr'⟩ := layer_cells hr
  refine ⟨hr', ?_⟩
  obtain ⟨hp, hpp, -, hd, -⟩ := hbot
  have et := treeOf_idx pk m sig L
  have el := leafOf_idx pk m sig L
  have hc := layer_call hC hV
  have henc : encDigestCell (σ sPP) (a0Val σ (sA0Of L.toNat) (sAcOf L.toNat)) (σ (sA1Of L.toNat) + lit (7 * 2 ^ 24))
      (σ (sSignedOf L.toNat))
      (eOfNat (beWordAt 0 (sigLayer sig L).counter.toNat)) =
      layerEnc pk (digestIdx pk m sig) (sigLayer sig L) S := by
    rw [hpp, ha0, ha1, adrsCell1_enc, hsg, layerEnc, et, el]
  have hcall : C fn_idx% «sp_wots» [σ sPP, a0Val σ (sA0Of L.toNat) (sAcOf L.toNat), σ (sA1Of L.toNat),
      encDigestCell (σ sPP) (a0Val σ (sA0Of L.toNat) (sAcOf L.toNat)) (σ (sA1Of L.toNat) + lit (7 * 2 ^ 24))
        (σ (sSignedOf L.toNat))
        (eOfNat (beWordAt 0 (sigLayer sig L).counter.toNat))]
      [dc (layerLeaf pk (digestIdx pk m sig) (sigLayer sig L) S)] := by
    rw [henc, hpp, ha0, ha1]
    rw [et, el] at hc
    exact hc
  have hL := sLayerBlk_complete_vals (C := C) hB hm hbb hl (sigLayer sig L).counter.toNat_lt
    (e := layerLeafN (digestT pk m sig) L.toNat) (sib := layerSibCell (sigLayer sig L)) σ h1 hp hcall
    (layerLeafN_lt _ L.toNat)
    (fun z hz => by
      rw [hd.leafBit (sOff_lt hl hz), testBit_layerLeafN, show sOffOf L.toNat = sLeafOff L.toNat from rfl]
      have hz' : z < sLeafLen L.toNat := hz
      simp only [hz', decide_true, Bool.true_and, bitE])
    (fun z hz => hd.2.2.2.1 L.toNat hl z hz)
  obtain ⟨σ', he', ⟨h3, h4, h5, h6, h7, h8⟩, hh'⟩ := hL
  have Sh := layerShape hl
  have t : ∀ v : V, NBv (sLayerBase L.toNat) v → σ' v = σ v := fun v ⟨k, hk, ek⟩ => by
    rw [ek]; exact he'.apply (Or.inl hk)
  refine ⟨σ', he', ⟨?_, h4, fun k => ?_, ⟨?_, h7⟩⟩, hh'⟩
  · rw [h3, layerRootCell, hpp, ha0, et, el, height_eq_sHeightOf L]
  · have h := h5 k
    rw [hpp, ha0] at h
    exact h
  · simp only [sCallArgs, spCallArgs, sEncOf, List.map_cons, List.map_nil]
    rw [t sPP ⟨2, by have := Sh.digest; omega, rfl⟩, h8, t _ Sh.a1, h6, henc, hpp, ha0, ha1, et, el]

end
end LeanVM.Guest.B1.Sig
