/-
  LeanVM.Guest.B1.Sig.SphincsEnd

  `verify_lean_sphincs` is sound: the meaning of its rows and of its three `sp_layer` calls,
  assembled into leanSPHINCS verification.
-/

module

public import LeanVM.Guest.B1.Sig.SpPaths
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SphincsLinksAll
public import LeanVM.Guest.B1.Sig.SpLayerLinksAll
public import LeanVM.Guest.B1.Sig.ClaimCanon
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# `verify_lean_sphincs`, sound

With the claim's cells a key's and a message's, the check's commands (`sphincsRef`) and its three
calls' (`SpLayerAt`) verify the signature by parts (`verifyBytes_of`): `H_msg` gives the windows'
index and the FORS leaves (`sp_messageDigest`); the FORS trees and key reach the bottom layer's
signed slot (`sp_fors_sound`); each layer's call reads `P` and its key's tree and leaf
(`spLayerCells_of`: the index's pieces, `sp_index_words`), so its WOTS+C signature reaches its leaf
slot (`sl_sound`), and its path climbs from it (`sp_low_path`, `sp_top_path`), the top one to the
root in the claim's cells `3`, `4`, the key's (`sp_root_canon`).

Linked (`verify_lean_sphincs_sound`): the check's statements in `main_loop3` (`sphSeg`) hold as its
commands at the link map's words (`sphincs_fwd_le`), the claim's row hashes the claim's cells
(`sp_claim_sound`), `canonical_claim`'s rows make them a claim's (`sp_cells_claim`), and each
layer's call, at the frame map's valuation of `sp_layer`'s names (`spLayersOf`), satisfies
`sp_layer`'s commands (`spLayersAt_of_framesP`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Prover

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## A layer's call -/

/-- **Layer `l`'s call** at the valuation `ρ'` of `sp_layer`'s names: its parameters are the call's
arguments, its body holds, it returns the layer's leaf slot. -/
def SpLayerAt (rd : Reader) (ρ : SphName → E) (l : ℕ) (ρ' : LName → E) : Prop :=
  spLayerRef.params.map ρ' = (spLayerArgs l).map (Tm.eval ρ) ∧ Cmd.SatList rd ρ' spLayerRef.body ∧
    spLayerRef.rets.map (Tm.eval ρ') = [ρ (.leaf l 0), ρ (.leaf l 1)]

/-- A layer's call's words. -/
theorem spLayerAt_words {l : ℕ} {ρ' : LName → E} (h : SpLayerAt rd ρ l ρ') :
    ρ' .c0 = ρ (.c 0) ∧ ρ' .ep1 = (spEpTm l).eval ρ ∧ ρ' .key = (spKeyTm l).eval ρ ∧
      ρ' (.m 0) = ρ (.signed l 0) ∧ ρ' (.m 1) = ρ (.signed l 1) ∧ ρ' .bb = ρ .bb ∧
      ρ' (.leaf 0) = ρ (.leaf l 0) ∧ ρ' (.leaf 1) = ρ (.leaf l 1) := by
  obtain ⟨hp, -, hr⟩ := h
  simp only [spLayerRef, spLayerParams, spLayerArgs, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    at hp hr
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hr.1, hr.2⟩

/-! ## The index's words -/

/-- The index's positions in the three layers. -/
theorem position_eq {i : ℕ} (hi : i < 2 ^ 28) :
    Sphincs.position i 0 = (i / 32, i % 32) ∧ Sphincs.position i 1 = (i / 2 ^ 10, i / 32 % 32) ∧
      Sphincs.position i 2 = (0, i / 2 ^ 10) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> simp [Sphincs.position, Sphincs.layerHeights] <;> omega

/-- **The top windows' `G` cells sum to the top leaf's tree word.** -/
theorem sp_g_sum (h : Cmd.SatList rd ρ spLayers) :
    (spTop.eval ρ) = treeWord (spIndexOf ρ / 2 ^ 10) := by
  obtain ⟨hl, ht⟩ := sp_layers_arms h
  have a1 : spWinArm ρ 1 < 32 := (hl 1 (by omega)).1
  have hg : ∀ w < 3, ρ (.g w) =
      word (be24N (spWinArm ρ (w + 2) % 2 ^ spTopN w) (spTopLo w)) 0 := fun w hw => by
    have := (spTopArm_eqs (ht w hw).2).1
    simp only [spTopWindow, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true] at this
    exact this.1.2
  have a2 : spWinArm ρ 2 < 8 := (ht 0 (by omega)).1
  have a3 : spWinArm ρ 3 < 256 := (ht 1 (by omega)).1
  show ρ (.g 0) + ρ (.g 1) + ρ (.g 2) = _
  rw [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega)]
  have e := topG_sum (l₂ := spIndexOf ρ / 2 ^ 10) (by unfold spIndexOf; omega)
  rw [← e]
  have e0 : spWinArm ρ 2 % 2 ^ 3 = spIndexOf ρ / 2 ^ 10 % 2 ^ 3 := by
    unfold spIndexOf; simp only [Nat.reducePow]; omega
  have e1 : spWinArm ρ 3 % 2 ^ 8 = spIndexOf ρ / 2 ^ 10 / 2 ^ 3 % 2 ^ 8 := by
    unfold spIndexOf; simp only [Nat.reducePow]; omega
  have e2 : spWinArm ρ 4 % 2 ^ 7 = spIndexOf ρ / 2 ^ 10 / 2 ^ 11 % 2 ^ 7 := by
    unfold spIndexOf; simp only [Nat.reducePow]; omega
  show word (be24N (spWinArm ρ 2 % 2 ^ 3) 0) 0 + word (be24N (spWinArm ρ 3 % 2 ^ 8) 3) 0 +
    word (be24N (spWinArm ρ 4 % 2 ^ 7) 11) 0 = _
  rw [e0, e1, e2]

/-- **The index's words**: the bottom tree's and the top leaf's tree words, and each layer's key
cell its tree's and its leaf's words. -/
theorem sp_index_words (h : Cmd.SatList rd ρ spLayers) :
    spTree0.eval ρ = treeWord (spIndexOf ρ / 2 ^ 5) ∧ spTop.eval ρ = treeWord (spIndexOf ρ / 2 ^ 10) ∧
      ∀ l < 3, (spKeyTm l).eval ρ =
        treeWord (Sphincs.position (spIndexOf ρ) l).1 + indexWord (Sphincs.position (spIndexOf ρ) l).2 := by
  have htop := sp_g_sum h
  obtain ⟨p0, p1, p2, p3, p4, hi⟩ := sp_hx_pins h
  generalize spIndexOf ρ = i at htop p0 p1 p2 p3 p4 hi ⊢
  have ht0 : spTree0.eval ρ = treeWord (i / 2 ^ 5) := by
    have e := tree0_honest (index := i) hi
    rw [show i / 2 ^ 10 / 2 ^ 11 = i / 2 ^ 21 by simp only [Nat.reducePow]; omega,
      show i / 2 ^ 10 / 2 ^ 3 = i / 2 ^ 13 by simp only [Nat.reducePow]; omega] at e
    show ρ (.hx 4) + word (2 ^ 8) 0 * (ρ (.hx 3) + word (2 ^ 8) 0 * ρ (.hx 4)) +
      word (2 ^ 16) 0 * (ρ (.hx 1) + word (2 ^ 5) 0 * (ρ (.hx 2) + word (2 ^ 3) 0 * ρ (.hx 3))) = _
    rw [p4, p3, p1, p2]
    exact e
  refine ⟨ht0, htop, fun l hl => ?_⟩
  interval_cases l
  · show spTree0.eval ρ + word (2 ^ 56) 0 * ρ (.hx 0) = _
    rw [ht0, p0]
    exact key0_honest rfl
  · show spTop.eval ρ + word (2 ^ 56) 0 * ρ (.hx 1) = _
    rw [htop, p1]
    exact key1_honest rfl
  · show spTop.eval ρ * word (2 ^ 40) 0 = _
    rw [htop, mul_comm]
    exact key2_honest hi rfl

/-! ## The T cells -/

theorem indexWord_zero : indexWord 0 = 0 := by simp [indexWord_eq, word_zero]

theorem treeWord_zero : treeWord 0 = 0 := by simp [treeWord_eq, word_zero]

/-- A tree word is in `K`. -/
theorem inK_treeWord (a : ℕ) : IsInK (treeWord a) := (isInK_iff _).mpr ⟨_, rfl⟩

/-- A tree word plus a leaf word is in `K`. -/
theorem inK_tree_index (a b : ℕ) : IsInK (treeWord a + indexWord b) :=
  (isInK_iff _).mpr ⟨_, (ofK_add _ _).symm⟩

/-- **A T cell's limbs**: `ep + y (x + t)` with `ep`'s high limb zero and `x` in `K`. -/
theorem tcell_limbs {ep x : E} (hep : ep.limb 1 = 0) (hx : IsInK x) (t : ℕ) :
    (ep + yW * (x + word t 0)).limb 0 = ep.limb 0 ∧ (ep + yW * (x + word t 0)).limb 1 = x.limb 0 + K.ofBits t := by
  have hX : x + word t 0 = E.ofLimbs (x.limb 0 + K.ofBits t) 0 0 := by
    conv_lhs => rw [eq_ofK_limb hx]
    rw [ofK_eq_ofLimbs]
    show E.ofLimbs (x.limb 0 + K.ofBits t) (0 + K.ofBits 0) (0 + K.ofBits 0) = _
    rw [show K.ofBits 0 = 0 from rfl, add_zero]
  rw [hX, show yW = word 0 1 from rfl, sp_y_mul_low, limb_add, limb_add]
  simp [hep]

/-- **A FORS T cell** (`tf`, `tr`): `c[1] + y (key0 + t x^24)`, the address of the bottom layer's
tree and leaf at the type `t`. -/
theorem sp_tcell_key {pk : Sphincs.PublicKey} {m : HashSig.Message} (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m))
    (h : Cmd.SatList rd ρ spLayers) {t : ℕ} (ht : t < 256) :
    SpTCell (ρ (.c 0)) (ρ (.c 1) + yW * ((spKeyTm 0).eval ρ + word (t * 2 ^ 24) 0)) (spP pk) 0
      (Sphincs.position (spIndexOf ρ) 0).1 t (Sphincs.position (spIndexOf ρ) 0).2 := by
  obtain ⟨-, -, hk⟩ := sp_index_words h
  have hk0 := hk 0 (by omega)
  have hi := (sp_hx_pins h).2.2.2.2.2
  obtain ⟨hep, hep1⟩ := sp_ep_bytes hc (l := 0) (by omega)
  have hx : IsInK ((spKeyTm 0).eval ρ) := by rw [hk0]; exact inK_tree_index _ _
  have hl := tcell_limbs (ep := ρ (.c 1)) hep1 hx (t * 2 ^ 24)
  refine ⟨?_, sp_c0_bytes hc, ?_, ?_⟩
  · rw [(position_eq hi).1]
    omega
  · rw [hl.1]
    exact hep
  · rw [hl.2, hk0]
    exact keyLane_bytes _ ht _

/-- A lower layer's path's T cell, its tree word in the `y` limb. -/
theorem spTl_eval {l : ℕ} (hl : l < 2) : (spTl l).eval ρ =
    (spEpTm l).eval ρ + yW * ((if l = 0 then spTree0 else spTop).eval ρ + word spTreeType 0) := by
  unfold spTl
  rw [ite_eq_right (by omega)]
  rfl

/-- The top layer's path's T cell, `ep_2 + y SP_TREE_TYPE`. -/
theorem spTl2_eval : (spTl 2).eval ρ = (spEpTm 2).eval ρ + word 0 spTreeType := by
  unfold spTl
  rw [ite_eq_left rfl]
  rfl

/-- **A path's T cell** `ep_l + y (tree_l + SP_TREE_TYPE)`: the address of layer `l`'s tree. -/
theorem sp_tcell_path {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) (h : Cmd.SatList rd ρ spLayers) {l : ℕ} (hl : l < 3) :
    SpTCell (ρ (.c 0)) ((spTl l).eval ρ) (spP pk) l (Sphincs.position (spIndexOf ρ) l).1
      Sphincs.OverPermutation.AddressType.tree 0 := by
  obtain ⟨ht0, htop, -⟩ := sp_index_words h
  have hi := (sp_hx_pins h).2.2.2.2.2
  obtain ⟨pos0, pos1, pos2⟩ := position_eq hi
  obtain ⟨hep, hep1⟩ := sp_ep_bytes hc hl
  have hkl : ∀ tree : ℕ, K.toBytes ((treeWord tree).limb 0 + K.ofBits spTreeType) =
      HashSig.bigEndian 3 tree ++ HashSig.bigEndian 1 Sphincs.OverPermutation.AddressType.tree ++ HashSig.bigEndian 4 0 := by
    intro tree
    have e := keyLane_bytes tree (t := 2) (by norm_num) 0
    rw [indexWord_zero, add_zero] at e
    exact e
  interval_cases l
  · have hx : IsInK (spTree0.eval ρ) := by rw [ht0]; exact inK_treeWord _
    have hl := tcell_limbs (ep := (spEpTm 0).eval ρ) hep1 hx spTreeType
    rw [spTl_eval (by omega), ite_eq_left rfl]
    refine ⟨by rw [pos0]; omega, sp_c0_bytes hc, ?_, ?_⟩
    · rw [hl.1]
      exact hep
    · rw [hl.2, ht0, pos0]
      exact hkl _
  · have hx : IsInK (spTop.eval ρ) := by rw [htop]; exact inK_treeWord _
    have hl := tcell_limbs (ep := (spEpTm 1).eval ρ) hep1 hx spTreeType
    rw [spTl_eval (by omega), ite_eq_right (by omega)]
    refine ⟨by rw [pos1]; simp only [Nat.reducePow]; omega, sp_c0_bytes hc, ?_, ?_⟩
    · rw [hl.1]
      exact hep
    · rw [hl.2, htop, pos1]
      exact hkl _
  · rw [spTl2_eval]
    refine ⟨by rw [pos2]; omega, sp_c0_bytes hc, ?_, ?_⟩
    · rw [limb_add]
      show K.toBytes (((spEpTm 2).eval ρ).limb 0 + K.ofBits 0) = _
      rw [show K.ofBits 0 = 0 from rfl, add_zero]
      exact hep
    · rw [limb_add, hep1, zero_add, pos2]
      have e := hkl 0
      rwa [treeWord_zero, show (0 : E).limb 0 = 0 from rfl, zero_add] at e

/-- **A layer's call reads `P` and its key's tree and leaf.** -/
theorem spLayerCells_of {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) (h : Cmd.SatList rd ρ spLayers) {l : ℕ} (hl : l < 3)
    {ρ' : LName → E} (hat : SpLayerAt rd ρ l ρ') :
    SpLayerCells ρ' (spP pk) l (Sphincs.position (spIndexOf ρ) l).1 (Sphincs.position (spIndexOf ρ) l).2 := by
  obtain ⟨w0, we, wk, -⟩ := spLayerAt_words hat
  obtain ⟨-, -, hk⟩ := sp_index_words h
  have hi := (sp_hx_pins h).2.2.2.2.2
  obtain ⟨pos0, pos1, pos2⟩ := position_eq hi
  refine ⟨by rw [w0]; exact sp_c0_bytes hc, by rw [we]; exact (sp_ep_bytes hc hl).1,
    by rw [we]; exact (sp_ep_bytes hc hl).2, by rw [wk, hk l hl]; exact inK_tree_index _ _, ?_,
    fun t ht => by rw [wk, hk l hl]; exact keyLane_bytes _ ht _⟩
  interval_cases l
  · rw [pos0]; omega
  · rw [pos1]; simp only [Nat.reducePow]; omega
  · rw [pos2]; omega

/-! ## Verification -/

/-- **`verify_lean_sphincs`'s commands and its calls verify the signature they read**, the claim's
cells a key's and a message's, on a memory image's reader and main's window table. -/
theorem sp_verify (hs : Cmd.SatList rd ρ sphincsRef) (hr : ImageReader rd) (hb : ByteBits rd (ρ .bb))
    {pk : Sphincs.PublicKey} {m : HashSig.Message} (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m))
    {ρl : ℕ → LName → E} (hl : ∀ l < 3, SpLayerAt rd ρ l (ρl l)) :
    Sphincs.OverPermutation.verifyWithKeccak pk m (spSigOf ρ ρl) = true := by
  obtain ⟨-, -, -, hL, -⟩ := sp_ref_parts hs
  have hi := (sp_hx_pins hL).2.2.2.2.2
  obtain ⟨pos0, pos1, pos2⟩ := position_eq hi
  have hP := length_spP pk
  obtain ⟨harm, -⟩ := sp_layers_arms hL
  have a1 : spWinArm ρ 1 < 32 := (harm 1 (by omega)).1
  -- each layer's key
  have hw : ∀ l < 3, Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) keccakF1600 (spP pk) l
      (Sphincs.position (spIndexOf ρ) l).1 (Sphincs.position (spIndexOf ρ) l).2
      (slotValue (ρ (.signed l 0)) (ρ (.signed l 1))) (spCounterBytes (ρl l) ++ spChainBytes (ρl l))) =
      some (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1))) := fun l hl' => by
    obtain ⟨-, -, -, hm0, hm1, hbb, hl0, hl1⟩ := spLayerAt_words (hl l hl')
    have e := sl_sound hr (by rw [hbb]; exact hb) (hl l hl').2.1 hP (spLayerCells_of hc hL hl' (hl l hl'))
    rwa [hm0, hm1, hl0, hl1] at e
  have hctr : ∀ l, (spCounterBytes (ρl l)).length = 4 := fun l => by simp [spCounterBytes]
  have hch : ∀ l, (spChainBytes (ρl l)).length = Sphincs.chainCount * Sphincs.OverPermutation.valueBytes := fun l => by
    rw [spChainBytes, length_flatMap_range (length_spChainValue _)]
    rfl
  have hpath : ∀ l < 3, Sphincs.OverPermutation.chunks (spPathBytes ρ l) Sphincs.OverPermutation.valueBytes =
      (List.range (Sphincs.layerHeights.getD l 0)).map (lSib ρ l) := fun l _ =>
    chunks_flatMap (f := lSib ρ l) (k := Sphincs.OverPermutation.valueBytes) (by decide) (fun _ => length_slotValue _ _) _
  -- the lower layers' paths
  have hlow : ∀ l < 2, Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 (spP pk) l
      (Sphincs.position (spIndexOf ρ) l).1) (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1)))
      (Sphincs.position (spIndexOf ρ) l).2 (Sphincs.OverPermutation.chunks (spPathBytes ρ l) Sphincs.OverPermutation.valueBytes)) =
      slotValue (ρ (.signed (l + 1) 0)) (ρ (.signed (l + 1) 1)) := fun l hl' => by
    have e := sp_low_path hP (sp_tcell_path hc hL (by omega : l < 3)) (spLowArm_eqs (harm l hl').2).1
    rw [hpath l (by omega)]
    have h5 : Sphincs.layerHeights.getD l 0 = 5 := by interval_cases l <;> rfl
    have hleaf : (Sphincs.position (spIndexOf ρ) l).2 = spWinArm ρ l % 32 := by
      interval_cases l
      · rw [pos0]; unfold spIndexOf; omega
      · rw [pos1]; unfold spIndexOf; omega
    rw [h5, hleaf]
    exact e
  -- the top layer's path
  have htop : Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 (spP pk) 2
      (Sphincs.position (spIndexOf ρ) 2).1) (slotValue (ρ (.leaf 2 0)) (ρ (.leaf 2 1)))
      (Sphincs.position (spIndexOf ρ) 2).2 (Sphincs.OverPermutation.chunks (spPathBytes ρ 2) Sphincs.OverPermutation.valueBytes)) = spPkRoot pk := by
    have hc2 := sp_tcell_path hc hL (l := 2) (by omega)
    rw [pos2] at hc2
    have e := sp_top_path hP hc2 hL
    rw [hpath 2 (by omega), sp_root_canon hc] at *
    have hleaf : (Sphincs.position (spIndexOf ρ) 2).2 = topLeaf (spWinArm ρ 2) (spWinArm ρ 3) (spWinArm ρ 4 % 128) := by
      rw [pos2, topLeaf]
      unfold spIndexOf
      simp only [Nat.reducePow]
      omega
    rw [hleaf, show (Sphincs.position (spIndexOf ρ) 2).1 = 0 by rw [pos2]]
    exact e
  -- FORS
  have hF := sp_fors_sound hs hP (sp_tcell_key hc hL (t := 3) (by norm_num))
    (sp_tcell_key hc hL (t := 4) (by norm_num))
  show Id.run (Sphincs.OverPermutation.verifyBytes (m := Id) keccakF1600 pk.bytes.toList m.bytes.toList
    (spSigOf ρ ρl).bytes.toList) = true
  rw [spSigOf_bytes, spSigBytes_eq]
  exact verifyBytes_of keccakF1600 (by simp) (by simp) (length_spRandBytes ρ) (length_spForsBytes ρ)
    (by rw [length_spLayerBytes]; rfl) (by rw [length_spLayerBytes]; rfl) (by rw [length_spLayerBytes]; rfl)
    (sp_messageDigest hs hr hb hc) hF
    (verifyLayer_of _ (hctr 0) (hch 0) (hw 0 (by omega)) (hlow 0 (by omega)))
    (verifyLayer_of _ (hctr 1) (hch 1) (hw 1 (by omega)) (hlow 1 (by omega)))
    (verifyLayer_of _ (hctr 2) (hch 2) (hw 2 (by omega)) htop)

/-! ## The claim's cells -/

/-- **The hashed cells are a claim's**: `canonical_claim`'s rows V1 and Q1, the check row A and the
rebuilds of `c[4]` and `c[7]` (`sp_canon_claim`). -/
theorem sp_cells_claim (hs : Cmd.SatList rd ρ sphincsRef) : ∃ cl : Node.LeanSphincsClaim, cl.cells = spCs ρ := by
  obtain ⟨hpro, -⟩ := sp_ref_parts hs
  simp only [spPrologue, Cmd.satList_append] at hpro
  obtain ⟨⟨⟨⟨⟨⟨hc, -⟩, -⟩, -⟩, hdig⟩, -⟩, -⟩ := hpro
  simp only [spCanon, Cmd.satList_cons, Cmd.satList_nil, and_true] at hc hdig
  obtain ⟨hV, hQ, h4, hA, h7⟩ := hc
  rw [show spCs ρ = canonCells (fun i => ρ (.c i)) from (canonCells_eq_map _).symm]
  exact sp_canon_claim hV.2.2 hQ.2.2 hA.2.2 h4 h7 (keccakHolds_tops hdig.2.2 7)

/-! ## Linked -/

/-- **The three layers' calls**, at the link map's words of `σ`. -/
def SpLayersAt (rd : Reader) (σ : Val) (ρl : ℕ → LName → E) : Prop :=
  ∀ l < 3, SpLayerAt rd (sphMap.rho σ) l (ρl l)

/-- The layers' calls' valuations at a frame map: `sp_layer`'s link map's words of the frame of each
call's arguments and returns. -/
noncomputable def spLayersOf (τ : Val) (V : B1.FrameMap) : ℕ → LName → E :=
  fun l ↦ slMap.rho (V (fn_idx% «sp_layer») ((spLayerArgs l).map (Tm.eval (sphMap.rho τ)))
    ((spLayerRetNames l).map (sphMap.rho τ)))

/-- **The layers' calls hold at a frame map**: under a call relation that unfolds at `V` in a program
whose `sp_layer` is the core function, each layer's call's frame satisfies `sp_layer`'s commands
(`SphincsObl.spLayersAt_of_frames` at the guest's program). -/
theorem spLayersAt_of_framesP {P : Program} {C : CallRel} {V : B1.FrameMap} {σ : Val} {rest : List Stmt}
    {next : Prop} {kret : List E → Prop} (hP : P.find? fn_idx% «sp_layer» = some Fn.«sp_layer».core)
    (hV : B1.UnfoldsVP P rd C V) (hh : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) :
    SpLayersAt rd σ (spLayersOf σ V) := fun l hl =>
  sp_layer_frame hP hV (sphincs_calls hh l hl)

/-- **`verify_lean_sphincs(signer, tabs)` is sound**, inline in `main_loop3` as `sphSeg`: the claim
at the pointer is the Keccak-256 of the claim's cells, those are a claim's, and when they are a key's
and a message's, on a memory image's reader and main's window table, the signature the check and its
layers' calls read verifies the message under the key. -/
theorem verify_lean_sphincs_sound :
    verify_lean_sphincs_sound_Spec sphSeg sphSigner sphBb (fun τ => spCs (sphMap.rho τ)) fn_idx% «sp_layer»
      spLayerR SpLayersAt (fun τ ρl => spSigOf (sphMap.rho τ) ρl) := by
  intro C rd hC σ rest next kret hb
  obtain ⟨hr, hs, hsig, hbb⟩ := sphincs_fwd_le hC hb
  refine ⟨hr, ?_, sp_cells_claim hs, fun pk m hcan himg hbyte ρl hl =>
    sp_verify hs himg (by rw [hbb]; exact hbyte) hcan hl⟩
  rw [← hsig]
  exact sp_claim_sound hs

end
end LeanVM.Guest.B1.Sig
