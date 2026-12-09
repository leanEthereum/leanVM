/-
  LeanVM.Guest.B1.Sig.SphLayers

  A layer of `verify_sig_lean_sphincs`'s hypertree, with its `sp_wots` frame's meaning: the
  statement's one-time leaf and the root its path reaches.
-/

module

public import LeanVM.Guest.B1.Sig.SphLayer

/-!
# A layer, whole

`sph_layer`: on the names' words `ρ` of a digest number `N` (`SpBits`), layer `l` signing the value
`M` (the window at byte `2` of `layerSigned l`), its counter and encoding (`sph_counter`,
`sph_enc`), its `sp_wots` frame's meaning at the call's words (`SpWotsOk`, `otsLeaf_of_ok`), its
side bit and its path (`sph_path`): the statement's `otsLeaf` of the layer's signature is some leaf
`V`, and the root's cells hold the window `rootW` of `treeFold` of `V`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (eOfNat)

@[expose] public section

theorem treeFold_eq (seed : BitVec 144) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (path : ℕ → Sphincs.Digest) (h : ℕ) (v : Sphincs.Digest) :
    Sphincs.Verification.treeFold (m := Id) keccakF1600 seed layer tree leaf path h v =
      Sphincs.foldPath (m := Id) (fun level nodeIndex => Sphincs.Verification.tweakableHash (m := Id)
        keccakF1600 seed (.node layer tree (level + 1) nodeIndex)) leaf.val path h v := rfl

theorem layerHeightN_cases (l : ℕ) : layerHeightN l = 8 ∨ layerHeightN l = 10 := by
  unfold layerHeightN; split <;> simp

/-- **Layer `l`, from its counter**: given the counter's word `ctr` (`sph_counter`) and the
encoding sponge, the statement's one-time leaf of its signature is some `V`, and its root's cells
hold the window `rootW` of the root `treeFold` reaches from `V` up the path the signature reads. -/
theorem sph_layer_of {rd : Reader} {ρ : SphName → E} {N : ℕ}
    (hb : SpBits ρ N) (seed : BitVec 144) (hseed : ρ .seedLo = spSeedLo seed)
    (htail : ρ .seedTail = eOfNat128 (seed.toNat / 2 ^ 128))
    (l : Sphincs.Layer) {M : ℕ} (hM : M < 2 ^ 144)
    (hs0 : (layerSigned l.val 0).eval ρ = wcell 1 M 0) (hs1 : (layerSigned l.val 1).eval ρ = wcell 1 M 1)
    {a starts : ℕ → ℕ} (hst : ∀ i, starts i < 2 ^ 144) {ctr : ℕ} (hctrlt : ctr < 2 ^ 32)
    (hc : (counterT l.val).eval ρ = eOfNat ctr)
    (hbe : Sphincs.bigEndianBytes 4 (sphCounter ρ l.val) = leBytes ctr 4)
    (hsp : Cmd.SatList rd ρ (spongeW (fun _ _ => .const 0) (encMsg l.val) 72 (spWin 2)
      [vT (.enc l.val 0), vT (.enc l.val 1)]))
    (hok : SpWotsOk rd a starts [ρ .seedLo, (layerC1 l.val).eval ρ, (layerC2 l.val).eval ρ,
      ρ (.enc l.val 0), ρ (.enc l.val 1), ρ (.lside l.val)]
      [ρ (.lleaf l.val 0), ρ (.lleaf l.val 1), ρ (.lbit l.val)])
    (hpost : Cmd.SatList rd ρ (layerPost l.val))
    (sig : Sphincs.SignatureFields) (hctr : (sig.layers l).counter = sphCounter ρ l.val)
    (hch : (sig.layers l).chainValues = fun i => dgN (starts i.val))
    (hpath : ∀ j, (sig.layers l).authenticationPath j = sphLayerSib ρ l.val j.val) :
    ∃ V < 2 ^ 144, Sphincs.Verification.otsLeaf (m := Id) keccakF1600 seed l
        (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N)) (dgN M)
        (sig.layers l).counter (sig.layers l).chainValues = some (dgN V) ∧
      ρ (.lroot l.val 0) = wcell (layerPath l.val).rootW (Sphincs.Verification.treeFold (m := Id)
        keccakF1600 seed l (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N))
        (Sphincs.Verification.layerPath sig l) (Sphincs.layerHeight l) (dgN V)).toNat 0 ∧
      ρ (.lroot l.val 1) = wcell (layerPath l.val).rootW (Sphincs.Verification.treeFold (m := Id)
        keccakF1600 seed l (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N))
        (Sphincs.Verification.layerPath sig l) (Sphincs.layerHeight l) (dgN V)).toNat 1 := by
  have hl3 : l.val < 3 := l.isLt
  have henc := sph_enc hb seed hseed htail l hM hctrlt hs0 hs1 hc
    (counter := (sig.layers l).counter) (by rw [hctr]; exact hbe) hsp
  -- the one-time leaf
  rw [hseed, sp_layerC1 hb htail l, sp_layerC2 hb l, henc.1, henc.2] at hok
  have htree : (Sphincs.treeOfIndex l (spIdx N)).val < 2 ^ 24 :=
    lt_trans (sphTree_lt N l) (by norm_num)
  obtain ⟨b, hb2, -, hrets, hots⟩ := otsLeaf_of_ok seed l (Sphincs.treeOfIndex l (spIdx N))
    (Sphincs.leafOfIndex l (spIdx N)) htree (dgN M) (sig.layers l).counter hst hok
  set V := spOtsLeafV seed l.val (Sphincs.treeOfIndex l (spIdx N)).val
    (Sphincs.leafOfIndex l (spIdx N)).val a starts with hVdef
  have hV : V < 2 ^ 144 := hashV_lt _ _
  simp only [List.cons.injEq, and_true] at hrets
  obtain ⟨hl0, hl1, hbit⟩ := hrets
  -- the side
  simp only [layerPost, Cmd.satList_cons] at hpost
  obtain ⟨hsd, hwins⟩ := hpost
  have hbL : b = spLeafL N l % 2 := by
    have e : lit (spLeafL N l % 2) = lit b := by
      rw [← sp_sideT hb l, ← hbit]
      exact hsd
    exact (lit_inj (by omega) (by omega) e).symm
  subst hbL
  -- the path
  rw [Cmd.satList_unroll] at hwins
  have hrw : (layerPath l.val).rootW < 8 := by
    show (if l.val = 2 then 0 else 1) < 8
    split <;> omega
  obtain ⟨hw, r0, r1⟩ := sph_path (layerPath l.val) (layerHeightN_cases l.val) (L := spLeafL N l)
    (V0 := V) hV hrw (win := fun w => .lwin l.val w) (rc := fun w => .lwinRc l.val w)
    (spelled := fun w => spelledT lval (layerOff l.val) 0 (layerHeightN l.val) w)
    (lead := fun _ _ => []) (fun w hw => hwins w (Nat.zero_le _) hw)
    (fun w hw => sp_spelled_layer hb l hw)
    (fun _ => ⟨by simpa [layerPath, vT, Tm.eval] using hl0, by simpa [layerPath, vT, Tm.eval] using hl1⟩)
    (fun z j hz => by
      have hz0 : z ≠ 0 := by omega
      simp only [layerPath, hz0, ↓reduceIte])
  -- the fold
  have hhN := layerHeightN_eq l
  have hleaf := spLeafL_lt (N := N) l
  have hlh : Sphincs.layerHeight l ≤ 10 := by unfold Sphincs.layerHeight; split <;> omega
  have hfold := foldPath_spPathV (n0 := Sphincs.layerHeight l) (V0 := V)
    (H := pathH ρ (layerPath l.val)) (L := spLeafL N l)
    (S := fun z => sibV ρ (layerPath l.val) z (pathK (layerPath l.val).height (spLeafL N l) (pathWin z)))
    (node := fun level nodeIndex => Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
      (.node l (Sphincs.treeOfIndex l (spIdx N)) (level + 1) nodeIndex))
    (sib := Sphincs.Verification.layerPath sig l)
    (fun z hz => by
      have hpw : pathWin z < 3 := by unfold pathWin; omega
      simp only [Sphincs.Verification.layerPath, hz, ↓reduceDIte]
      rw [hpath, sibV, dgN_valueOf]
      have hk : logG (ρ (.lwin l.val (pathWin z))) (winArms (layerHeightN l.val) (pathWin z)) =
          pathK (layerPath l.val).height (spLeafL N l) (pathWin z) :=
        logG_eq (Nat.mod_lt _ (by positivity))
          (le_trans (Nat.pow_le_pow_right (by norm_num)
            (winBits_le (layerHeightN_cases l.val) hpw)) (by norm_num)) (hw _ hpw)
      simp only [sphLayerSib, hk]
      rfl)
    (fun _ => BitVec.isLt _)
    (fun z hz A B hA hB => by
      have hz' : z + 1 ≤ layerHeightN l.val := by omega
      have hp : pathH ρ (layerPath l.val) z A B = nodeHV (spSeedLo seed) (spC1 seed l (spTree N l))
          (spC2 (spTree N l) 2 0 (z + 1)) (eOfNat128 (ofLE (spAdrsHiBytes (spLeafL N l / 2 ^ (z + 1)))))
          A B := by
        rw [← hseed, ← sp_layerC1 hb htail l, ← sp_layerC2s hb l (by omega) hz',
          ← sp_layerIdx hb l hz']
        rfl
      have e := hashV_node seed .tree (layer := l.val) (tree := spTree N l) (keyPair := 0)
        (height := z + 1) (idx := spLeafL N l / 2 ^ (z + 1)) (by omega)
        (lt_trans (sphTree_lt N l) (by norm_num)) (by norm_num) (by omega)
        (lt_of_le_of_lt (Nat.div_le_self _ _)
          (lt_of_lt_of_le hleaf (Nat.pow_le_pow_right (by norm_num) (by omega)))) hA hB
      have hw2 : Sphincs.AddressType.tree.word = 2 := rfl
      rw [hw2] at e
      rw [hp, nodeHV]
      exact e)
    (fun _ _ _ => hashV_lt _ _) hV (Sphincs.layerHeight l) (le_refl _)
  have hroot : (Sphincs.Verification.treeFold (m := Id) keccakF1600 seed l
      (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N))
      (Sphincs.Verification.layerPath sig l) (Sphincs.layerHeight l) (dgN V)).toNat =
      spPathV (pathH ρ (layerPath l.val)) (spLeafL N l)
        (fun z => sibV ρ (layerPath l.val) z (pathK (layerPath l.val).height (spLeafL N l) (pathWin z)))
        V (layerPath l.val).height := by
    refine hfold.trans ?_
    show _ = spPathV _ _ _ V (layerHeightN l.val)
    rw [hhN]
  refine ⟨V, hV, ?_, r0.trans (by rw [hroot]), r1.trans (by rw [hroot])⟩
  rw [hch]
  exact hots

/-- **Layer `l`**: `sph_layer_of`, its counter read off the byte table (`sph_counter`). -/
theorem sph_layer {κ : ℕ} (hκ : κ ≤ 32) {L : MemoryImage κ} {ρ : SphName → E} {N : ℕ}
    (hb : SpBits ρ N) (seed : BitVec 144) (hseed : ρ .seedLo = spSeedLo seed)
    (htail : ρ .seedTail = eOfNat128 (seed.toNat / 2 ^ 128)) (hbb : ByteBits L.read (ρ .byteBits))
    (l : Sphincs.Layer) {M : ℕ} (hM : M < 2 ^ 144)
    (hs0 : (layerSigned l.val 0).eval ρ = wcell 1 M 0) (hs1 : (layerSigned l.val 1).eval ρ = wcell 1 M 1)
    {a starts : ℕ → ℕ} (hst : ∀ i, starts i < 2 ^ 144)
    (hpre : Cmd.SatList L.read ρ (layerPre l.val))
    (hok : SpWotsOk L.read a starts [ρ .seedLo, (layerC1 l.val).eval ρ, (layerC2 l.val).eval ρ,
      ρ (.enc l.val 0), ρ (.enc l.val 1), ρ (.lside l.val)]
      [ρ (.lleaf l.val 0), ρ (.lleaf l.val 1), ρ (.lbit l.val)])
    (hpost : Cmd.SatList L.read ρ (layerPost l.val))
    (sig : Sphincs.SignatureFields) (hctr : (sig.layers l).counter = sphCounter ρ l.val)
    (hch : (sig.layers l).chainValues = fun i => dgN (starts i.val))
    (hpath : ∀ j, (sig.layers l).authenticationPath j = sphLayerSib ρ l.val j.val) :
    ∃ V < 2 ^ 144, Sphincs.Verification.otsLeaf (m := Id) keccakF1600 seed l
        (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N)) (dgN M)
        (sig.layers l).counter (sig.layers l).chainValues = some (dgN V) ∧
      ρ (.lroot l.val 0) = wcell (layerPath l.val).rootW (Sphincs.Verification.treeFold (m := Id)
        keccakF1600 seed l (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N))
        (Sphincs.Verification.layerPath sig l) (Sphincs.layerHeight l) (dgN V)).toNat 0 ∧
      ρ (.lroot l.val 1) = wcell (layerPath l.val).rootW (Sphincs.Verification.treeFold (m := Id)
        keccakF1600 seed l (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N))
        (Sphincs.Verification.layerPath sig l) (Sphincs.layerHeight l) (dgN V)).toNat 1 := by
  simp only [layerPre, appR_eq, Cmd.satList_append] at hpre
  obtain ⟨hbytes, hsp⟩ := hpre
  obtain ⟨ctr, hctrlt, hc, hbe⟩ := sph_counter hκ hbb hbytes
  exact sph_layer_of hb seed hseed htail l hM hs0 hs1 hst hctrlt hc hbe hsp hok hpost sig hctr hch hpath

end
end LeanVM.Guest.B1.Sig
