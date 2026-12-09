/-
  LeanVM.Guest.B1.Sig.SphincsTermsCheck

  `verify_sig_lean_sphincs`'s digest-derived terms have the affine forms of their bit sums, by
  the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsTermsDefs
import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core

/-!
# The terms' forms, checked

Each check equates a term of `sphincsRef` with a bit sum (`bitsTmE`) by their affine forms
(`Tm.affEq`), for every tree, layer, height and window the guest has: the FORS leaves' and the
layers' shifts, the windows' spelled values, the sides, the digest's cells, the second call's
first cell past the FORS leaves, the address cells and the payloads' first two bytes.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

@[expose] public section

theorem chk_vals : ∀ c < 28, ∀ z < 10,
    Tm.affEq (vals (10 * c + z)) (bitsTmE (fidxBits c z) 0) = true := by decide +kernel

theorem chk_lval : ∀ l < 3, ∀ z < layerHeightN l,
    Tm.affEq (lval (layerOff l + z)) (bitsTmE (((leafBitsL l).drop z).map .pos) 0) = true := by
  decide +kernel

theorem chk_spelled_fors : ∀ c < 28, ∀ w < 3,
    Tm.affEq (spelledT vals (10 * c) c 10 w)
      (bitsTmE ((((fbits c).drop (3 * w)).take (winBits 10 w)).map .pos) 0) = true := by
  decide +kernel

theorem chk_spelled_layer : ∀ l < 3, ∀ w < 3,
    Tm.affEq (spelledT lval (layerOff l) 0 (layerHeightN l) w)
      (bitsTmE ((((leafBitsL l).drop (3 * w)).take (winBits (layerHeightN l) w)).map .pos) 0) =
        true := by
  decide +kernel

theorem chk_side : ∀ l < 3, Tm.affEq (sideT l) (bitsTmE (((leafBitsL l).take 1).map .pos) 0) = true := by
  decide +kernel

theorem chk_cell0 :
    Tm.affEq (.add (mdCell 0 16).1 (cT (placeSum 0 16))) (bitsTmE (segBits 0 128) 0) = true := by
  decide +kernel

theorem chk_cell1 :
    Tm.affEq (.add (mdCell 16 16).1 (cT (placeSum 16 16))) (bitsTmE (segBits 128 128) 0) = true := by
  decide +kernel

theorem chk_high :
    Tm.affEq (.add (.add (mdCell 32 3).1 (cT (placeSum 32 3))) highRestT)
      (.add (bitsTmE (segBits 256 56) 0) (.mul (vT .unByte) (cT (2 ^ 56)))) = true := by
  decide +kernel

theorem chk_c1b :
    Tm.affEq c1b (.add (vT .seedTail) (bitsTmE (segZero 120 ++ segBits 280 2) 0)) = true := by
  decide +kernel

theorem chk_forsC2 : ∀ h < 11,
    Tm.affEq (forsC2 h) (bitsTmE (c2Seg ((treeBitsL 0).map .pos) 3 ((leafBitsL 0).map .pos) h) 0) =
      true := by
  decide +kernel

theorem chk_roots :
    Tm.affEq (.add (.add t2b keyb) (cT (2 ^ 42)))
      (bitsTmE (c2Seg ((treeBitsL 0).map .pos) 4 ((leafBitsL 0).map .pos) 0) 0) = true := by
  decide +kernel

theorem chk_layerC2 : ∀ l < 3,
    Tm.affEq (layerC2 l) (bitsTmE (c2Seg ((treeBitsL l).map .pos) 0 ((leafBitsL l).map .pos) 0) 0) =
      true := by
  decide +kernel

theorem chk_enc : ∀ l < 3,
    Tm.affEq (.add (layerC2 l) (cT 7696581394432))
      (bitsTmE (c2Seg ((treeBitsL l).map .pos) 7 ((leafBitsL l).map .pos) 0) 0) = true := by
  decide +kernel

theorem chk_layerC2s : ∀ l < 3, ∀ z < 11,
    Tm.affEq (layerC2s l z) (bitsTmE (c2Seg ((treeBitsL l).map .pos) 2 [] z) 0) = true := by
  decide +kernel

theorem chk_forsIdx : ∀ c < 28, ∀ z < 11,
    Tm.affEq (forsIdx c z) (bitsTmE (hiSeg (fidxBits c z)) 0) = true := by
  decide +kernel

theorem chk_layerIdx : ∀ l < 3, ∀ z < 11, z ≤ layerHeightN l →
    Tm.affEq (layerIdx l z) (bitsTmE (hiSeg (((leafBitsL l).drop z).map .pos)) 0) = true := by
  decide +kernel

end
end LeanVM.Guest.B1.Sig
