/-
  LeanVM.Guest.B1.Sig.SphincsSoundKey

  The FORS block of `verify_sig_lean_sphincs` (`lean_ethereum.py`) against EthLib's leanSPHINCS:
  the FORS key the guest computes is `forsRecover` of the openings `sphincsSigOf` reads, at the
  digest's index and leaves.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSoundFors
public import LeanVM.Guest.B1.Sig.SphincsSoundAddrs
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SphincsBridgeCells

/-!
# The FORS key, sound

`SphincsSoundFors.sForsBlock_sound` gives the FORS key as the `hcell` of `P`, `A0`,
`key + FORS_ROOTS` and the roots `fRootE` (leaf `fLeafE`, nodes `fNodeE` at `fAdrE`). Here:

* `fAdrE_eq`, `fRootE_eq`: `fAdrE` at `A1 = key + FORS_TREE` is `forsAdrCell`
  (`adrsCell1_add_words23`), so `fRootE` is `forsRootCell`, the root `treeRecover` reaches
  (`treeRecover_cellsS`);
* `sForsSib_eq`, `forsTreeBase_eq`: the siblings and secrets at `SphincsSig`'s positions;
* `forsKey_sound`: the FORS key is `forsRecover` of `sForsOpeningOf` (`forsRecover_cellsS`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat)
open EthLib.Cryptography.Sphincs (OtsKey forsRecover digestIndex digestLeaves)
open EthLib.Cryptography.Sphincs.Constants (FORS_TREES)

@[expose] public section

/-! ## Addresses -/

/-- **A FORS node's address cell** (`sp_fors_at`), at the key pair's `A1 + FORS_TREE`: height `z`,
its index across the trees. -/
theorem fAdrE_eq {kp c z s : Nat} (hc : c < 24) (hz : z ≤ 10) (hs : s < 2 ^ 10) :
    fAdrE (adrsCell1 3 kp 0 0) c z s = forsAdrCell kp c z s := by
  have hi := fIdx_lt hc hz hs
  have hA := a1Hi_lt (h := z) (i := fIdx c z s) (by omega) hi
  have hF : c * 2 ^ (10 - z) + s >>> z = fIdx c z s := by
    simp only [fIdx]
    ring
  rw [forsAdrCell, hF, fAdrE, ← lit_hi hA, ← adrsCell1_add_words23 3 kp z (fIdx c z s)]
  congr 2
  rw [beWordAt_three_of_lt_pow16 hi, beWordAt_two_of_lt (by omega)]
  unfold a1Hi
  omega

/-- **A FORS tree's root over the guest's nodes** is `forsRootCell`'s. -/
theorem fRootE_eq (pp a0 secret : E) {kp c s : Nat} (hc : c < 24) (hs : s < 2 ^ 10) (sib : Nat → E) :
    fRootE pp a0 (adrsCell1 3 kp 0 0) c s secret sib = forsRootCell pp a0 kp c s secret sib := by
  rw [fRootE, forsRootCell, fLeafE, forsLeafCell, fAdrE_eq hc (by norm_num) hs]
  refine pFold_congr_lt _ _ 10 _ fun l hl => funext fun v => ?_
  rw [fNodeE, forsNodeCell, fAdrE_eq hc (by omega) hs]

/-- Roots agree when their siblings agree below height `10`. -/
theorem forsRootCell_congr (pp a0 secret : E) (kp c s : Nat) {sib sib' : Nat → E}
    (h : ∀ z < 10, sib z = sib' z) :
    forsRootCell pp a0 kp c s secret sib = forsRootCell pp a0 kp c s secret sib' := by
  refine pFold_congr_lt _ _ 10 _ fun l hl => funext fun v => ?_
  rw [forsNodeCell, forsNodeCell, h l hl]

/-! ## Positions -/

/-- Where `sForsLevels … c m z x` hints level `j`'s children. -/
def sForsPos (c : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, x, _ => x
  | m + 1, z, x, j => if j = z then x else sForsPos c m (z + 1) (x + forsLevelWidth c z) j

variable {rd : Reader} {σ : Val}

/-- `sForsSib`'s siblings, at `sForsPos`. -/
theorem sForsSib_eq (bit : Nat → V) (c : Nat) :
    ∀ (m z x j : Nat), z ≤ j → j < z + m →
      sForsSib σ bit c m z x j = siblingOf σ (bit (10 * c + j)) (sForsPos c m z x j)
  | 0, _, _, _, _, h => absurd h (by omega)
  | m + 1, z, x, j, h1, h2 => by
      by_cases hj : j = z
      · subst hj; simp [sForsSib, sForsPos]
      · simp only [sForsSib, sForsPos, hj, ↓reduceIte]
        exact sForsSib_eq bit c m (z + 1) (x + forsLevelWidth c z) j (by omega) (by omega)

/-- The FORS siblings at `SphincsSig`'s positions. -/
theorem sForsPos_kid : ∀ c < 24, ∀ z < 10,
    sForsPos c 10 0 (forsTreeBase 1382 c + forsLeafWidth c) z = sForsKid c z := by decide +kernel

/-- The FORS secrets at `SphincsSig`'s positions. -/
theorem forsTreeBase_eq : ∀ c < 24, forsTreeBase 1382 c = sForsBase c := by decide +kernel

/-- The FORS key's output. -/
theorem sForsB_out : sForsB.2.2 = 5248 := by decide +kernel

/-! ## The FORS key -/

/-- **The FORS key over cells**: at the digest `T`'s leaves, the FORS key is the `hcell` of `P`,
`A0`, `key + FORS_ROOTS` and the trees' roots `fRootE`. -/
theorem forsKey_cells (hp : PadOK σ sPad) {T : Nat} (hD : DigestAt σ T) (h : AtomsHold rd σ sForsB.1) :
    σ sForsPk = (hcell ([σ sPP, σ sA0B, σ sKeyB + lit (4 * 2 ^ 24)] ++ (List.range 24).map fun c =>
      fRootE (σ sPP) (σ sA0B) (σ sKeyB + lit (3 * 2 ^ 24)) c (forsLeafN T c)
        (σ (.n (forsTreeBase 1382 c))) (forsSib σ sForsBit 1382 c))).1 := by
  have hbit : ∀ c < 24, ∀ z < 10,
      σ (sForsBit (10 * c + z)) = if (forsLeafN T c).testBit z then 1 else 0 := by
    intro c hc z hz
    have e : sForsBit (10 * c + z) = sMdBit (10 * c + 9 - z) := by
      unfold sForsBit; congr 1; omega
    rw [e, hD.mdBit (by omega), testBit_forsLeafN]
    simp only [hz, decide_true, Bool.true_and]
    rfl
  have hval : ∀ c < 24, ∀ j < 10, σ (sVals (10 * c + j)) = eOfNat (fIdx c j (forsLeafN T c)) := by
    intro c hc j hj
    have e : sVals (10 * c + j) = sFVal c j := by
      unfold sVals; congr 1 <;> omega
    rw [e]
    exact hD.2.2.1 c hc j hj
  have hout : sForsPk = .n (sForsBlock sPad sPP sA0B sKeyB sForsBit sVals 1382).2.2 := by
    rw [show (sForsBlock sPad sPP sA0B sKeyB sForsBit sVals 1382).2.2 = sForsB.2.2 from rfl, sForsB_out]
    rfl
  rw [hout]
  exact sForsBlock_sound (rd := rd) hp (pp := sPP) (a0 := sA0B) (key := sKeyB) (bit := sForsBit)
    (val := sVals) (b0 := 1382) (s := fun c => forsLeafN T c) (fun c _ => forsLeafN_lt T c) hbit hval h

/-- **The FORS key, sound**: at the digest `T`'s index and leaves, with the bottom key's address
cells, the FORS key at `fors_pk` is EthLib's `forsRecover` of the openings `sForsOpeningOf`
reads. -/
theorem forsKey_sound (hp : PadOK σ sPad) {T : Nat} (hD : DigestAt σ T)
    (hA0 : σ sA0B = adrsCell0 0 (layerTreeN T 0))
    (hK : σ sKeyB = adrsCell1 0 (layerLeafN T 0) 0 0) (h : AtomsHold rd σ sForsB.1) :
    sd (σ sForsPk) = (forsRecover sH (sd (σ sPP)) (digestIndex (digestOf T))
      (digestLeaves (digestOf T)) (Vector.ofFn fun c => sForsOpeningOf σ c.val)).run := by
  have h0 : (OtsKey.ofIndex .bottom (digestIndex (digestOf T))).tree = layerTreeN T 0 :=
    ofIndex_tree_digest T .bottom
  have h1 : (OtsKey.ofIndex .bottom (digestIndex (digestOf T))).leaf = layerLeafN T 0 :=
    ofIndex_leaf_digest T .bottom
  have hA3 : σ sKeyB + lit (3 * 2 ^ 24) = adrsCell1 3 (layerLeafN T 0) 0 0 := by
    rw [hK, lit_of_lt (by norm_num)]
    exact adrsCell1_add_type (by norm_num)
  have hA4 : σ sKeyB + lit (4 * 2 ^ 24) = adrsCell1 4 (layerLeafN T 0) 0 0 := by
    rw [hK, lit_of_lt (by norm_num)]
    exact adrsCell1_add_type (by norm_num)
  rw [forsRecover_cellsS (σ sPP) _ _ _ (fun c => σ (.n (sForsBase c)))
    (fun c z => siblingOf σ (sForsBit (10 * c + z)) (sForsKid c z))
    (fun c => by simp only [Fin.getElem_fin, Vector.getElem_ofFn]; rfl), h0, h1,
    forsKey_cells hp hD h, hA0, hA3, hA4]
  refine congrArg (fun l => sd (hcell ([σ sPP, adrsCell0 0 (layerTreeN T 0),
    adrsCell1 4 (layerLeafN T 0) 0 0] ++ l)).1) ?_
  simp only [digestLeaves_digestOf]
  rw [ofFn_val_eq FORS_TREES (fun c => forsRootCell (σ sPP) (adrsCell0 0 (layerTreeN T 0))
    (layerLeafN T 0) c (forsLeafN T c) (σ (.n (sForsBase c)))
    fun z => siblingOf σ (sForsBit (10 * c + z)) (sForsKid c z))]
  refine List.map_congr_left fun c hc => ?_
  have hc : c < 24 := List.mem_range.mp hc
  rw [fRootE_eq _ _ _ hc (forsLeafN_lt T c), forsTreeBase_eq c hc]
  refine forsRootCell_congr _ _ _ _ _ _ fun z hz => ?_
  rw [forsSib, sForsSib_eq sForsBit c 10 0 _ z (by omega) (by omega), sForsPos_kid c hc z hz]

end
end LeanVM.Guest.B1.Sig
