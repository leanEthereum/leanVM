/-
  LeanVM.Guest.B1.Sig.XmssVerify

  `verify_lean_xmss`'s commands make the claim at `signer` one leanXMSS verifies for the signature
  read off the names.
-/

module

public import LeanVM.Guest.B1.Sig.XmssChains
public import LeanVM.Guest.B1.Sig.XmssEnc

/-!
# `verify_lean_xmss` is sound, on the names

`lxSigOf ρ` is the signature the names hold: the leaf index the path's arms spell (`lxIndexOf`),
the randomizer, each chain's hinted start in the arm its group takes, and each level's hinted
sibling in the arm its window takes.

* `tail_canonical_iff`: a tail cell is canonical exactly when its number is below `2^16`;
* `lxRef_verify`: when the commands hold and `P`'s tail cell is canonical, leanXMSS verifies the
  claim's six cells' claim for `lxSigOf ρ`, and the root's tail cell is canonical.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open HashSig HashSig.OverPermutation LeanXmss LeanXmss.Verification LeanVM.Protocol.Verifier
open LeanVM.Guest.Core

@[expose] public section

/-- The leaf index the path's arms spell. -/
noncomputable def lxKey (ρ : LxName → E) : LeafIndex :=
  ⟨lxIndexOf (lxWinArm ρ) % lifetime, Nat.mod_lt _ (by simp [lifetime])⟩

/-- **The signature the names hold.** -/
noncomputable def lxSigOf (ρ : LxName → E) : SignatureFields where
  leafIndex := lxKey ρ
  randomizer := BitVec.ofNat digestBits (lxRhoV ρ)
  chainValues i := BitVec.ofNat digestBits (lxStartV ρ i)
  authenticationPath z := lxPathOf ρ z

/-- **A tail cell is canonical** (its value's last two bytes and zeros) exactly when its number is
below `2^16`. -/
theorem tail_canonical_iff {a b : E} : (valueCellsOf (valueOf a b)).2 = b ↔ cellNat b < 2 ^ 16 := by
  have e : cellNat (valueCellsOf (valueOf a b)).2 = cellNat b % 2 ^ 16 := by
    simp only [valueCellsOf, cellNat_cellOf128, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
      toNat_valueOf]
    have := cellNat_lt a
    rw [show cellNat a + 2 ^ 128 * (cellNat b % 2 ^ 16) = 2 ^ 128 * (cellNat b % 2 ^ 16) + cellNat a
      by ring, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt this]
    have := Nat.mod_lt (cellNat b) (show 2 ^ 16 > 0 by positivity)
    rw [Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h
    rw [← h, e]
    exact Nat.mod_lt _ (by positivity)
  · intro h
    apply cellVal_inj
    apply BitVec.eq_of_toNat_eq
    rw [toNat_cellVal, toNat_cellVal, e, Nat.mod_eq_of_lt h]

private theorem valueOf_wcell0 {V : ℕ} (hV : V < 2 ^ 144) :
    (valueOf (wcell 0 V 0) (wcell 0 V 1)).toNat = V := by
  have e := cellNat_wcell (k := 0) (by norm_num) hV
  have hl : cellNat (wcell 0 V 1) < 2 ^ 16 := by
    have := wcell_lt (k := 0) hV (by norm_num)
    simpa using this
  rw [toNat_valueOf, Nat.mod_eq_of_lt hl, e]
  simp

variable {rd : Reader} {ρ : LxName → E}

/-- **What `verify_lean_xmss` checks**: when its commands hold and `P`'s tail cell is canonical,
leanXMSS verifies the claim of the six cells at `signer` for the signature `lxSigOf ρ` the names
hold, and the root's tail cell is canonical. -/
theorem lxRef_verify (h : LxFacts rd ρ) (htail : cellNat (ρ .ptail) < 2 ^ 16) :
    verifyWithKeccak
      (xmssClaimOf (ρ .plo) (ρ .ptail) (ρ (.node 32 0)) (ρ (.node 32 1)) (ρ (.msg 0)) (ρ (.msg 1))).1
      (xmssClaimOf (ρ .plo) (ρ .ptail) (ρ (.node 32 0)) (ρ (.node 32 1)) (ρ (.msg 0)) (ρ (.msg 1))).2
      (lxSigOf ρ).toSignature = true ∧ cellNat (ρ (.node 32 1)) < 2 ^ 16 := by
  set K := lxWinArm ρ
  have hK4 : K 4 < 2 ^ 4 := by have := h.win 4 (by norm_num); simpa [lxWinArms, lxLevels] using this
  have hL : lxIndexOf K < 2 ^ 32 := lxIndexOf_lt hK4
  have hkey : (lxKey ρ).val = lxIndexOf K := Nat.mod_eq_of_lt (by simpa [lifetime, logLifetime] using hL)
  have hhis := lx_his_eq hK4 h.his4 h.his
  have hx : cellNat (ρ .keyed) = cellNat (ρ .ptail) + 2 ^ 16 * (lxKey ρ).val := by
    rw [h.keyed, hkey]
    exact cellNat_keyed hL (by simpa using hhis 0 (by norm_num)) htail
  -- the message digest and its digits
  have hD := lxMsgH_eq (plo := ρ .plo) (m0 := ρ (.msg 0)) (m1 := ρ (.msg 1)) (lxKey ρ)
    (R := lxRhoV ρ) (BitVec.isLt _) htail (cellNat_lxMsgAddr (lxKey ρ) htail hx)
  set D := lxMsgV ρ
  have hDlt : D < 2 ^ 144 := hashV_lt _ _
  have hdig := lx_digest_digits hDlt (A := lxArmOf ρ) h.arm h.dig0 h.dig1
  have hmd : Id.run (messageDigest (m := Id) keccakF1600 (valueOf (ρ .plo) (ρ .ptail)) (lxKey ρ)
      (Message.ofValue (cellPairVal (ρ (.msg 0)) (ρ (.msg 1)))) (lxSigOf ρ).randomizer) =
      BitVec.ofNat digestBits D := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact hDlt)]
    exact hD.symm
  have henc : Codeword.decode (BitVec.ofNat digestBits D : Digest) =
      some (digestDigits (BitVec.ofNat digestBits D : Digest)) := by
    refine (decode_eq_some_iff _ _).mpr ⟨?_, rfl⟩
    have htn : (BitVec.ofNat digestBits D : Digest).toNat = D := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact hDlt)]
    rw [htn, Fin.sum_univ_eq_sum_range (fun i => D / 4 ^ i % 4) chainCount]
    rw [Finset.sum_congr rfl fun i hi => hdig i (by simpa [chainCount] using Finset.mem_range.mp hi)]
    exact h.sum
  have hval : ∀ i : ChainIndex, (digestDigits (BitVec.ofNat digestBits D : Digest) i).val = lxDig ρ i.val :=
    fun i => digestDigits_lx hDlt h.arm h.dig0 h.dig1 i
  -- the chains
  have hchain : ∀ i : ChainIndex,
      Id.run (recoverChain (m := Id) keccakF1600 (valueOf (ρ .plo) (ρ .ptail)) (lxKey ρ) i
        (digestDigits (BitVec.ofNat digestBits D : Digest) i) ((lxSigOf ρ).chainValues i)) =
        BitVec.ofNat digestBits (lxTipV ρ i.val) := by
    intro i
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact lxChainN_lt _ _ _ _ _ (BitVec.isLt _)),
      recoverChain_eq, hval i]
    have hd3 : lxDig ρ i.val < 4 := Nat.mod_lt _ (by norm_num)
    have := lxChainN_eq (plo := ρ .plo) (st := fun s => ρ (.step s)) (lxKey ρ) i.isLt htail
      (fun s hs => cellNat_lxStepAt (lxKey ρ) htail hx h.step i.isLt hs) (chainLength - 1 - lxDig ρ i.val)
      (lxDig ρ i.val) ((lxSigOf ρ).chainValues i) (by simp [chainLength, winternitzBits]; omega)
    rw [this]
    simp only [lxTipV, lxSigOf, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by exact BitVec.isLt _)]
    rfl
  -- the leaf
  have hleaf := lxLeafV_eq (plo := ρ .plo) (lxKey ρ) (lxTipV ρ)
    (fun i => lxChainN_lt _ _ _ _ _ (BitVec.isLt _)) htail (cellNat_lxLeafAddr (lxKey ρ) htail hx)
  have hots : Id.run (otsLeaf (m := Id) keccakF1600 (valueOf (ρ .plo) (ρ .ptail)) (lxKey ρ)
      (Message.ofValue (cellPairVal (ρ (.msg 0)) (ρ (.msg 1)))) (lxSigOf ρ).randomizer
      (lxSigOf ρ).chainValues) =
      some (leafHash (m := Id) keccakF1600 (valueOf (ρ .plo) (ρ .ptail)) (lxKey ρ) fun i => BitVec.ofNat digestBits (lxTipV ρ i.val)) := by
    rw [otsLeaf_eq, hmd, henc, Option.map_some]
    exact congrArg some (congrArg (fun f => Id.run (leafHash (m := Id) keccakF1600 (valueOf (ρ .plo) (ρ .ptail)) (lxKey ρ) f))
      (funext hchain))
  -- the root
  have hroot := lxNodeV_treeFold (ρ := ρ) (lxKey ρ) (lxSigOf ρ).authenticationPath (fun _ _ => rfl) htail
    (fun w hw => by rw [hkey]; exact lxIndexOf_div_mod_levels hw)
    (fun w hw => by rw [hkey]; exact hhis (w + 1) (by omega))
    _ (by rw [lxNodeV_zero, lxLeafOf]; exact hleaf.symm) 32 le_rfl
  rw [lxNodeV_root] at hroot
  have hR : lxRootV ρ < 2 ^ 144 := lxNodeV_root ρ ▸ lxNodeV_lt ρ 32
  refine ⟨?_, ?_⟩
  · rw [xmssClaimOf, verifyWithKeccak_fields, verifyFields_iff]
    refine ⟨_, hots, ?_⟩
    apply BitVec.eq_of_toNat_eq
    dsimp only
    rw [show logLifetime = 32 from rfl, show (lxSigOf ρ).leafIndex = lxKey ρ from rfl, hroot, h.root0, h.root1]
    exact (valueOf_wcell0 hR).symm
  · rw [h.root1]
    simpa using wcell_lt (k := 0) hR (by norm_num)

end
end LeanVM.Guest.B1.Sig
