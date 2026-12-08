/-
  LeanVM.Guest.B1.Sig.XmssChains

  `verify_lean_xmss`'s chains and path as the scheme's `chainWalk` and `treeFold`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHash
public import LeanVM.Guest.B1.Sig.XmssIndex

/-!
# The chains and the path are the scheme's

* `lxChainN_eq`: the guest's walk of a chain (`lxChainN`) is the scheme's `chainWalk`, when every
  step's address cell holds the chain's address;
* `lxNodeV ρ z`: the node at height `z` the check computes, `lxNodeV_succ` one level up;
* `lxNodeV_treeFold`: the scheme's `treeFold` of the leaf and the hinted siblings reaches it.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open HashSig HashSig.OverPermutation LeanXmss LeanXmss.Verification LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Chains -/

/-- **A chain walk** of the guest is the scheme's, from position `d` up `n` steps. -/
theorem lxChainN_eq {plo ptail : E} {st : ℕ → E} (key : LeafIndex) {i : ℕ} (hi : i < 72)
    (htail : cellNat ptail < 2 ^ 16)
    (hat : ∀ s (hs : s < 3), cellNat (lxStepAt st i s) =
      cellNat ptail + 2 ^ 16 * tweakNat (hashDomainFields (.chain key ⟨i, hi⟩ ⟨s, hs⟩))) :
    ∀ (n d : ℕ) (v : Digest), d + n ≤ 3 →
      (Id.run (chainWalk (m := Id) keccakF1600 (valueOf plo ptail) key ⟨i, hi⟩ d n v)).toNat =
        lxChainN plo (lxStepAt st i) n d v.toNat
  | 0, d, v, _ => rfl
  | n + 1, d, v, h => by
    have hs : d + n < chainLength - 1 := by simp [chainLength, winternitzBits]; omega
    rw [chainWalk_succ, dite_eq_left hs, tweakableHash_eq, lxChainN_succ,
      ← lxChainN_eq key hi htail hat n d v (by omega)]
    exact (lxStep_eq _ (BitVec.isLt _) htail (hat (d + n) (by omega))).symm

/-! ## The path -/

/-- The window the node at height `z` is the first node of or in: `z / 7`, the top window from `28`. -/
def lxWinOf (z : ℕ) : ℕ := if z < 28 then z / 7 else 4

/-- **The node at height `z`** the check computes: in window `lxWinOf z`, from its first node. -/
noncomputable def lxNodeV (ρ : LxName → E) (z : ℕ) : ℕ :=
  lxUp ρ (lxWinOf z) (lxWinArm ρ (lxWinOf z)) (lxTopV ρ (lxWinOf z)) (z - 7 * lxWinOf z)

theorem lxNodeV_lt (ρ : LxName → E) (z : ℕ) : lxNodeV ρ z < 2 ^ 144 :=
  lxUp_lt _ _ _ (lxTopV_lt _) _

theorem lxNodeV_zero (ρ : LxName → E) : lxNodeV ρ 0 = lxLeafOf ρ := by
  simp [lxNodeV, lxWinOf, lxUp, lxTopV]

theorem lxNodeV_root (ρ : LxName → E) : lxNodeV ρ 32 = lxRootV ρ := by
  unfold lxNodeV lxRootV
  rw [show lxWinOf 32 = 4 from rfl]

private theorem lxWinOf_lt (z : ℕ) : lxWinOf z < 5 := by unfold lxWinOf; split <;> omega

private theorem lxWin_levels {z : ℕ} (hz : z < 32) : z - 7 * lxWinOf z < lxLevels (lxWinOf z) := by
  unfold lxWinOf lxLevels; split_ifs <;> omega

/-- **One level up**: the node at height `z + 1` is the parent of the node at height `z` and the
sibling hinted at level `z - 7 w` of the arm window `w = lxWinOf z` takes. -/
theorem lxNodeV_succ (ρ : LxName → E) {z : ℕ} (hz : z < 32) :
    lxNodeV ρ (z + 1) = lxParent (ρ .plo)
      (lxNodeAt ρ (lxWinOf z) (lxWinArm ρ (lxWinOf z)) (z - 7 * lxWinOf z))
      (lxWinArm ρ (lxWinOf z) / 2 ^ (z - 7 * lxWinOf z) % 2) (lxNodeV ρ z)
      (lxSibV ρ (lxWinOf z) (lxWinArm ρ (lxWinOf z)) (z - 7 * lxWinOf z)) := by
  by_cases hs : lxWinOf (z + 1) = lxWinOf z
  · -- within a window
    rw [lxNodeV, hs, show z + 1 - 7 * lxWinOf z = z - 7 * lxWinOf z + 1 by
      unfold lxWinOf at hs ⊢; split_ifs at hs ⊢ <;> omega, lxUp]
    rfl
  · -- a window's last level: the next window's first node
    have hw : lxWinOf (z + 1) = lxWinOf z + 1 ∧ z - 7 * lxWinOf z = 6 ∧ z + 1 = 7 * (lxWinOf z + 1) := by
      unfold lxWinOf at hs ⊢; split_ifs at hs ⊢ <;> omega
    have e7 : ∀ (k V : ℕ), lxUp ρ (lxWinOf z) k V 7 = lxParent (ρ .plo) (lxNodeAt ρ (lxWinOf z) k 6)
        (k / 2 ^ 6 % 2) (lxUp ρ (lxWinOf z) k V 6) (lxSibV ρ (lxWinOf z) k 6) := fun _ _ => rfl
    have h0 : z + 1 - 7 * (lxWinOf z + 1) = 0 := by omega
    simp only [lxNodeV]
    rw [hw.1, h0, lxUp, lxTopV, e7, hw.2.1]

/-- The path's sibling at level `z`, as the signature holds it. -/
noncomputable def lxPathOf (ρ : LxName → E) (z : ℕ) : Digest :=
  BitVec.ofNat digestBits (lxSibV ρ (lxWinOf z) (lxWinArm ρ (lxWinOf z)) (z - 7 * lxWinOf z))

private theorem testBit_eq {L k w r n : ℕ} (hr : r < n) (hk : L / 2 ^ (7 * w) % 2 ^ n = k % 2 ^ n) :
    L.testBit (7 * w + r) = decide (k / 2 ^ r % 2 = 1) := by
  have h := congrArg (fun x => x.testBit r) hk
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hr, decide_true, Bool.true_and] at h
  rw [show 7 * w + r = r + 7 * w by ring, h, Nat.testBit_eq_decide_div_mod_eq]

/-- **The path folds to the check's nodes**: from the leaf, `treeFold` of the hinted siblings
reaches the node at height `z`, when every level's address cell holds the node's address. -/
theorem lxNodeV_treeFold {ρ : LxName → E} (key : LeafIndex) (path : Fin logLifetime → Digest)
    (hpath : ∀ z (hz : z < logLifetime), path ⟨z, hz⟩ = lxPathOf ρ z)
    (htail : cellNat (ρ .ptail) < 2 ^ 16)
    (hk : ∀ w < 5, key.val / 2 ^ (7 * w) % 2 ^ lxLevels w = lxWinArm ρ w % 2 ^ lxLevels w)
    (hh : ∀ w < 4, ρ (.his (w + 1)) = eOfNat (key.val / 2 ^ (7 * (w + 1))))
    (leaf : Digest) (hleaf : leaf.toNat = lxNodeV ρ 0) :
    ∀ z ≤ 32, (Id.run (treeFold (m := Id) keccakF1600 (valueOf (ρ .plo) (ρ .ptail)) key path z leaf)).toNat =
      lxNodeV ρ z
  | 0, _ => hleaf
  | z + 1, hz => by
    have ih := lxNodeV_treeFold key path hpath htail hk hh leaf hleaf z (by omega)
    set w := lxWinOf z
    set r := z - 7 * w
    set k := lxWinArm ρ w
    have hw5 : w < 5 := lxWinOf_lt z
    have hr : r < lxLevels w := lxWin_levels (by omega)
    have hzw : z = 7 * w + r := by
      simp only [r, w, lxWinOf]; split_ifs <;> omega
    have hat := cellNat_lxNodeAt (ρ := ρ) (L := key.val) (k := k) key.isLt hw5 hr htail
      (fun h4 => hh w h4) (hk w hw5)
    rw [← hzw] at hat
    have hbit : key.val.testBit z = true ↔ k / 2 ^ r % 2 = 1 := by
      rw [hzw, testBit_eq hr (hk w hw5)]; exact decide_eq_true_iff
    have hsib : (if h : z < logLifetime then path ⟨z, h⟩ else 0).toNat = lxSibV ρ w k r := by
      rw [dite_eq_left (show z < logLifetime by simp [logLifetime]; omega), hpath, lxPathOf,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact BitVec.isLt _)]
    have hS : lxSibV ρ w k r < 2 ^ 144 := BitVec.isLt _
    rw [treeFold_succ, tweakableHash_eq, lxNodeV_succ ρ (by omega)]
    unfold lxParent
    by_cases hb : k / 2 ^ r % 2 = 1
    · rw [ite_eq_left (hbit.mpr hb), ite_eq_right (show ¬ k / 2 ^ r % 2 = 0 by omega),
        nodePayload_leBytes, hsib, ih]
      exact (lxPair_eq _ hS (lxNodeV_lt ρ z) htail hat).symm
    · rw [ite_eq_right (fun h => hb (hbit.mp h)), ite_eq_left (show k / 2 ^ r % 2 = 0 by omega),
        nodePayload_leBytes, hsib, ih]
      exact (lxPair_eq _ (lxNodeV_lt ρ z) hS htail hat).symm

end
end LeanVM.Guest.B1.Sig
