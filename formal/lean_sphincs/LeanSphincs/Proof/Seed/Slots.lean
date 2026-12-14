module

public import Mathlib.Algebra.BigOperators.Fin
public import LeanSphincs.Proof.Generic.Definitions
public import LeanSphincs.Proof.Scheme.Basic

@[expose] public section

/-! The parts of a SHAKE256 answer: `shakeSlots` hash values, part `i` being its bytes
`n i .. n i + n - 1`. An answer is its parts (`slotEquiv`): a uniform answer is uniform secrets. -/

namespace leanSphincs

variable [Params]

/-- The number of hash values of a SHAKE256 answer: `max(v, 2^a)`, 1,024 for the two keys. -/
def shakeSlots : Nat := max numChains (2 ^ forsHeight)

theorem shakeOutputBits_eq_slots : shakeOutputBits = digestBits * shakeSlots := by
  rw [shakeOutputBits, shakeBytes, digestBits, shakeSlots, Nat.mul_assoc]

theorem two_pow_shakeOutputBits : 2 ^ shakeOutputBits = (2 ^ digestBits) ^ shakeSlots := by
  rw [shakeOutputBits_eq_slots, ← pow_mul]

theorem chain_lt_shakeSlots (chain : ChainIndex) : chain.val < shakeSlots :=
  lt_of_lt_of_le chain.isLt (le_max_left _ _)

theorem leaf_lt_shakeSlots (leaf : FLeaf) : leaf.val < shakeSlots :=
  lt_of_lt_of_le leaf.isLt (le_max_right _ _)

/-- The part of the surrogates' answer that is the surrogate of a level of the top layer: `level - b` at
a level above the kept part (`b = keptHeight topLayer`); the levels below take the parts after them. -/
def surrogateSlot (level : Nat) : Nat :=
  (level + (maxLayerHeight - keptHeight topLayer)) % maxLayerHeight

theorem keptHeight_top_eq :
    keptHeight topLayer = subtreeHeight - lowerHeight * (numLayers - 1) :=
  ite_eq_left rfl

theorem keptHeight_top_le : keptHeight topLayer ≤ maxLayerHeight := by
  have h1 := Params.subtreeHeight_le
  rw [keptHeight_top_eq, maxLayerHeight]
  omega

theorem maxLayerHeight_sub_keptHeight :
    maxLayerHeight - keptHeight topLayer = totalHeight - subtreeHeight := by
  have h1 := Params.subtreeHeight_le
  have h2 := Params.below_le
  rw [keptHeight_top_eq, maxLayerHeight]
  omega

theorem surrogateSlot_of_le {level : Nat} (hlow : keptHeight topLayer ≤ level)
    (hhigh : level < maxLayerHeight) : surrogateSlot level = level - keptHeight topLayer := by
  have hk := keptHeight_top_le
  unfold surrogateSlot
  rw [show level + (maxLayerHeight - keptHeight topLayer) =
    level - keptHeight topLayer + maxLayerHeight by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem surrogateSlot_lt (level : Fin maxLayerHeight) : surrogateSlot level.val < maxLayerHeight :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt level.isLt)

theorem surrogateSlot_injective {level level' : Fin maxLayerHeight}
    (h : surrogateSlot level.val = surrogateSlot level'.val) : level = level' := by
  have h' : level.val % maxLayerHeight = level'.val % maxLayerHeight :=
    Nat.ModEq.add_right_cancel' (maxLayerHeight - keptHeight topLayer) h
  rw [Nat.mod_eq_of_lt level.isLt, Nat.mod_eq_of_lt level'.isLt] at h'
  exact Fin.ext h'

theorem surrogateSlot_lt_shakeSlots (level : Fin maxLayerHeight) :
    surrogateSlot level.val < shakeSlots := by
  have h := Params.topHeight_le
  have hv := numChains_eq
  have hle : maxLayerHeight ≤ shakeSlots := by
    refine le_trans ?_ (le_max_left _ _)
    unfold maxLayerHeight
    omega
  exact lt_of_lt_of_le (surrogateSlot_lt level) hle

def bitVecEquivFin (w : Nat) : BitVec w ≃ Fin (2 ^ w) :=
  ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩

/-- A SHAKE256 answer is its parts: part `j` is its bytes `n j .. n j + n - 1`. -/
def slotEquiv : ShakeOutput ≃ (Fin shakeSlots → Digest) :=
  (bitVecEquivFin shakeOutputBits).trans ((finCongr two_pow_shakeOutputBits).trans
    (finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (bitVecEquivFin digestBits).symm)))

theorem slotEquiv_toNat (output : ShakeOutput) (j : Fin shakeSlots) :
    (slotEquiv output j).toNat = output.toNat / 2 ^ (digestBits * j.val) % 2 ^ digestBits := by
  simp [slotEquiv, bitVecEquivFin, finFunctionFinEquiv, pow_mul]

theorem secretOf_eq {i : Nat} (hi : i < shakeSlots) (output : ShakeOutput) :
    secretOf i output = slotEquiv output ⟨i, hi⟩ := by
  apply BitVec.eq_of_toNat_eq
  rw [slotEquiv_toNat, secretOf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

def joinSlots (parts : Fin shakeSlots → Digest) : ShakeOutput := slotEquiv.symm parts

@[simp] theorem slotEquiv_joinSlots (parts : Fin shakeSlots → Digest) :
    slotEquiv (joinSlots parts) = parts := slotEquiv.apply_symm_apply parts

@[simp] theorem joinSlots_slotEquiv (output : ShakeOutput) :
    joinSlots (slotEquiv output) = output := slotEquiv.symm_apply_apply output

theorem secretOf_joinSlots {i : Nat} (hi : i < shakeSlots) (parts : Fin shakeSlots → Digest) :
    secretOf i (joinSlots parts) = parts ⟨i, hi⟩ := by
  rw [secretOf_eq hi, slotEquiv_joinSlots]

end leanSphincs
