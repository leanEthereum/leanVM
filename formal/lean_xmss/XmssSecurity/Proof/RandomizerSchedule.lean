module

public import XmssSecurity.Proof.ConsistentQueryBound
import Common.Codec

/-!
# The packed randomizer schedule

Byte reversal converts the signer's big-endian iteration into addition modulo the
randomizer width. Its one-step successor permutes all randomizers.
-/

@[expose] public section

namespace XmssSecurity.Concrete

theorem reverseRandomness_reverseRandomness (ρ : Randomness) :
    reverseRandomness (reverseRandomness ρ) = ρ := by
  unfold reverseRandomness
  rw [HashSig.littleEndianBytes_ofLittleEndianBytes
      (by rw [List.length_reverse]; exact HashSig.length_littleEndianBytes 18 ρ),
    List.reverse_reverse]
  exact HashSig.ofLittleEndianBytes_littleEndianBytes 18 ρ

theorem reverseRandomness_injective : Function.Injective reverseRandomness :=
  Function.LeftInverse.injective reverseRandomness_reverseRandomness

@[simp] theorem trialRandomness_zero (base : Randomness) : trialRandomness base 0 = base := by
  simp [trialRandomness, reverseRandomness_reverseRandomness]

/-- The successor `ρ ↦ ρ + 1`, read big-endian. -/
def nextRandomness : Equiv.Perm Randomness :=
  ((Function.Involutive.toPerm _ reverseRandomness_reverseRandomness).trans (Equiv.addRight 1)).trans
    (Function.Involutive.toPerm _ reverseRandomness_reverseRandomness)

theorem nextRandomness_trial (base : Randomness) (trial : ℕ) :
    nextRandomness (trialRandomness base trial) = trialRandomness base (trial + 1) := by
  show reverseRandomness (reverseRandomness (trialRandomness base trial) + 1) = _
  simp only [trialRandomness, reverseRandomness_reverseRandomness, BitVec.ofNat_add, add_assoc]
  rfl

end XmssSecurity.Concrete
end
