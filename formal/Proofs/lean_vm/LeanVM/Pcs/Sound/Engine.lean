module

public import LeanVM.Pcs.Sound.Rpm.Rom
public import LeanVM.Pcs.Sound.ExtractStatic

/-!
# The random-oracle engine's event for leanPCS

The event that the assembly of leanPCS's extraction (`Pcs/Sound/Main.lean`) takes of the
random-oracle engine (`romSound_logGen`, `LeanVM.Protocol.Compile.Rom.SoundG`): the verifier
accepts while the final log fails (`Fail pcsRefs`) or is not good for the opening (`GoodLog`).

* `pcsRefs`: leanPCS's reading of the hash inputs, the engine's `HashRefs`: a 64-byte input holds
  earlier answers at `0` and `32` (a Merkle node), a 47-byte input at `13` (the root in an
  out-of-domain input), any other at `2` (the root in the claim's bytes); the 47-byte inputs are
  programmed. With no extra offset its failure term is `N (N + 1) / 2^255`
  (`failBound_pcsRefs`).
* `GoodLog a ℓ`: on the final log `ℓ`, the opening `a` has a level `0`, the log answers both
  out-of-domain points of its commitment's root, and the static condition holds at the word under
  the root (`Static`): what `extract_of_static` asks beside the absence of the events.

The bound itself, `prEvent_engine_le`, is `Pcs/Sound/EngineBound.lean`'s.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Extraction

/-! ## The reading of the hash inputs -/

/-- **leanPCS's reading of the hash inputs**: the offsets at which an input holds earlier answers
(`0` and `32` at 64 bytes, `13` at 47 bytes, `2` elsewhere), no extra offset, and the 47-byte
inputs, the out-of-domain inputs, programmed. -/
def pcsRefs : HashRefs where
  offsOf y := if y.length = 64 then [0, 32] else if y.length = 47 then [13] else [2]
  extra := 0
  prog y := y.length = 47
  offsOf_le y := by split_ifs <;> simp
  node a b := by
    have h : (digestBytes a ++ digestBytes b).length = 64 := by
      rw [List.length_append, MerkleProofs.length_digestBytes, MerkleProofs.length_digestBytes]
    simp [h]
  nodeOff a b := by
    show ¬ (digestBytes a ++ digestBytes b).length = 47
    rw [List.length_append, MerkleProofs.length_digestBytes, MerkleProofs.length_digestBytes]
    omega
  leafOff leaf := by
    show ¬ (leaf.flatMap K.toBytes).length = 47
    rw [flatMap_kBytes_length]
    omega

instance : DecidablePred pcsRefs.prog := fun y ↦ inferInstanceAs (Decidable (y.length = 47))

/-- `pcsRefs` is a reading of leanPCS's hash inputs (`PcsRefs`). -/
theorem pcsRefs_spec : PcsRefs pcsRefs where
  prog _ h := h
  node y hy := by simp [pcsRefs, hy]
  ood y hy := by simp [pcsRefs, hy]

/-- **The failure term of `pcsRefs`**: `N (N + 1) / 2^255`. -/
theorem failBound_pcsRefs (N : ℕ) :
    failBound pcsRefs N = ((N * (N + 1) : ℕ) : ℝ≥0∞) / 2 ^ 255 := by
  show (((4 + 0) * (N * (N + 1)) : ℕ) : ℝ≥0∞) / 2 ^ 257 = _
  rw [Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ 257 = 4 * 2 ^ 255 by
      rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_add],
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-! ## The event -/

/-- **The final log is good for an opening**: the opening's shape has a level `0`, the log answers
both out-of-domain points of the commitment's root (`o₀`, `o₁`), and some member of the list of
the word under the root satisfies the claim and both out-of-domain claims (`Static`). -/
def GoodLog (a : ExtractionInput) (ℓ : Log) : Prop :=
  ∃ (level : Level) (o₀ o₁ : List E), levelZero a.shape = some level ∧
    partialPoint (lookH ℓ) a.shape a.commitment.root 0 = o₀.map some ∧
    partialPoint (lookH ℓ) a.shape a.commitment.root 1 = o₁.map some ∧
    Static level (pcsCodes a.shape 0).A (pcsCodes a.shape 0).D
      (wordAt ℓ level a.shape a.commitment.root) a.commitment a.claim o₀ o₁

/-- An opening read at the rate exponent `logInvRate`. -/
def ExtractionInput.atRate (logInvRate : ℕ) (a : ExtractionInput) : ExtractionInput :=
  ⟨⟨a.shape.n, logInvRate⟩, a.commitment, a.commitTranscript, a.claim, a.proof⟩

end LeanPcs

end
