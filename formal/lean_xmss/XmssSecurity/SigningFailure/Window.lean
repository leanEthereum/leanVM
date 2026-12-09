module

public import XmssSecurity.SigningFailure.Search
public import XmssSecurity.SigningFailure.Digits
public import Common.KeccakSingleBlock
import Common.Codec

/-!
# The permutation inputs of a signing window

A message digest absorbs one padded block. Its randomizer occupies 18 bytes of the payload,
and the trial counter ranges over fewer randomizers than the 144-bit addition wraps around.
A valid digest is determined by the low 144 bits of the resulting permutation output.
-/

public section

open HashSig (HashOutput HashInput Message littleEndianBytes)
open HashSig.OverPermutation LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanXmss.Verification

namespace LeanXmss.SigningFailure

open HashSig

/-! ## Codeword states -/

/-- A state whose output truncates to a codeword: a trial that ends the randomizer search. -/
def IsCodewordState (y : KeccakState) : Prop :=
  Codeword.Valid ((stateOutput y).extractLsb' 0 144)

/-! Counts are `Nat.card`s, which no `Fintype` instance enters. -/

/-- There are `256^n` byte vectors of length `n`. -/
theorem card_vector_uInt8 (n : ℕ) : Nat.card (Vector UInt8 n) = 256 ^ n := by
  rw [Nat.card_congr ((arrayVectorEquivFin UInt8 n).trans
      (Equiv.arrowCongr (Equiv.refl _) Common.uInt8EquivFin)), Nat.card_fun,
    Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- There are `2^1600` Keccak states. -/
theorem card_keccakState : Nat.card KeccakState = 2 ^ 1600 := by
  rw [Nat.card_congr LeanVM.RpmVcv.stateEquiv, Nat.card_prod, Nat.card_prod, card_vector_uInt8,
    card_vector_uInt8, card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul,
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]

/-- A predicate of a state's first 32 bytes holds on the bytes' share of the `2^1600` states. -/
private theorem card_state_fst (Q : Common.DigestBytes → Prop) :
    Nat.card {y : KeccakState // Q (LeanVM.KState.toRpm y).1.1} =
      Nat.card {d // Q d} * 2 ^ 1344 := by
  have e : {x : Common.KState // Q x.1.1} ≃ {d // Q d} × (Common.KRest × Common.KCap) :=
    { toFun := fun x ↦ (⟨x.1.1.1, x.2⟩, x.1.1.2, x.1.2)
      invFun := fun p ↦ ⟨((p.1.1, p.2.1), p.2.2), p.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (LeanVM.RpmVcv.stateEquiv.subtypeEquiv
      (p := fun y ↦ Q (LeanVM.KState.toRpm y).1.1) (q := fun x ↦ Q x.1.1) fun _ ↦ Iff.rfl),
    Nat.card_congr e, Nat.card_prod, Nat.card_prod, card_vector_uInt8, card_vector_uInt8,
    show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]

/-- Split a hash output into its 144-bit digest and its remaining 112 bits. -/
@[expose] def splitOutput : HashOutput ≃ Digest × BitVec 112 where
  toFun b := (b.extractLsb' 0 144, b.extractLsb' 144 112)
  invFun bits := bits.2 ++ bits.1
  left_inv b := BitVec.extractLsb'_append_extractLsb' (w := 112) (len := 144) (x := b)
  right_inv bits := Prod.ext (BitVec.extractLsb'_append_eq_right (a := bits.2) (b := bits.1))
    (BitVec.extractLsb'_append_eq_left (a := bits.2) (b := bits.1))

private theorem card_fst_image {A B C : Type} (e : A ≃ B × C) (P : B → Prop) :
    Nat.card {a : A // P (e a).1} = Nat.card {b // P b} * Nat.card C := by
  rw [Nat.card_congr ((e.subtypeEquiv (p := fun a ↦ P (e a).1) (q := fun w ↦ P w.1)
    fun _ ↦ Iff.rfl).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := P))), Nat.card_prod]

/-- Each accepted digest has exactly `2^112` preimages among raw Keccak-256 outputs. -/
theorem card_codewordOutput :
    Nat.card {y : HashOutput // Codeword.Valid (y.extractLsb' 0 144)} =
      Nat.card {d : Digest // Codeword.Valid d} * 2 ^ 112 := by
  rw [show (fun y : HashOutput => Codeword.Valid (y.extractLsb' 0 144)) =
      (fun y => Codeword.Valid (splitOutput y).1) from rfl, card_fst_image,
    Nat.card_eq_fintype_card (α := BitVec 112), Fintype.card_bitVec]

/-- Each accepted digest has exactly `2^1456` preimages among the 1600-bit states. -/
theorem card_codewordState :
    Nat.card {y : KeccakState // IsCodewordState y} =
      Nat.card {d : Digest // Codeword.Valid d} * 2 ^ 1456 := by
  let Q := fun d : Common.DigestBytes ↦ Codeword.Valid ((Common.SufCma.digestBytesEquivBitVec d).extractLsb' 0 144)
  have hs := Nat.card_congr (Equiv.subtypeEquivRight (fun y ↦
    show IsCodewordState y ↔ Q (LeanVM.KState.toRpm y).1.1 by simp only [IsCodewordState, stateOutput_eq, Q]))
  rw [hs, card_state_fst]
  let e := Common.SufCma.digestBytesEquivBitVec.trans splitOutput
  have hlow (d : Common.DigestBytes) : (e d).1 = (Common.SufCma.digestBytesEquivBitVec d).extractLsb' 0 144 := rfl
  have equivValid (d : Common.DigestBytes) : Q d ↔ Codeword.Valid (e d).1 :=
    Iff.of_eq (congrArg Codeword.Valid (hlow d).symm)
  rw [Nat.card_congr (Equiv.subtypeEquivRight equivValid), card_fst_image e Codeword.Valid,
    Nat.card_eq_fintype_card (α := BitVec 112), Fintype.card_bitVec,
    Nat.mul_assoc, ← pow_add]

private def trialInput (p root : Digest) (idx : LeafIndex) (msg : Message) (base : Randomizer) (j : Nat) :=
  digestInput (KeyGenerationAndSigning.randomizerTrial base j) p root msg idx

private theorem trial_length (p root : Digest) (i : LeafIndex) (m : Message) (r : Randomizer) (j : Nat) :
    (trialInput p root i m r j).length = 122 := by
  simp [trialInput, digestInput, framedMessage, context, HashSig.bigEndianBytes, littleEndianBytes]

private def reverseDigest (d : Digest) : Digest :=
  ofLittleEndianBytes 18 (littleEndianBytes 18 d).reverse

private theorem reverse_twice (d : Digest) : reverseDigest (reverseDigest d) = d := by
  unfold reverseDigest
  rw [littleEndianBytes_ofLittleEndianBytes (by rw [List.length_reverse]; exact length_littleEndianBytes 18 d), List.reverse_reverse,
    ofLittleEndianBytes_littleEndianBytes_digest]

/-- The distinct permutation inputs of one randomizer search, in trial order. -/
def trialStates (p root : Digest) (idx : LeafIndex) (msg : Message) (r : Randomizer) :=
  (List.range randomizerAttemptLimit).map fun j ↦ blockState (trialInput p root idx msg r j)

theorem length_trialStates (p root : Digest) (idx : LeafIndex) (msg : Message) (r : Randomizer) :
    (trialStates p root idx msg r).length = randomizerAttemptLimit := by simp [trialStates]

theorem trialStates_nodup (p root : Digest) (idx : LeafIndex) (msg : Message) (r : Randomizer) :
    (trialStates p root idx msg r).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro j hj k hk he
  have same := blockState_injective (by rw [trial_length]; decide) (by rw [trial_length]; decide) he
  simp only [trialInput, digestInput, List.append_cancel_right_eq] at same
  have eq := congrArg (HashSig.ofLittleEndianBytes 18) same
  rw [HashSig.ofLittleEndianBytes_littleEndianBytes_digest, HashSig.ofLittleEndianBytes_littleEndianBytes_digest] at eq
  change reverseDigest (reverseDigest r + BitVec.ofNat digestBits j) =
    reverseDigest (reverseDigest r + BitVec.ofNat digestBits k) at eq
  have digits := congrArg reverseDigest eq
  simp only [reverse_twice] at digits
  have digits : BitVec.ofNat digestBits j = BitVec.ofNat digestBits k := by
    simpa [← BitVec.add_assoc] using congrArg (fun z ↦ -(reverseDigest r) + z) digits
  have eq' := congrArg BitVec.toNat digits
  simp only [BitVec.toNat_ofNat, digestBits] at eq'
  simp only [List.mem_range, randomizerAttemptLimit] at hj hk
  omega

/-- A signing failure gives a fixed window of permutation inputs whose images all miss the target. -/
theorem exists_missed_states (p : KeccakState → KeccakState) (sk : SecretKey) (idx : LeafIndex) (msg : Message)
    (hs : KeyGenerationAndSigning.sign (m := Id) p sk idx msg = none) :
    ∃ (param root : Digest) (r : Randomizer), ∀ s ∈ trialStates param root idx msg r, ¬ IsCodewordState (p s) := by
  obtain ⟨param, root, r, miss⟩ := exists_missed_window p sk idx msg hs
  refine ⟨param, root, r, ?_⟩
  intro s h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have ht := keccakHash_of_lt (m := Id) p (trialInput param root idx msg r j) (by rw [trial_length]; decide)
  have h' := miss j (List.mem_range.mp hj)
  change ¬Codeword.Valid ((keccakHash (m := Id) p (trialInput param root idx msg r j)).extractLsb' 0 144) at h'
  rwa [ht] at h'

end LeanXmss.SigningFailure
