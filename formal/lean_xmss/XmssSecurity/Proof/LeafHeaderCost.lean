module

public import XmssSecurity.Proof.TableHashGame
public import XmssSecurity.Proof.AdaptiveDigest
import Common.SequenceFin
import Common.Codec

/-!
# Honest hash work before a leaf's first signing request

Tree construction and other leaves' signing searches consume zero queries under the designated
message header. The address includes the hash type and the full 32-bit leaf index.
-/

public section
namespace LeanXmss.DerivationTable
open Verification Common OracleComp OracleSpec HashSig HashSig.OverPermutation RandomizerSelection

private theorem domain_of_header (p : PublicParameter) (k : LeafIndex) (d : HashDomain) (xs : HashInput)
    (eq : header (thInput p (hashDomainFields d) xs) = leafHeader p k) : d = .message k := by
  rw [header_thInput, leafHeader] at eq
  have addr := List.append_cancel_left eq
  simp only [addressBytes, List.append_cancel_right_eq] at addr
  have parts := List.append_inj addr (by simp [littleEndianBytes])
  have tag := congrArg (fun bytes ↦ (ofLittleEndianBytes 1 bytes).extractLsb' 0 5) parts.2
  have lo := (List.append_inj parts.1 (by simp [littleEndianBytes])).1
  have index := congrArg (ofLittleEndianBytes 4) lo
  simp only [ofLittleEndianBytes_littleEndianBytes] at tag index
  have low (s : BitVec 3) (t : BitVec 5) : (s ++ t).extractLsb' 0 5 = t := by
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    simp
  rw [low,low] at tag
  cases d with
  | chain j s => exact False.elim ((by decide : (1 : BitVec 5) ≠ 12) tag)
  | leaf j => exact False.elim ((by decide : (2 : BitVec 5) ≠ 12) tag)
  | node l j => exact False.elim ((by decide : (3 : BitVec 5) ≠ 12) tag)
  | message j =>
    congr 1
    apply Fin.ext
    have bound (x : LeafIndex) : x.val < 2^32 := x.isLt
    simpa only [hashDomainFields, tweakFields, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (bound j), Nat.mod_eq_of_lt (bound k)] using congrArg BitVec.toNat index

private abbrev charge (p : PublicParameter) (k : LeafIndex) (x : HashInput) : Nat :=
  headerCost (leafHeader p k) (.inr x)

private abbrev Zero {α : Type} (p : PublicParameter) (k : LeafIndex) (x : OracleComp HashSpec α) :=
  QueryCostAtMost x (charge p k) 0

private theorem hash_zero (p : PublicParameter) (k : LeafIndex) (d : HashDomain) (xs : HashInput)
    (ne : d ≠ .message k) : Zero p k (tweakableHashWithHash p d xs) := by
  have no := mt (domain_of_header p k d xs) ne
  have cost : charge p k (thInput p (hashDomainFields d) xs) = 0 := ite_eq_right no
  have one := isWeightBound_query (spec := HashSpec) (charge p k) (thInput p (hashDomainFields d) xs)
  rw [cost] at one
  exact one.bind fun _ ↦ isWeightBound_pure _ _ 0

private theorem walk_zero (p : PublicParameter) (k j : LeafIndex) (i : ChainIndex)
    (a n : Nat) (v : Digest) : Zero p k (chainWalkWithHash p j i a n v) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    unfold chainWalkWithHash at ih ⊢
    rw [walkChain]
    apply ih.bind (b := 0)
    intro u
    split
    · apply hash_zero
      simp
    · trivial

private theorem sequence_zero {α : Type} (p : PublicParameter) (k : LeafIndex) {n : Nat}
    (xs : Fin n → OracleComp HashSpec α) (hs : ∀ i, Zero p k (xs i)) : Zero p k (sequenceFin xs) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Common.sequenceFin_succ]
    exact (hs 0).bind fun _ ↦ (ih _ (fun i ↦ hs i.succ)).bind fun _ ↦ isWeightBound_pure _ _ 0

attribute [local irreducible] hashTree

private theorem tree_zero (v : Values) (k : LeafIndex) (height pos : Nat) :
    Zero v.parameter k (hashTree v height pos) := by
  induction height generalizing pos with
  | zero =>
    unfold hashTree
    rw [buildTreeWith]
    exact (sequence_zero _ _ _ fun _ ↦ walk_zero ..).bind fun _ ↦ hash_zero _ _ _ _ (by simp)
  | succ n ih =>
    unfold hashTree at ih ⊢
    rw [buildTreeWith]
    exact (ih _).bind fun _ ↦ (ih _).bind fun _ ↦ hash_zero _ _ _ _ (by simp)

/-- The entire public-key computation is free at every leaf's message header. -/
theorem keygen_header_cost (v : Values) (k : LeafIndex) :
    QueryCostAtMost ((hashScheme v).keygen ()) (fun x ↦ headerCost (leafHeader v.parameter k) (.inr x)) 0 := by
  rw [hashScheme_keygen_apply]
  exact (tree_zero v k logLifetime 0).bind fun _ ↦ isWeightBound_pure _ _ 0

private theorem search_zero (p : PublicParameter) (k j : LeafIndex) (different : j ≠ k)
    (m : Message) (base : Randomizer) (n t : Nat) :
    Zero p k (KeyGenerationAndSigning.searchRandomizers (fun r ↦ Codeword.decode <$>
      (messageDigestWithHash p j m r : OracleComp HashSpec Digest)) base n t) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    rw [KeyGenerationAndSigning.searchRandomizers]
    apply (isWeightBound_map _ (hash_zero p k (.message j) _ (by simpa using different))).bind (b := 0)
    rintro (_ | d)
    · apply ih
    · trivial

/-- A request at another leaf makes no hash query under the designated header, even when
its randomizer search exhausts its window. -/
theorem sign_header_cost (v : Values) (k : LeafIndex) (r : SigningRequest) (different : r.leafIndex ≠ k) :
    QueryCostAtMost ((hashScheme v).sign () r) (fun x ↦ headerCost (leafHeader v.parameter k) (.inr x)) 0 := by
  rw [hashScheme_sign_apply]
  apply (search_zero _ _ _ different ..).bind (b := 0)
  rintro (_ | ⟨rho,d⟩)
  · trivial
  · exact (sequence_zero _ _ _ fun _ ↦ walk_zero ..).bind fun _ ↦
      (sequence_zero _ _ _ fun _ ↦ tree_zero ..).bind fun _ ↦ isWeightBound_pure _ _ 0

end LeanXmss.DerivationTable
end
