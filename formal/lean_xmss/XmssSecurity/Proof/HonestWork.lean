module

public import Statement.LeanXmss
public import Common.StructuralCost
import Common.SequenceFin
import Common.Codec

/-!
# Primitive permutation work of the 144-bit signer

A full height-`h` subtree contains `2^h` one-time keys. Each authentication-path entry is the
root of a sibling subtree. All counts include the permutation calls within long Keccak inputs.
-/

public section
namespace LeanXmss.HonestWork

open Rpm HashSig HashSig.OverPermutation LeanVM.Protocol.KeccakHash
open Verification KeyGenerationAndSigning

abbrev Uses {α : Type} (c : Comp α) (n : Nat) := c.QueryCostAtMost permutationCallCost n

private theorem absorb (n : Nat) (st : LeanVM.Semantics.KeccakState) (d : HashInput) :
    Uses (absorbWith queryPermutation n st d) (n+1) := by
  induction n generalizing st d with
  | zero => exact Free.QueryCostAtMost.ask _
  | succ n ih =>
    exact ((Free.QueryCostAtMost.ask (w := permutationCallCost) _).bind
      (fun _ ↦ ih _ _)).mono (by change 1 + (n+1) ≤ n+1+1; omega)

private theorem tweak (p : LeanXmss.PublicParameter) (f : TweakFields) (d : HashInput) :
    Uses (th queryPermutation p f d) ((48+d.length)/136+1) := by
  have len : (thInput p f d).length = 48+d.length := by
    simp [thInput, paddedDigest, addressBytes, littleEndianBytes]; omega
  rw [← len]
  exact ((absorb _ _ _).map _).map _ |>.map _

private theorem one (p : LeanXmss.PublicParameter) (f : TweakFields) (d : HashInput)
    (h : d.length < 88) : Uses (th queryPermutation p f d) 1 := by
  apply (tweak ..).mono
  rw [Nat.div_eq_of_lt (by omega : 48 + d.length < 136)]

theorem seqCost {n : Nat} {α : Type} (c : Fin n → Comp α) (b : Fin n → Nat)
    (h : ∀ i, Uses (c i) (b i)) : Uses (sequenceFin c) (∑ i, b i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Common.sequenceFin_succ, Fin.sum_univ_succ]
    exact (h 0).bind fun _ ↦ ((ih (fun i ↦ c i.succ) (fun i ↦ b i.succ)
      (fun i ↦ h i.succ))).map _

theorem allChains {α : Type} (c : ChainIndex → Comp α) (n : Nat)
    (h : ∀ i, Uses (c i) n) : Uses (sequenceFin c) (72*n) := by
  apply (seqCost c (fun _ ↦ n) h).mono
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right n (by decide)

theorem chain (p : LeanXmss.PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (start n : Nat) (v : LeanXmss.Digest) :
    Uses (chainWalk queryPermutation p k i start n v) n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    unfold chainWalk at ih ⊢
    rw [walkChain]
    apply ih.bind
    intro u
    split
    · apply one
      simp [chainPayload, paddedDigest, littleEndianBytes]
    · trivial

theorem leaf (p : LeanXmss.PublicParameter) (k : LeafIndex)
    (vs : ChainIndex → LeanXmss.Digest) : Uses (leafHash queryPermutation p k vs) 18 := by
  apply (tweak ..).mono
  simp [List.length_flatMap, paddedDigest, littleEndianBytes]
  change (48 + (List.ofFn (fun _ : Fin 72 ↦ (32 : Nat))).sum) / 136 < 18
  decide

private theorem msg (p : LeanXmss.PublicParameter) (k : LeafIndex) (m : Message)
    (r : LeanXmss.Randomizer) : Uses (messageDigest queryPermutation p k m r) 1 := by
  apply one
  simp [paddedDigest, littleEndianBytes]

private theorem secrets (p : LeanXmss.PublicParameter) (k : LeafIndex) (s : HashOutput) :
    Uses (otsSecrets queryPermutation p k s) 72 := by
  apply allChains _ 1
  intro i
  apply one
  simp [littleEndianBytes]

private theorem endpoints (p : LeanXmss.PublicParameter) (k : LeafIndex) (s : HashOutput) :
    Uses (oneTimePublicKey queryPermutation p k s) 288 := by
  apply (secrets p k s).bind (b := 216)
  intro vs
  exact allChains _ 3 (fun i ↦ chain p k i 0 3 (vs i))

theorem node (p : LeanXmss.PublicParameter) (h i : Nat) (x y : LeanXmss.Digest) :
    Uses (tweakableHash queryPermutation p (.node h i) (LeanXmss.nodePayload x y)) 1 := by
  apply one
  simp [LeanXmss.nodePayload, paddedDigest, littleEndianBytes]

/-- A subtree costs at most 306 calls per leaf and one per internal node. -/
theorem tree (p : LeanXmss.PublicParameter) (s : HashOutput) (h i : Nat) :
    Uses (treeNode queryPermutation p s h i) (307*2^h-1) := by
  induction h generalizing i with
  | zero => exact (endpoints ..).bind (fun _ ↦ leaf ..)
  | succ h ih =>
    unfold treeNode
    rw [buildTreeWith]
    have hn : 0 < 2^h := Nat.two_pow_pos _
    refine ((ih (2*i)).bind (fun _ ↦ (ih (2*i+1)).bind (fun _ ↦ node ..))).mono ?_
    rw [pow_succ]
    omega

/-- The sibling subtrees use each height from zero through 31 once. -/
theorem path (p : LeanXmss.PublicParameter) (s : HashOutput) (k : LeafIndex) :
    Uses (treePath queryPermutation p s k) (307*(2^32-1)-32) := by
  apply (seqCost _ (fun i : Fin logLifetime ↦ 307*2^i.val-1) (fun i ↦ tree p s i.val _)).mono
  decide

theorem parameter (s : HashOutput) : Uses (publicParameterOf queryPermutation s) 1 := by
  apply one
  simp [littleEndianBytes]

theorem search (p : LeanXmss.PublicParameter) (k : LeafIndex) (m : Message)
    (r : LeanXmss.Randomizer) (attempts trial : Nat) :
    Uses (searchRandomizers (fun rho ↦ Codeword.decode <$> messageDigest queryPermutation p k m rho)
      r attempts trial) attempts := by
  induction attempts generalizing trial with
  | zero => trivial
  | succ n ih =>
    rw [searchRandomizers]
    refine (((msg p k m _).map Codeword.decode).bind (b := n) ?_).mono (by omega)
    intro v
    cases v with
    | none => exact ih _
    | some => trivial

private theorem opened (p : LeanXmss.PublicParameter) (k : LeafIndex) (s : HashOutput) (m : Message)
    (r : LeanXmss.Randomizer) (n j : Nat) :
    Uses (otsSignFrom queryPermutation p k s m r n j) (n+288) := by
  apply (search p k m r n j).bind
  intro v
  cases v with
  | none => trivial
  | some pair =>
    apply (secrets ..).bind (b := 216)
    intro vs
    apply Free.QueryCostAtMost.map
    apply allChains _ 3
    intro i
    exact (chain p k i 0 _ (vs i)).mono (Nat.le_of_lt_succ (pair.2 i).isLt)

theorem sign (p : LeanXmss.PublicParameter) (s : HashOutput) (r : SigningRequest) :
    Uses (signWithSchemeSeed queryPermutation s p r.leafIndex r.message) (308*2^32-1) := by
  have ots : Uses (otsSign queryPermutation p r.leafIndex s r.message) (1+(2^32+288)) :=
    (one _ _ _ (by simp [littleEndianBytes])).bind fun _ ↦ opened ..
  apply (ots.bind (b := 307*(2^32-1)-32) ?_).mono (by decide)
  intro v
  cases v with
  | none => trivial
  | some => exact (path ..).map _

private theorem folded (p : LeanXmss.PublicParameter) (k : LeafIndex) (siblings : Fin logLifetime → LeanXmss.Digest)
    (n : Nat) (v : LeanXmss.Digest) : Uses (treeFold queryPermutation p k siblings n v) n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    unfold treeFold at ih ⊢
    rw [foldPathWith]
    apply ih.bind
    intro _
    split <;> apply node

/-- A valid digest leaves exactly 69 WOTS chain steps for verification. -/
theorem verificationChainSteps (d : LeanXmss.Digest) (w : Encoding) (hd : Codeword.decode d = some w) :
    (∑ i, (3 - (w i).val)) = 69 := by
  unfold Codeword.decode at hd
  split at hd
  next hv =>
    cases hd
    change digitSum _ = 147 at hv
    rw [Common.digitSum_eq_sum] at hv
    have tot : (∑ i, (3 - (Codeword.digestDigits d i).val)) + (∑ i, (Codeword.digestDigits d i).val) =
        ∑ _i : ChainIndex, 3 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (Nat.le_of_lt_succ (Codeword.digestDigits d i).isLt)
    have hc : (∑ _i : ChainIndex, 3) = 216 := by decide
    rw [hc] at tot
    change (∑ i : ChainIndex, (Codeword.digestDigits d i).val) = 147 at hv
    rw [hv] at tot
    omega
  next => cases hd

private theorem otsVerify (p : LeanXmss.PublicParameter) (k : LeafIndex) (m : Message)
    (r : LeanXmss.Randomizer) (vs : ChainIndex → LeanXmss.Digest) :
    Uses (otsLeaf queryPermutation p k m r vs) (1+(69+18)) := by
  unfold otsLeaf
  apply (msg p k m r).bind
  intro d
  cases hd : Codeword.decode d with
  | none => trivial
  | some w =>
    apply Free.QueryCostAtMost.bind (a := 69) (b := 18)
    · rw [← verificationChainSteps d w hd]
      exact seqCost _ _ fun i ↦ chain p k i (w i).val (3-(w i).val) (vs i)
    · intro _
      exact (leaf ..).map _

attribute [local irreducible] treeFold

private theorem verifyDecoded (pk : PublicKeyFields) (m : Message) (sig : SignatureFields) :
    Uses (verifyFields queryPermutation pk m sig) 120 := by
  unfold verifyFields
  apply (otsVerify pk.parameter sig.leafIndex m sig.randomizer sig.chainValues).bind (b := 32)
  intro o
  cases o with
  | none => trivial
  | some v =>
    simp only
    have hc := folded pk.parameter sig.leafIndex sig.authenticationPath logLifetime v
    generalize treeFold queryPermutation pk.parameter sig.leafIndex sig.authenticationPath
      logLifetime v = c at hc ⊢
    exact Free.QueryCostAtMost.bind (b := 0) hc (fun _ ↦ trivial)

/-- Verification needs at most 120 permutations, including the 18 used by the leaf hash. -/
theorem verify (pk : PublicKey) (f : Forgery) :
    Uses (Verification.verify queryPermutation pk f.message f.signature) 120 :=
  verifyDecoded pk.fields f.message f.signature.fields

end LeanXmss.HonestWork
