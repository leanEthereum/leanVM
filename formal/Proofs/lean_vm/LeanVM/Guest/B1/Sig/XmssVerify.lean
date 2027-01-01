/-
  LeanVM.Guest.B1.Sig.XmssVerify

  leanXMSS verification with Keccak-256 (`LeanXmss.verifyWithKeccak`) as conditions on its digests:
  the message digest is a codeword, and the path folds the leaf of the recovered chain ends into
  the key's root.
-/

module

public import LeanVM.Guest.B1.Sig.Names
public import Common.LeanXmss.Fields
public import Mathlib.Algebra.BigOperators.Fin
import Common.LeanXmss.Codec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# leanXMSS verification, unfolded

Over Keccak-f[1600] in `Id` every routine of the verifier is a function. `verifyWithKeccak` of the
fields' key and signature holds exactly when the message digest `D` is a codeword
(`LeanXmss.Codeword.Valid`) and the tree fold of the leaf of the chains recovered at `D`'s digits
reaches the key's root. The guest checks those conditions in this order.

A chain's walk one step further hashes the value it reached at the chain's address of that step
(`chainWalk_succ`), and the path's fold one level further hashes the node it reached with the sibling at
that level, ordered by the index's bit (`treeFold_succ`).

The guest dispatches the digest a byte at a time: chain `i`'s digit is digit `i mod 4`, most
significant first, of byte `i / 4` (`digestDigits_val`), and the codeword's digit sum is the sum of
the bytes' digit sums (`digitSum_bytes`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Semantics HashSig HashSig.OverPermutation LeanXmss LeanXmss.Fields

@[expose] public section

/-- Collecting results in `Id` is the function itself. -/
theorem sequenceFin_id {α : Type} : ∀ {n : Nat} (f : Fin n → Id α), sequenceFin f = f
  | 0, f => funext fun i => i.elim0
  | n + 1, f => by
      have ih := sequenceFin_id (fun i : Fin n => f i.succ)
      show (do
        let head ← f 0
        let tail ← sequenceFin fun index : Fin n => f index.succ
        return fun i => if h : i.val = 0 then head else tail ⟨i.val - 1, by omega⟩ : Id _) = f
      rw [ih]
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      show (if h : (Fin.succ j).val = 0 then f 0 else
        f (Fin.succ ⟨(Fin.succ j).val - 1, by omega⟩)) = f j.succ
      simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte]
      rfl

/-- The message digest of a signature at leaf index `e` under the parameter `P` and the root
`root`. -/
def xmssDigest (P : PublicParameter) (root : Digest) (e : LeafIndex) (σ : SignatureFields)
    (msg : Message) : Digest :=
  Id.run (messageDigest (m := Id) keccakF1600 P root e msg σ.randomizer)

/-- Chain `i`'s end, recovered from the signature's value at the digest's digit. -/
def xmssTip (P : PublicParameter) (e : LeafIndex) (σ : SignatureFields) (D : Digest)
    (i : ChainIndex) : Digest :=
  Id.run (recoverChain (m := Id) keccakF1600 P e i (digestDigits D i) (σ.chainValues i))

/-- The one-time key's leaf, the hash of the chain ends. -/
def xmssLeaf (P : PublicParameter) (e : LeafIndex) (σ : SignatureFields) (D : Digest) : Digest :=
  Id.run (leafHash (m := Id) keccakF1600 P e (xmssTip P e σ D))

/-- The root the path folds the leaf into. -/
def xmssRoot (P : PublicParameter) (e : LeafIndex) (σ : SignatureFields) (D : Digest) : Digest :=
  Id.run (treeFold (m := Id) keccakF1600 P e σ.authenticationPath logLifetime (xmssLeaf P e σ D))

/-! ## Chains and paths, a hash at a time -/

/-- **A chain's walk one step further** hashes the value it reached. -/
theorem chainWalk_succ (P : PublicParameter) (key : LeafIndex) (i : ChainIndex) (start k : Nat)
    (v : Digest) (h : start + k < HashSig.chainLength - 1) :
    Id.run (chainWalk (m := Id) keccakF1600 P key i start (k + 1) v) =
      Id.run (tweakableHash (m := Id) keccakF1600 P (.chain key i ⟨start + k, h⟩)
        (littleEndianBytes 20 (Id.run (chainWalk (m := Id) keccakF1600 P key i start k v)))) := by
  simp only [chainWalk, walkChain, h, ↓reduceDIte]
  rfl

/-- **The path's fold one level further** hashes the node it reached with the sibling at that
level, the sibling first at the index's bit `1`. -/
theorem treeFold_succ (P : PublicParameter) (key : LeafIndex) (path : Fin logLifetime → Digest)
    {z : Nat} (hz : z < logLifetime) (leaf : Digest) :
    Id.run (treeFold (m := Id) keccakF1600 P key path (z + 1) leaf) =
      Id.run (tweakableHash (m := Id) keccakF1600 P (.node (z + 1) (key.val / 2 ^ (z + 1)))
        (if key.val.testBit z then
          nodePayload (path ⟨z, hz⟩) (Id.run (treeFold (m := Id) keccakF1600 P key path z leaf))
        else nodePayload (Id.run (treeFold (m := Id) keccakF1600 P key path z leaf)) (path ⟨z, hz⟩))) := by
  simp only [treeFold, foldPath, hz, ↓reduceDIte]
  rfl

/-! ## Digits by bytes -/

theorem digitSum4_le (v : ℕ) : digitSum4 v ≤ 12 := by
  unfold digitSum4 byteDigit; omega

/-- Byte `g < 20` of a digest's little-endian bytes. -/
theorem le20_byte (D : Digest) {g : ℕ} (hg : g < 20) :
    ((littleEndianBytes 20 D).getD g 0).toNat = D.toNat / 2 ^ (8 * g) % 256 := by
  have hl : g < (littleEndianBytes 20 D).length := by simp [littleEndianBytes, hg]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simp only [littleEndianBytes, List.getElem_ofFn, UInt8.toNat_ofBitVec]
  show (D.toNat >>> (8 * g)) % 2 ^ 8 = _
  rw [Nat.shiftRight_eq_div_pow]

/-- Chain `i`'s digit: digit `i mod 4` of the digest's byte `i / 4`. -/
theorem digestDigits_val (D : Digest) {i : ℕ} (hi : i < 80) :
    (digestDigits D (⟨i, hi⟩ : Fin 80)).val = byteDigit (D.toNat / 2 ^ (8 * (i / 4)) % 256) (i % 4) := by
  change (BitVec.extractLsb' (8 * (i / 4) + 6 - 2 * (i % 4)) 2 D).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hj := Nat.mod_lt i (show 0 < 4 by norm_num)
  rw [show 8 * (i / 4) + 6 - 2 * (i % 4) = 8 * (i / 4) + (6 - 2 * (i % 4)) by omega, pow_add,
    ← Nat.div_div_eq_div_mul, byteDigit]
  generalize D.toNat / 2 ^ (8 * (i / 4)) = n
  generalize i % 4 = j at hj ⊢
  interval_cases j <;> simp <;> omega

/-- Sums over the `4 n` digits of `n` groups. -/
theorem sum_digits (f : ℕ → ℕ → ℕ) : ∀ n, ∑ i ∈ Finset.range (4 * n), f (i / 4) (i % 4) =
    ∑ g ∈ Finset.range n, (f g 0 + f g 1 + f g 2 + f g 3)
  | 0 => by simp
  | n + 1 => by
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, sum_digits f n,
      Finset.sum_range_succ]
    simp only [show (4 * n) / 4 = n by omega, show (4 * n + 1) / 4 = n by omega,
      show (4 * n + 1 + 1) / 4 = n by omega, show (4 * n + 1 + 1 + 1) / 4 = n by omega,
      show (4 * n) % 4 = 0 by omega, show (4 * n + 1) % 4 = 1 by omega,
      show (4 * n + 1 + 1) % 4 = 2 by omega, show (4 * n + 1 + 1 + 1) % 4 = 3 by omega]
    ring

/-- **A codeword's digit sum, by bytes.** -/
theorem digitSum_bytes (D : Digest) :
    digitSum (digestDigits D : Encoding) = ∑ g ∈ Finset.range 20, digitSum4 (D.toNat / 2 ^ (8 * g) % 256) := by
  rw [digitSum, List.sum_ofFn]
  have h := sum_digits (fun q j => byteDigit (D.toNat / 2 ^ (8 * q) % 256) j) 20
  simp only [show (4 * 20 : ℕ) = 80 from rfl] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [digitSum4]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => digestDigits_val D i.isLt

/-- **A codeword's digit sum, by the digest's bytes as a list.** -/
theorem digitSum_bytes' (D : Digest) :
    digitSum (digestDigits D : Encoding) =
      ∑ g ∈ Finset.range 20, digitSum4 ((littleEndianBytes 20 D).getD g 0).toNat := by
  rw [digitSum_bytes]
  exact Finset.sum_congr rfl fun g hg => by rw [le20_byte D (Finset.mem_range.mp hg)]

/-- **leanXMSS verification of fields**: the digest is a codeword and the path reaches the root. -/
theorem xmss_verifyFields_iff (pk : PublicKeyFields) (msg : Message) (σ : SignatureFields) :
    Id.run (verifyFields (m := Id) keccakF1600 pk msg σ) = true ↔
      Codeword.Valid (xmssDigest pk.parameter pk.root σ.leafIndex σ msg) ∧
        xmssRoot pk.parameter σ.leafIndex σ (xmssDigest pk.parameter pk.root σ.leafIndex σ msg) =
          pk.root := by
  by_cases hv : Codeword.Valid (xmssDigest pk.parameter pk.root σ.leafIndex σ msg)
  · have hd : Codeword.decode (xmssDigest pk.parameter pk.root σ.leafIndex σ msg) =
        some (digestDigits (xmssDigest pk.parameter pk.root σ.leafIndex σ msg)) := by
      simp [Codeword.decode, hv]
    simp only [verifyFields, otsLeaf]
    simp only [xmssDigest] at hd
    simp only [Id.run_bind, Id.run_pure, hd, sequenceFin_id, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨hv, h⟩, fun h ↦ h.2⟩
  · have hd : Codeword.decode (xmssDigest pk.parameter pk.root σ.leafIndex σ msg) = none := by
      simp [Codeword.decode, hv]
    simp only [verifyFields, otsLeaf]
    simp only [xmssDigest] at hd
    simp only [Id.run_bind, Id.run_pure, hd, Bool.false_eq_true, false_iff, not_and]
    exact fun h ↦ absurd h hv

/-- **leanXMSS verification with Keccak-256** of a key and the fields' signature. -/
theorem xmss_verify_fields_iff (pk : PublicKey) (msg : Message) (σ : SignatureFields) :
    verifyWithKeccak pk msg σ.toSignature = true ↔
      Codeword.Valid (xmssDigest pk.fields.parameter pk.fields.root σ.leafIndex σ msg) ∧
        xmssRoot pk.fields.parameter σ.leafIndex σ
          (xmssDigest pk.fields.parameter pk.fields.root σ.leafIndex σ msg) = pk.fields.root := by
  rw [verifyWithKeccak, Fields.verify, SignatureFields.toSignature_fields]
  exact xmss_verifyFields_iff pk.fields msg σ

end
end LeanVM.Guest.B1.Sig
