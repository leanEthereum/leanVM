/-
  LeanVM.Guest.B1.Sig.XmssVerify

  leanXMSS verification with Keccak-256 (`LeanXmss.verifyWithKeccak`) as conditions on its digests:
  the message digest is a codeword, and the path folds the leaf of the recovered chain ends into
  the key's root.
-/

module

public import Statement.LeanXmss
import LeanXmss.Codec

/-!
# leanXMSS verification, unfolded

Over Keccak-f[1600] in `Id` every routine of the verifier is a function. `verifyWithKeccak` of the
fields' key and signature holds exactly when the message digest `D` is a codeword
(`LeanXmss.Codeword.Valid`) and the tree fold of the leaf of the chains recovered at `D`'s digits
reaches the key's root (`xmss_verify_iff`). The guest checks those conditions in this order.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Semantics HashSig HashSig.OverPermutation LeanXmss LeanXmss.Verification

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

/-- The message digest of a signature under the parameter `P` and the root `root`. -/
def xmssDigest (P : PublicParameter) (root : Digest) (σ : SignatureFields) (msg : Message) : Digest :=
  Id.run (messageDigest (m := Id) keccakF1600 P root σ.leafIndex msg σ.randomizer)

/-- Chain `i`'s end, recovered from the signature's value at the digest's digit. -/
def xmssTip (P : PublicParameter) (σ : SignatureFields) (D : Digest) (i : ChainIndex) : Digest :=
  Id.run (recoverChain (m := Id) keccakF1600 P σ.leafIndex i (digestDigits D i) (σ.chainValues i))

/-- The one-time key's leaf, the hash of the chain ends. -/
def xmssLeaf (P : PublicParameter) (σ : SignatureFields) (D : Digest) : Digest :=
  Id.run (leafHash (m := Id) keccakF1600 P σ.leafIndex (xmssTip P σ D))

/-- The root the path folds the leaf into. -/
def xmssRoot (P : PublicParameter) (σ : SignatureFields) (D : Digest) : Digest :=
  Id.run (treeFold (m := Id) keccakF1600 P σ.leafIndex σ.authenticationPath logLifetime
    (xmssLeaf P σ D))

/-- **leanXMSS verification of fields**: the digest is a codeword and the path reaches the root. -/
theorem xmss_verifyFields_iff (pk : PublicKeyFields) (msg : Message) (σ : SignatureFields) :
    Id.run (verifyFields (m := Id) keccakF1600 pk msg σ) = true ↔
      Codeword.Valid (xmssDigest pk.parameter pk.root σ msg) ∧
        xmssRoot pk.parameter σ (xmssDigest pk.parameter pk.root σ msg) = pk.root := by
  by_cases hv : Codeword.Valid (xmssDigest pk.parameter pk.root σ msg)
  · have hd : Codeword.decode (xmssDigest pk.parameter pk.root σ msg) =
        some (digestDigits (xmssDigest pk.parameter pk.root σ msg)) := by
      simp [Codeword.decode, hv]
    simp only [verifyFields, otsLeaf]
    simp only [xmssDigest] at hd
    simp only [Id.run_bind, Id.run_pure, hd, sequenceFin_id, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨hv, h⟩, fun h ↦ h.2⟩
  · have hd : Codeword.decode (xmssDigest pk.parameter pk.root σ msg) = none := by
      simp [Codeword.decode, hv]
    simp only [verifyFields, otsLeaf]
    simp only [xmssDigest] at hd
    simp only [Id.run_bind, Id.run_pure, hd, Bool.false_eq_true, false_iff, not_and]
    exact fun h ↦ absurd h hv

/-- **leanXMSS verification with Keccak-256**, of the fields' key and signature. -/
theorem xmss_verify_iff (pk : PublicKeyFields) (msg : Message) (σ : SignatureFields) :
    verifyWithKeccak pk.toPublicKey msg σ.toSignature = true ↔
      Codeword.Valid (xmssDigest pk.parameter pk.root σ msg) ∧
        xmssRoot pk.parameter σ (xmssDigest pk.parameter pk.root σ msg) = pk.root := by
  rw [verifyWithKeccak, verify_toPublicKey, SignatureFields.toSignature_fields]
  exact xmss_verifyFields_iff pk msg σ

end
end LeanVM.Guest.B1.Sig
