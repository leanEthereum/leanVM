/-
  LeanVM.Guest.B1.Sig.SphincsVerify

  leanSPHINCS verification with Keccak-256 (`Sphincs.verifyWithKeccak`) as conditions on its
  digests: each layer's encoding digest is a codeword, and the top layer's root is the key's.
-/

module

public import Statement.LeanSphincs
import Sphincs.Codec

/-!
# leanSPHINCS verification, unfolded

Over Keccak-f[1600] in `Id` every routine of the verifier is a function. From the message digest
(`spMsgDigest`) come the index (`spIndex`) and the FORS public key (`spForsPk`); layer `l`'s key
signs what the layer below gives, the FORS key at the bottom: its encoding digest (`spEnc`) must
be a codeword (`spSigns`), and the leaf of the chains recovered at its digits, folded up the
layer's path, is the layer's root (`spUp`). `verifyWithKeccak` of the fields' key and signature
holds exactly when the three layers sign and the top root is `PK.root` (`sphincs_verify_iff`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Semantics HashSig.OverPermutation Sphincs Sphincs.Verification

@[expose] public section

/-- Collecting results in `Id` is the function itself. -/
theorem sp_sequenceFin_id {α : Type} : ∀ {n : Nat} (f : Fin n → Id α), sequenceFin f = f
  | 0, f => funext fun i => i.elim0
  | n + 1, f => by
      have ih := sp_sequenceFin_id (fun i : Fin n => f i.succ)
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

/-- `H_msg`'s digest of a message under the key's fields and the signature's randomizer. -/
def spMsgDigest (pk : PublicKeyFields) (σ : SignatureFields) (msg : HashSig.Message) :
    MessageDigest :=
  Id.run (messageDigest (m := Id) keccakF1600 pk σ.randomizer msg)

/-- The index the digest selects. -/
def spIndex (pk : PublicKeyFields) (σ : SignatureFields) (msg : HashSig.Message) : Index :=
  digestIndex (spMsgDigest pk σ msg)

/-- The FORS public key the opening reaches at the digest's leaves. -/
def spForsPk (pk : PublicKeyFields) (σ : SignatureFields) (msg : HashSig.Message) : Digest :=
  Id.run (forsRecover (m := Id) keccakF1600 pk.publicSeed (spIndex pk σ msg)
    (digestForsLeaves (spMsgDigest pk σ msg)) σ.forsOpening)

/-- Layer `l`'s encoding digest of `message` under its counter, at the index's key. -/
def spEnc (P : PublicParameter) (idx : Index) (σ : SignatureFields) (l : Layer)
    (message : Digest) : Digest :=
  Id.run (tweakableHash (m := Id) keccakF1600 P
    (.encoding l (treeOfIndex l idx) (leafOfIndex l idx))
    (HashSig.littleEndianBytes 18 message ++ HashSig.bigEndianBytes 4 (σ.layers l).counter))

/-- Layer `l`'s key signs `message`: the encoding digest's digits are a codeword. -/
def spSigns (P : PublicParameter) (idx : Index) (σ : SignatureFields) (l : Layer)
    (message : Digest) : Prop :=
  TargetSum.Valid (TargetSum.base2bDigits (spEnc P idx σ l message))

instance (P : PublicParameter) (idx : Index) (σ : SignatureFields) (l : Layer) (message : Digest) :
    Decidable (spSigns P idx σ l message) :=
  inferInstanceAs (Decidable (TargetSum.Valid _))

/-- Chain `i`'s end of layer `l`'s key, recovered from the signature's value at `D`'s digit. -/
def spTip (P : PublicParameter) (idx : Index) (σ : SignatureFields) (l : Layer) (D : Digest)
    (i : ChainIndex) : Digest :=
  Id.run (recoverChain (m := Id) keccakF1600 P l (treeOfIndex l idx) (leafOfIndex l idx) i
    (TargetSum.base2bDigits D i) ((σ.layers l).chainValues i))

/-- Layer `l`'s one-time leaf, the hash of the chain ends. -/
def spLeaf (P : PublicParameter) (idx : Index) (σ : SignatureFields) (l : Layer) (D : Digest) :
    Digest :=
  Id.run (leafHash (m := Id) keccakF1600 P l (treeOfIndex l idx) (leafOfIndex l idx)
    (spTip P idx σ l D))

/-- Layer `l`'s root, the leaf folded up the layer's path. -/
def spRoot (P : PublicParameter) (idx : Index) (σ : SignatureFields) (l : Layer) (D : Digest) :
    Digest :=
  Id.run (treeFold (m := Id) keccakF1600 P l (treeOfIndex l idx) (leafOfIndex l idx)
    (layerPath σ l) (layerHeight l) (spLeaf P idx σ l D))

/-- Layer `l`'s root above `message`: its key's leaf at the encoding of `message`, folded up. -/
def spUp (P : PublicParameter) (idx : Index) (σ : SignatureFields) (l : Layer)
    (message : Digest) : Digest :=
  spRoot P idx σ l (spEnc P idx σ l message)

/-- A layer's one-time leaf: some leaf exactly when the key signs. -/
theorem otsLeaf_eq (P : PublicParameter) (idx : Index) (σ : SignatureFields) (l : Layer)
    (message : Digest) :
    Id.run (otsLeaf (m := Id) keccakF1600 P l (treeOfIndex l idx) (leafOfIndex l idx) message
        (σ.layers l).counter (σ.layers l).chainValues) =
      if spSigns P idx σ l message then some (spLeaf P idx σ l (spEnc P idx σ l message))
      else none := by
  unfold spSigns
  by_cases hv : TargetSum.Valid (TargetSum.base2bDigits (spEnc P idx σ l message))
  · have hd : TargetSum.decodeDigest (spEnc P idx σ l message) =
        some (TargetSum.base2bDigits (spEnc P idx σ l message)) := by
      simp [TargetSum.decodeDigest, hv]
    simp only [spEnc] at hd
    simp only [otsLeaf, encode, Id.run_bind, Id.run_pure, hd, sp_sequenceFin_id]
    simp only [eq_true hv, ite_true]
    rfl
  · have hd : TargetSum.decodeDigest (spEnc P idx σ l message) = none := by
      simp [TargetSum.decodeDigest, hv]
    simp only [spEnc] at hd
    simp only [otsLeaf, encode, Id.run_bind, Id.run_pure, hd, eq_false hv, ite_false]

/-- One layer of the walk up the hypertree, layer `l` the `n + 1`-th from the top. -/
theorem verifyLayers_succ (P : PublicParameter) (idx : Index) (σ : SignatureFields) {n : Nat}
    (l : Layer) (hn : n < layerCount) (hl : layerCount - 1 - n = l.val) (message : Digest) :
    Id.run (verifyLayers (m := Id) keccakF1600 P idx σ (n + 1) message) =
      if spSigns P idx σ l message then
        (if n = 0 then some (spUp P idx σ l message)
        else Id.run (verifyLayers (m := Id) keccakF1600 P idx σ n (spUp P idx σ l message)))
      else none := by
  obtain ⟨l, hl'⟩ := l
  subst hl
  rw [verifyLayers, dite_eq_left_of_eq_true (eq_true hn)]
  simp only [Id.run_bind]
  rw [otsLeaf_eq]
  by_cases h : spSigns P idx σ ⟨layerCount - 1 - n, hl'⟩ message
  · simp only [eq_true h, ite_true]
    rfl
  · simp only [eq_false h, ite_false]
    rfl

theorem spDigest_fold (pk : PublicKeyFields) (σ : SignatureFields) (msg : HashSig.Message) :
    Id.run (messageDigest (m := Id) keccakF1600 pk σ.randomizer msg) = spMsgDigest pk σ msg := rfl

theorem spIndex_fold (pk : PublicKeyFields) (σ : SignatureFields) (msg : HashSig.Message) :
    digestIndex (spMsgDigest pk σ msg) = spIndex pk σ msg := rfl

theorem spForsPk_fold (pk : PublicKeyFields) (σ : SignatureFields) (msg : HashSig.Message) :
    Id.run (forsRecover (m := Id) keccakF1600 pk.publicSeed (spIndex pk σ msg)
      (digestForsLeaves (spMsgDigest pk σ msg)) σ.forsOpening) = spForsPk pk σ msg := rfl

/-- The verifier of fields over any permutation accepts exactly when the walk up the hypertree
reaches `PK.root`. -/
theorem verifyFields_run_eq_true (π : KeccakState → Id KeccakState) (pk : PublicKeyFields)
    (msg : HashSig.Message) (σ : SignatureFields) :
    Id.run (verifyFields (m := Id) π pk msg σ) = true ↔
      Id.run (verifyLayers (m := Id) π pk.publicSeed
          (digestIndex (Id.run (messageDigest (m := Id) π pk σ.randomizer msg))) σ layerCount
          (Id.run (forsRecover (m := Id) π pk.publicSeed
            (digestIndex (Id.run (messageDigest (m := Id) π pk σ.randomizer msg)))
            (digestForsLeaves (Id.run (messageDigest (m := Id) π pk σ.randomizer msg)))
            σ.forsOpening))) = some pk.root := by
  simp only [verifyFields, Id.run_bind]
  split
  · rename_i h; simp [h]
  · rename_i h
    simp only [Id.run_pure, Bool.false_eq_true, false_iff]
    exact fun e => h _ e

/-- The verifier of fields accepts exactly when the walk up the hypertree reaches `PK.root`. -/
theorem verifyFields_eq_true (pk : PublicKeyFields) (msg : HashSig.Message)
    (σ : SignatureFields) :
    Id.run (verifyFields (m := Id) keccakF1600 pk msg σ) = true ↔
      Id.run (verifyLayers (m := Id) keccakF1600 pk.publicSeed (spIndex pk σ msg) σ layerCount
        (spForsPk pk σ msg)) = some pk.root := by
  have h := verifyFields_run_eq_true keccakF1600 pk msg σ
  rw [spDigest_fold, spIndex_fold, spForsPk_fold] at h
  exact h

/-- **leanSPHINCS verification of fields**: the three layers sign, and the top root is the
key's. -/
theorem sphincs_verifyFields_iff (pk : PublicKeyFields) (msg : HashSig.Message)
    (σ : SignatureFields) :
    Id.run (verifyFields (m := Id) keccakF1600 pk msg σ) = true ↔
      spSigns pk.publicSeed (spIndex pk σ msg) σ 0 (spForsPk pk σ msg) ∧
      spSigns pk.publicSeed (spIndex pk σ msg) σ 1
        (spUp pk.publicSeed (spIndex pk σ msg) σ 0 (spForsPk pk σ msg)) ∧
      spSigns pk.publicSeed (spIndex pk σ msg) σ 2
        (spUp pk.publicSeed (spIndex pk σ msg) σ 1
          (spUp pk.publicSeed (spIndex pk σ msg) σ 0 (spForsPk pk σ msg))) ∧
      spUp pk.publicSeed (spIndex pk σ msg) σ 2
        (spUp pk.publicSeed (spIndex pk σ msg) σ 1
          (spUp pk.publicSeed (spIndex pk σ msg) σ 0 (spForsPk pk σ msg))) = pk.root := by
  rw [verifyFields_eq_true]
  generalize spForsPk pk σ msg = F
  generalize spIndex pk σ msg = I
  generalize pk.publicSeed = P
  have s2 := verifyLayers_succ P I σ (n := 2) 0 (by decide) rfl F
  have s1 := verifyLayers_succ P I σ (n := 1) 1 (by decide) rfl (spUp P I σ 0 F)
  have s0 := verifyLayers_succ P I σ (n := 0) 2 (by decide) rfl
    (spUp P I σ 1 (spUp P I σ 0 F))
  simp only [Nat.reduceAdd] at s2 s1 s0
  change Id.run (verifyLayers (m := Id) keccakF1600 P I σ 3 F) = some pk.root ↔ _
  rw [s2, s1, s0]
  by_cases h0 : spSigns P I σ 0 F <;> by_cases h1 : spSigns P I σ 1 (spUp P I σ 0 F) <;>
    by_cases h2 : spSigns P I σ 2 (spUp P I σ 1 (spUp P I σ 0 F)) <;> simp [h0, h1, h2]

/-- **leanSPHINCS verification with Keccak-256**, of the fields' key and signature. -/
theorem sphincs_verify_iff (pk : PublicKeyFields) (msg : HashSig.Message) (σ : SignatureFields) :
    verifyWithKeccak pk.toPublicKey msg σ.toSignature = true ↔
      spSigns pk.publicSeed (spIndex pk σ msg) σ 0 (spForsPk pk σ msg) ∧
      spSigns pk.publicSeed (spIndex pk σ msg) σ 1
        (spUp pk.publicSeed (spIndex pk σ msg) σ 0 (spForsPk pk σ msg)) ∧
      spSigns pk.publicSeed (spIndex pk σ msg) σ 2
        (spUp pk.publicSeed (spIndex pk σ msg) σ 1
          (spUp pk.publicSeed (spIndex pk σ msg) σ 0 (spForsPk pk σ msg))) ∧
      spUp pk.publicSeed (spIndex pk σ msg) σ 2
        (spUp pk.publicSeed (spIndex pk σ msg) σ 1
          (spUp pk.publicSeed (spIndex pk σ msg) σ 0 (spForsPk pk σ msg))) = pk.root := by
  rw [verifyWithKeccak, verify_toPublicKey, SignatureFields.toSignature_fields]
  exact sphincs_verifyFields_iff pk msg σ

end
end LeanVM.Guest.B1.Sig
