module

public import NativeRustc.Xmss.Codeword
public import Native.Xmss.Fields

/-!
# The Rust functions are the statement's

Each function of `NativeRustc.Xmss.Model` on the bytes of the statement's values (a digest `d` as
`le20 d`, the public parameter `P` as `littleEndianBytes 20 P`) is the statement's function of
`LeanXmss.Verification` over Keccak-f[1600]: the address (`address_eq`), `th` (`th_eq`,
`th_adrs`, and its streaming form through the `Hasher`, `th_hasher`), a chain (`chain_eq`), the
message digest's first 20 bytes (`messageDigest_eq`), the one-time leaf (`wotsLeaf_eq`), the fold
up the path (`root_eq`, by the generic `pathFold_eq`) and verification (`verify_spec`). A hash
output's first 20 bytes are its truncation (`le20_truncateHash`), and the bytes of a
little-endian number are the bytes it was read from (`littleEndianBytes_ofLeNat`,
`le20_ofLeNat`).
-/

@[expose] public section

namespace NativeRustc.Xmss

open HashSig Native

/-- The `n` little-endian bytes of the number of `n` bytes are the bytes. -/
theorem littleEndianBytes_ofLeNat (n : Nat) (b : List UInt8) (hb : b.length = n) :
    littleEndianBytes n (BitVec.ofNat (8 * n) (leNat b)) = b := by
  rw [littleEndianBytes_eq_leBytes]
  apply List.ext_getElem (by simp [leBytes, hb])
  intro k h1 h2
  have hk : k < b.length := h2
  have hlt : leNat b < 2 ^ (8 * n) := by
    have := leNat_lt b
    rw [hb, show 256 ^ n = 2 ^ (8 * n) by rw [pow_mul]; rfl] at this
    exact this
  apply UInt8.toNat_inj.mp
  simp only [leBytes, List.getElem_map, List.getElem_range, UInt8.toNat_ofNat',
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact leNat_div_mod b hk

theorem le20_ofLeNat (b : List UInt8) (hb : b.length = 20) :
    le20 (BitVec.ofNat 160 (leNat b)) = b :=
  littleEndianBytes_ofLeNat 20 b hb

/-- **`Truncate_20` of a hash output is its first 20 bytes.** -/
theorem le20_truncateHash (b : List UInt8) (hb : 20 ≤ b.length) :
    le20 (truncateHash (BitVec.ofNat 256 (leNat b))) = b.take 20 := by
  have h : truncateHash (BitVec.ofNat 256 (leNat b)) =
      BitVec.ofNat digestBits (leNat (b.take 20)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncateHash, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero,
      leNat_take, digestBits]
    rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide)]
  rw [h]
  exact le20_ofLeNat _ (by simp [hb])

open HashSig HashSig.OverPermutation LeanXmss LeanXmss.Verification LeanVM.Semantics
  LeanVM.Protocol.KeccakHash Native Native.Keccak NativeRustc.Keccak

/-! ## The hash and the address -/

/-- **`Truncate_20` of `H` over Keccak-f[1600]** is the first 20 bytes of `keccak256::hash`. -/
theorem le20_truncate_keccakHash (input : HashInput) :
    le20 (truncateHash (Id.run (keccakHash (m := Id) keccakF1600 input))) =
      (hashBytes input).take 20 := by
  rw [keccakHash, Id.run_map]
  exact le20_truncateHash (digestBytes (keccak256 input)) (by simp [digestBytes, wordBytes])

/-- **`u32::to_be_bytes` is `BE_32`.** -/
theorem be32_eq (x : UInt32) {n : Nat} (hx : x.toNat = n) : be32 x = HashSig.bigEndian 4 n := by
  subst hx
  rw [be32, u32Bytes, leBytes, HashSig.bigEndian, List.map_reverse]

/-- **`adrs` is the statement's `address`** at layer and tree `0`, of the fields as numbers. -/
theorem address_eq (typ : UInt8) (k w2 w3 : UInt32) {t kn n2 n3 : Nat} (ht : typ.toNat = t)
    (hk : k.toNat = kn) (h2 : w2.toNat = n2) (h3 : w3.toNat = n3) :
    adrs typ k w2 w3 = HashSig.address 0 0 t kn n2 n3 := by
  have hty : HashSig.bigEndian 1 t = [typ] := by
    subst ht
    simp [HashSig.bigEndian]
  rw [adrs, HashSig.address, be32_eq k hk, be32_eq w2 h2, be32_eq w3 h3, hty]
  rfl

/-- **`th` is the statement's `Th`** on the parameter's bytes. -/
theorem th_eq (P : PublicParameter) (a payload : HashInput) :
    th (littleEndianBytes 20 P) a payload =
      le20 (Id.run (LeanXmss.th (m := Id) keccakF1600 P a payload)) := by
  rw [LeanXmss.th, Id.run_bind, Id.run_pure, le20_truncate_keccakHash, th]
  rfl

/-- `th` at the address of the numbers `t`, `kn`, `n2`, `n3`. -/
theorem th_adrs (P : PublicParameter) (typ : UInt8) (k w2 w3 : UInt32) (payload : HashInput)
    {t kn n2 n3 : Nat} (ht : typ.toNat = t) (hk : k.toNat = kn) (h2 : w2.toNat = n2)
    (h3 : w3.toNat = n3) :
    th (littleEndianBytes 20 P) (adrs typ k w2 w3) payload = le20 (Id.run
      (LeanXmss.th (m := Id) keccakF1600 P (HashSig.address 0 0 t kn n2 n3) payload)) := by
  rw [address_eq typ k w2 w3 ht hk h2 h3]
  exact th_eq P _ payload

/-- **`th` through the `Hasher`**: new, updated with `P`, the address and the payload,
finalized, truncated. -/
theorem th_hasher (pp a payload : List UInt8) :
    th pp a payload = (finalize (update (update (update new pp) a) payload)).take 20 := by
  rw [finalize_eq (holds_update (holds_update (holds_update holds_new pp) _) payload), th, hashBytes,
    List.nil_append, List.append_assoc]

/-- A small number as a `u32`. -/
theorem toNat_toUInt32 {n : Nat} (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

/-! ## WOTS+C -/

/-- **`chain` is the statement's chain walk.** -/
theorem chain_eq (P : PublicParameter) (key : LeafIndex) (i : ChainIndex) {e : UInt32}
    (he : e.toNat = key.val) (start : Nat) : ∀ steps, start + steps ≤ 3 → ∀ v : Digest,
      chain (littleEndianBytes 20 P) e i.val start steps (le20 v) =
        le20 (Id.run (chainWalk (m := Id) keccakF1600 P key i start steps v))
  | 0, _, _ => rfl
  | steps + 1, hs, v => by
    have ih := chain_eq P key i he start steps (by omega) v
    rw [chain, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, ← chain, ih]
    unfold chainWalk
    rw [walkChain, Id.run_bind, dite_eq_left (by unfold chainLength winternitzBits; omega)]
    have hi : i.val < 80 := i.isLt
    rw [th_adrs P _ _ _ _ _ (t := 0) (n3 := start + steps) rfl he (toNat_toUInt32 (by omega))
      (by rw [toNat_toUInt32 (by omega)]; omega)]
    rfl

/-- **`message_digest`'s first 20 bytes are the statement's digest.** -/
theorem messageDigest_eq (P : PublicParameter) (root : Digest) (key : LeafIndex) {e : UInt32}
    (he : e.toNat = key.val) (R : Randomizer) (message : Message) :
    (messageDigest (le20 R) (littleEndianBytes 20 P) (le20 root) e message.bytes.toList).take 20 =
      le20 (Id.run (Verification.messageDigest (m := Id) keccakF1600 P root key message R)) := by
  rw [Verification.messageDigest, Id.run_bind, Id.run_pure, le20_truncate_keccakHash,
    NativeRustc.Xmss.messageDigest, NativeRustc.Xmss.digestInput, LeanXmss.digestInput,
    framedMessage, be32_eq e he]
  simp only [List.append_assoc]
  rfl

/-- `sequenceFin` in `Id` runs each computation. -/
private theorem sequenceFin_id {α : Type} : ∀ {n : Nat} (f : Fin n → Id α),
    Id.run (sequenceFin f) = fun i ↦ Id.run (f i)
  | 0, _ => funext fun i ↦ i.elim0
  | n + 1, f => by
    funext i
    have ih := sequenceFin_id fun j : Fin n ↦ f j.succ
    simp only [sequenceFin, Id.run_bind, Id.run_pure] at ih ⊢
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrFun ih j

/-- **`wots_leaf` is the statement's one-time leaf.** -/
theorem wotsLeaf_eq (P : PublicParameter) (root : Digest) (key : LeafIndex) {e : UInt32}
    (he : e.toNat = key.val) (message : Message) (R : Randomizer) (values : ChainIndex → Digest) :
    wotsLeaf (littleEndianBytes 20 P) (le20 root) e message.bytes.toList (le20 R)
        (List.ofFn fun i ↦ le20 (values i)) =
      (Id.run (otsLeaf (m := Id) keccakF1600 P root key message R values)).map le20 := by
  unfold wotsLeaf otsLeaf
  rw [Id.run_bind]
  have hD := messageDigest_eq P root key he R message
  generalize messageDigest (le20 R) (littleEndianBytes 20 P) (le20 root) e message.bytes.toList =
    bytes at hD ⊢
  generalize Id.run (Verification.messageDigest (m := Id) keccakF1600 P root key message R) = D
    at hD ⊢
  rw [codeword_eq hD]
  unfold Codeword.decode
  by_cases hc : Codeword.Valid D
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hends : chainEnds (littleEndianBytes 20 P) e (digits bytes)
        (List.ofFn fun i ↦ le20 (values i)) =
        List.ofFn fun i : ChainIndex ↦ le20 (Id.run (recoverChain (m := Id) keccakF1600 P key i
          (digestDigits D i) (values i))) := by
      apply List.ext_getElem
        (by simp only [chainEnds, List.length_map, List.length_range, List.length_ofFn]; rfl)
      intro i h1 h2
      have hi : i < 80 := by simpa [chainEnds] using h1
      simp only [chainEnds, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hv : (List.ofFn fun i ↦ le20 (values i)).getD i [] = le20 (values ⟨i, hi⟩) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi),
          Option.getD_some, List.getElem_ofFn]
      have hd3 : (digestDigits (n := chainCount) D ⟨i, hi⟩).val ≤ 3 :=
        Nat.le_of_lt_succ (digestDigits (n := chainCount) D ⟨i, hi⟩).isLt
      rw [hv, getD_digits hD hi]
      exact chain_eq P key ⟨i, hi⟩ he _ _ (by omega) _
    rw [Option.map_some, hends, Id.run_bind, sequenceFin_id, Id.run_bind, Id.run_pure,
      Option.map_some]
    unfold leafHash wotsLeafHash
    rw [th_adrs P _ _ _ _ _ (t := 1) (n2 := 0) (n3 := 0) rfl he rfl rfl, flatten_ofFn]
    rfl
  · rw [ite_eq_right hc, ite_eq_right hc]
    rfl

/-! ## The tree -/

/-- The node's side: bit `j` of the key. -/
theorem and_one_iff {key j : Nat} : key >>> j &&& 1 = 0 ↔ key.testBit j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod,
    decide_eq_false_iff_not]
  omega

/-- **`path_fold` is `foldPath`** when each node is the statement's on the children's bytes. -/
theorem pathFold_eq {n : Nat} (nodeB : Nat → Nat → List UInt8 → List UInt8)
    (nodeS : Nat → Nat → HashInput → Id Digest) (e : Nat) (path : Fin n → Digest) (leaf : Digest)
    (hnode : ∀ l < n, ∀ a b : Digest, nodeB (l + 1) (e >>> (l + 1)) (le20 a ++ le20 b) =
      le20 (Id.run (nodeS l (e / 2 ^ (l + 1)) (nodePayload a b)))) :
    pathFold (le20 leaf) e (List.ofFn fun j ↦ le20 (path j)) nodeB =
      le20 (Id.run (foldPath nodeS e (fun l ↦ if h : l < n then path ⟨l, h⟩ else 0) n leaf)) := by
  suffices key : ∀ j, j ≤ n →
      (List.range j).foldl (fun current z ↦
        nodeB (z + 1) (e >>> (z + 1))
          (if e >>> z &&& 1 = 0
            then current ++ (List.ofFn fun j ↦ le20 (path j)).getD z []
            else (List.ofFn fun j ↦ le20 (path j)).getD z [] ++ current)) (le20 leaf) =
      le20 (Id.run (foldPath nodeS e (fun l ↦ if h : l < n then path ⟨l, h⟩ else 0) j leaf)) by
    rw [pathFold, List.length_ofFn]
    exact key n le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      foldPath, Id.run_bind]
    have hjn : j < n := by omega
    have hsib : (List.ofFn fun j ↦ le20 (path j)).getD j [] = le20 (path ⟨j, hjn⟩) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hjn),
        Option.getD_some, List.getElem_ofFn]
    rw [hsib, dite_eq_left hjn]
    cases hb : e.testBit j
    · rw [ite_eq_left (and_one_iff.mpr hb), ite_eq_right Bool.false_ne_true]
      exact hnode j hjn _ _
    · rw [ite_eq_right (fun h ↦ absurd (and_one_iff.mp h) (by rw [hb]; decide)),
        ite_eq_left (rfl : true = true)]
      exact hnode j hjn _ _

/-- **The root `path_fold` reaches is the statement's fold up the tree.** -/
theorem root_eq (P : PublicParameter) (key : LeafIndex) {e : UInt32} (he : e.toNat = key.val)
    (path : Fin logLifetime → Digest) (leaf : Digest) :
    root (littleEndianBytes 20 P) e (List.ofFn fun j ↦ le20 (path j)) (le20 leaf) =
      le20 (Id.run (treeFold (m := Id) keccakF1600 P key path logLifetime leaf)) := by
  have hk : key.val < 2 ^ 32 := key.isLt
  rw [root, he]
  refine pathFold_eq _ _ _ _ _ fun l hl a b ↦ ?_
  have hl32 : l < 32 := hl
  have hlo : (key.val >>> (l + 1)).toUInt32.toNat = key.val / 2 ^ (l + 1) := by
    rw [toNat_toUInt32 (lt_of_le_of_lt (Nat.shiftRight_le _ _) hk), Nat.shiftRight_eq_div_pow]
  rw [node, th_adrs P _ _ _ _ _ (t := 2) (kn := 0) rfl rfl (toNat_toUInt32 (by omega)) hlo]
  rfl

/-! ## Verification -/

/-- **`verify` is leanXMSS verification on the fields** when the parsed signature holds the bytes
of the statement signature's fields. -/
theorem verify_spec (pk : PublicKeyFields) (leafIndex : LeafIndex) (msg : Message)
    (sig : SignatureFields) (sigB : Signature) (hE : sigB.leafIndex.toNat = leafIndex.val)
    (hR : sigB.randomizer = le20 sig.randomizer)
    (hC : sigB.chainValues = List.ofFn fun i ↦ le20 (sig.chainValues i))
    (hP : sigB.path = List.ofFn fun j ↦ le20 (sig.authenticationPath j)) :
    verify ⟨le20 pk.root, littleEndianBytes 20 pk.parameter⟩ msg.bytes.toList sigB =
      Native.XmssVerifier.verifyFieldsWithKeccak pk leafIndex msg sig := by
  unfold verify Native.XmssVerifier.verifyFieldsWithKeccak Verification.verifyFields
  dsimp only
  rw [hR, hC, hP, wotsLeaf_eq pk.parameter pk.root leafIndex hE msg sig.randomizer
    sig.chainValues, Id.run_bind]
  cases Id.run (otsLeaf (m := Id) keccakF1600 pk.parameter pk.root leafIndex msg
    sig.randomizer sig.chainValues) with
  | none => rfl
  | some leaf =>
    dsimp only [Option.map_some]
    rw [root_eq pk.parameter leafIndex hE, Id.run_bind, Id.run_pure, Bool.eq_iff_iff, beq_iff_eq,
      decide_eq_true_iff, le20_inj]

end NativeRustc.Xmss
