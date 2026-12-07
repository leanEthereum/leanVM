module

public import NativeRustc.Xmss.Codeword
public import Native.Xmss.Fields

/-!
# The Rust functions are the statement's

Each function of `NativeRustc.Xmss.Model` on the bytes of the statement's values (a digest `d` as
`le16 d`, the public parameter `P` as `littleEndianBytes 16 P`) is the statement's function of
`LeanXmss.Verification` over Keccak-f[1600]: the address (`address_eq`), `th` (`th_eq`,
`th_tweak`, and its streaming form through the `Hasher`, `th_hasher`), a chain (`chain_eq`), the
message digest (`messageDigest_eq`, `messageDigest_hasher`), the one-time leaf (`wotsLeaf_eq`),
the fold up the path (`root_eq`, by the generic `pathFold_eq`) and verification (`verify_spec`).
-/

@[expose] public section

namespace NativeRustc.Xmss

open HashSig HashSig.OverPermutation LeanXmss LeanXmss.Verification LeanVM.Semantics
  LeanVM.Protocol.KeccakHash Native Native.Keccak NativeRustc.Keccak

/-! ## Bytes -/

/-- `(i as u128).to_le_bytes()`. -/
theorem u128Bytes_eq (i : Nat) (hi : i < 2 ^ 64) : u128Bytes i = le16 (BitVec.ofNat 128 i) := by
  have hlo : digestLo (BitVec.ofNat 128 i) = i.toUInt64 := by
    rw [digestLo, BitVec.toNat_ofNat, Nat.toUInt64_eq, Nat.mod_eq_of_lt (by omega)]
  have hhi : digestHi (BitVec.ofNat 128 i) = 0 := by
    rw [digestHi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt hi]
    rfl
  show _ = littleEndianBytes 16 (BitVec.ofNat 128 i)
  rw [littleEndianBytes_16, hlo, hhi]
  rfl

/-! ## The address and the tweakable hash -/

/-- **`address` is `addressBytes`** of the fields as numbers. -/
theorem address_eq (tw : Tweak) (ht : tw.t.toNat < 32) (hs : tw.step.toNat < 8)
    (hh : tw.hi.toNat < 2 ^ 24) :
    address tw = addressBytes (tweakFields tw.t.toNat tw.step.toNat tw.hi.toNat tw.lo.toNat) := by
  have hb : (BitVec.ofNat 3 tw.step.toNat ++ BitVec.ofNat 5 tw.t.toNat).toNat =
      tw.t.toNat + 32 * tw.step.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hbyte : tw.t ||| tw.step <<< 5 = UInt8.ofNat (tw.t.toNat + 32 * tw.step.toNat) := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_ofNat']
    simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), lor_eq_add (n := 5) (by omega) (Dvd.intro_left _ rfl)]
    omega
  have hhi : (u32Bytes tw.hi).take 3 = leBytes tw.hi.toNat 3 := by
    rw [u32Bytes, leBytes, leBytes, ← List.map_take, List.take_range]
    rfl
  have h1 : leBytes (tw.t.toNat + 32 * tw.step.toNat) 1 =
      [UInt8.ofNat (tw.t.toNat + 32 * tw.step.toNat)] := by
    simp [leBytes]
  simp only [addressBytes, tweakFields, littleEndianBytes_eq_leBytes, hb, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt tw.lo.toNat_lt, Nat.mod_eq_of_lt hh, address, hhi, hbyte, u32Bytes, h1]
  rfl

/-- **`th` is the statement's `Th`** on the parameter's bytes, at the address of the fields. -/
theorem th_eq (P : PublicParameter) (tw : Tweak) (fields : TweakFields) (payload : HashInput)
    (ha : address tw = addressBytes fields) :
    th (littleEndianBytes 16 P) tw payload =
      le16 (Id.run (LeanXmss.th (m := Id) keccakF1600 P fields payload)) := by
  rw [LeanXmss.th, Id.run_bind, Id.run_pure, truncate_keccakHash, le16_ofWords, th, hashBytes, ha,
    take16_digestBytes]
  rfl

/-- `th` at a tweak whose fields are the numbers `tag`, `step`, `hi`, `lo`. -/
theorem th_tweak (P : PublicParameter) (tw : Tweak) (payload : HashInput) {tag step hi lo : Nat}
    (ht : tw.t.toNat = tag) (htag : tag < 32) (hs : tw.step.toNat = step) (hstep : step < 8)
    (hh : tw.hi.toNat = hi) (hhi : hi < 2 ^ 24) (hl : tw.lo.toNat = lo) :
    th (littleEndianBytes 16 P) tw payload =
      le16 (Id.run (LeanXmss.th (m := Id) keccakF1600 P (tweakFields tag step hi lo) payload)) := by
  subst ht hs hh hl
  exact th_eq P tw _ payload (address_eq tw htag hstep hhi)

/-- **`th` through the `Hasher`**: new, updated with `P`, the address and the payload,
finalized, truncated. -/
theorem th_hasher (pp : List UInt8) (tw : Tweak) (payload : List UInt8) :
    th pp tw payload = (finalize (update (update (update new pp) (address tw)) payload)).take 16 := by
  rw [finalize_eq (holds_update (holds_update (holds_update holds_new pp) _) payload), th, hashBytes,
    List.nil_append]

/-- **`message_digest` through the `Hasher`**: new, updated with `P`, the address, the message
and the randomizer. -/
theorem messageDigest_hasher (pp : List UInt8) (e : UInt32) (randomizer message : List UInt8) :
    messageDigest pp e randomizer message =
      (finalize (update (update (update (update new pp) (address (tweak 12 0 e))) message)
        randomizer)).take 16 := by
  rw [finalize_eq (holds_update (holds_update (holds_update (holds_update holds_new pp) _) _) _),
    messageDigest, hashBytes, List.nil_append]

/-! ## WOTS+C -/

/-- **`chain` is the statement's chain walk.** -/
theorem chain_eq (P : PublicParameter) (key : LeafIndex) (i : ChainIndex) {e : UInt32}
    (he : e.toNat = key.val) (start : Nat) : ∀ steps, start + steps ≤ 3 → ∀ v : Digest,
      chain (littleEndianBytes 16 P) e i.val start steps (le16 v) =
        le16 (Id.run (chainWalk (m := Id) keccakF1600 P key i start steps v))
  | 0, _, _ => rfl
  | steps + 1, hs, v => by
    have ih := chain_eq P key i he start steps (by omega) v
    rw [chain, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, ← chain, ih]
    unfold chainWalk
    rw [walkChain, Id.run_bind, dite_eq_left (by unfold chainLength winternitzBits; omega)]
    have hi : i.val < 64 := i.isLt
    have hstep : (start + 1 * steps).toUInt8.toNat = start + steps := by
      rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    rw [u128Bytes_eq _ (by omega), th_tweak P _ _ (tag := 1) (hi := 0) rfl (by decide) hstep
      (by omega) rfl (by decide) he]
    rfl

/-- **`message_digest` is the statement's.** -/
theorem messageDigest_eq (P : PublicParameter) (key : LeafIndex) {e : UInt32} (he : e.toNat = key.val)
    (R : Randomizer) (message : Message) :
    messageDigest (littleEndianBytes 16 P) e (le16 R) message.bytes.toList =
      le16 (Id.run (Verification.messageDigest (m := Id) keccakF1600 P key message R)) := by
  rw [messageDigest, List.append_assoc _ message.bytes.toList, ← th,
    th_tweak P _ _ (tag := 12) (step := 0) (hi := 0) rfl (by decide) rfl (by decide) rfl (by decide)
      he]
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
theorem wotsLeaf_eq (P : PublicParameter) (key : LeafIndex) {e : UInt32} (he : e.toNat = key.val)
    (message : Message) (R : Randomizer) (values : ChainIndex → Digest) :
    wotsLeaf (littleEndianBytes 16 P) e message.bytes.toList (le16 R) (List.ofFn fun i ↦ le16 (values i)) =
      (Id.run (otsLeaf (m := Id) keccakF1600 P key message R values)).map le16 := by
  unfold wotsLeaf otsLeaf
  rw [messageDigest_eq P key he R message, Id.run_bind]
  generalize Id.run (Verification.messageDigest (m := Id) keccakF1600 P key message R) = D
  rw [codeword_eq]
  unfold Codeword.decode
  by_cases hc : Codeword.Valid D
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hends : chainEnds (littleEndianBytes 16 P) e (digits D.toNat)
        (List.ofFn fun i ↦ le16 (values i)) =
        List.ofFn fun i : ChainIndex ↦ le16 (Id.run (recoverChain (m := Id) keccakF1600 P key i
          (digestDigits D i) (values i))) := by
      apply List.ext_getElem
        (by simp only [chainEnds, List.length_map, List.length_range, List.length_ofFn]; rfl)
      intro i h1 h2
      have hi : i < 64 := by simpa [chainEnds] using h1
      simp only [chainEnds, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hv : (List.ofFn fun i ↦ le16 (values i)).getD i [] = le16 (values ⟨i, hi⟩) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi),
          Option.getD_some, List.getElem_ofFn]
      have hd3 : (digestDigits (n := chainCount) D ⟨i, hi⟩).val ≤ 3 :=
        Nat.le_of_lt_succ (digestDigits (n := chainCount) D ⟨i, hi⟩).isLt
      rw [hv, getD_digits D hi]
      exact chain_eq P key ⟨i, hi⟩ he _ _ (by omega) _
    rw [Option.map_some, hends, Id.run_bind, sequenceFin_id, Id.run_bind, Id.run_pure,
      Option.map_some]
    unfold leafHash wotsLeafHash
    rw [th_tweak P _ _ (tag := 2) (step := 0) (hi := 0) rfl (by decide) rfl (by decide) rfl
      (by decide) he, flatten_ofFn]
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
    (hnode : ∀ l < n, ∀ a b : Digest, nodeB (l + 1) (e >>> (l + 1)) (le16 a ++ le16 b) =
      le16 (Id.run (nodeS l (e / 2 ^ (l + 1)) (nodePayload a b)))) :
    pathFold (le16 leaf) e (List.ofFn fun j ↦ le16 (path j)) nodeB =
      le16 (Id.run (foldPath nodeS e (fun l ↦ if h : l < n then path ⟨l, h⟩ else 0) n leaf)) := by
  suffices key : ∀ j, j ≤ n →
      (List.range j).foldl (fun current z ↦
        nodeB (z + 1) (e >>> (z + 1))
          (if e >>> z &&& 1 = 0
            then current ++ (List.ofFn fun j ↦ le16 (path j)).getD z []
            else (List.ofFn fun j ↦ le16 (path j)).getD z [] ++ current)) (le16 leaf) =
      le16 (Id.run (foldPath nodeS e (fun l ↦ if h : l < n then path ⟨l, h⟩ else 0) j leaf)) by
    rw [pathFold, List.length_ofFn]
    exact key n le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      foldPath, Id.run_bind]
    have hjn : j < n := by omega
    have hsib : (List.ofFn fun j ↦ le16 (path j)).getD j [] = le16 (path ⟨j, hjn⟩) := by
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
    root (littleEndianBytes 16 P) e (List.ofFn fun j ↦ le16 (path j)) (le16 leaf) =
      le16 (Id.run (treeFold (m := Id) keccakF1600 P key path logLifetime leaf)) := by
  have hk : key.val < 2 ^ 32 := key.isLt
  rw [root, he]
  refine pathFold_eq _ _ _ _ _ fun l hl a b ↦ ?_
  have hl32 : l < 32 := hl
  have hj1 : (l + 1).toUInt32.toNat = l + 1 := by
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat']
    omega
  have hlo : (key.val >>> (l + 1)).toUInt32.toNat = key.val / 2 ^ (l + 1) := by
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
  rw [node, th_tweak P _ _ (tag := 3) (step := 0) rfl (by decide) rfl (by decide) hj1 (by omega) hlo]
  rfl

/-! ## Verification -/

/-- **`verify` is leanXMSS verification on the fields** when the parsed signature holds the bytes
of the statement signature's fields. -/
theorem verify_spec (pk : PublicKeyFields) (msg : Message) (sig : SignatureFields) (sigB : Signature)
    (hE : sigB.leafIndex.toNat = sig.leafIndex.val) (hR : sigB.randomizer = le16 sig.randomizer)
    (hC : sigB.chainValues = List.ofFn fun i ↦ le16 (sig.chainValues i))
    (hP : sigB.path = List.ofFn fun j ↦ le16 (sig.authenticationPath j)) :
    verify ⟨le16 pk.root, littleEndianBytes 16 pk.parameter⟩ msg.bytes.toList sigB =
      Native.XmssVerifier.verifyFieldsWithKeccak pk msg sig := by
  unfold verify Native.XmssVerifier.verifyFieldsWithKeccak Verification.verifyFields
  dsimp only
  rw [hR, hC, hP, wotsLeaf_eq pk.parameter sig.leafIndex hE msg sig.randomizer sig.chainValues,
    Id.run_bind]
  cases Id.run (otsLeaf (m := Id) keccakF1600 pk.parameter sig.leafIndex msg sig.randomizer
    sig.chainValues) with
  | none => rfl
  | some leaf =>
    dsimp only [Option.map_some]
    rw [root_eq pk.parameter sig.leafIndex hE, Id.run_bind, Id.run_pure, Bool.eq_iff_iff, beq_iff_eq,
      decide_eq_true_iff, le16_inj]

end NativeRustc.Xmss
