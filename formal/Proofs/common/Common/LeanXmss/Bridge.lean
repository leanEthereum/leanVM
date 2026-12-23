
module

public import Common.LeanXmss.Fields

/-!
# leanXMSS's statement verifier is its fields form

`LeanXmss.verify` of a key, a message and a signature is `LeanXmss.verifyWithKeccak`, the fields
form over Keccak-f[1600] (`verify_eq_verifyWithKeccak`): a field is the little-endian number of its
20 bytes (`valueBytesOf`, injective), the fields form's digits are FIPS 205's `base_2b` of the
digest (`digit_eq`), the chains, the leaf and the path's fold agree step by step (`chainWalk_eq`,
`leaf_eq`, `treeFold_eq`), and the fields decode the bytes the statement reads
(`pk_parameter`, `sig_chainValues`, ...).
-/

@[expose] public section

open HashSig LeanVM.Semantics

namespace LeanXmss.Bridge

-- The sizes unfold, so that `Fin 80`, `Fin 4` and `BitVec 160` unify with `ChainIndex`,
-- `WinternitzDigit` and `Digest`, the fields form's types for the statement's numbers.
set_option allowUnsafeReducibility true in
attribute [local reducible] HashSig.digestBits HashSig.winternitzBits HashSig.chainLength
  LeanXmss.chainCount LeanXmss.logLifetime LeanXmss.lifetime LeanXmss.targetSum

/-- The number whose little-endian bytes are `d`. -/
def ofLittleEndian (d : List UInt8) : Nat := d.foldr (fun b acc ↦ b.toNat + 256 * acc) 0

private theorem ofLittleEndian_byte (d : List UInt8) (j : Nat) :
    ofLittleEndian d / 2 ^ (8 * j) % 256 = (d.getD j 0).toNat := by
  induction d generalizing j with
  | nil => simp [ofLittleEndian]
  | cons x d ih =>
    have hx : x.toNat < 256 := x.toNat_lt
    cases j with
    | zero => simp only [ofLittleEndian, List.foldr_cons, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
        List.getD_cons_zero]; omega
    | succ j =>
      have : ofLittleEndian (x :: d) / 2 ^ (8 * (j + 1)) = ofLittleEndian d / 2 ^ (8 * j) := by
        rw [show 8 * (j + 1) = 8 + 8 * j by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        simp only [ofLittleEndian, List.foldr_cons]
        rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.add_mul_div_left _ _ (by native_decide),
          Nat.div_eq_of_lt hx, Nat.zero_add]
      rw [this, ih]; simp

/-- A digit of `b ≤ 8 - r` bits at bit `r` of byte `j`. -/
private theorem ofLittleEndian_digit (d : List UInt8) (j r b : Nat) (h : r + b ≤ 8) :
    ofLittleEndian d / 2 ^ (8 * j + r) % 2 ^ b = (d.getD j 0).toNat / 2 ^ r % 2 ^ b := by
  rw [← ofLittleEndian_byte, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize ofLittleEndian d / 2 ^ (8 * j) = M
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (M % 256), ← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

private theorem ofBigEndian_eq_ofLittleEndian (d : List UInt8) : ofBigEndian d = ofLittleEndian d.reverse := by
  rw [ofBigEndian, ofLittleEndian, List.foldr_reverse]
  congr 1; funext acc b; omega

private theorem be_digit (d : List UInt8) (k r b : Nat) (h : r + b ≤ 8) (hk : k < d.length) :
    ofBigEndian d / 2 ^ (8 * k + r) % 2 ^ b = (d.getD (d.length - 1 - k) 0).toNat / 2 ^ r % 2 ^ b := by
  rw [ofBigEndian_eq_ofLittleEndian, ofLittleEndian_digit _ _ _ _ h]
  congr 3
  simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hk]

/-! ## The 20-byte values -/

/-- A digest's 20 bytes, little-endian. -/
abbrev valueBytesOf (v : BitVec 160) : List UInt8 := HashSig.littleEndianBytes 20 v

private theorem littleEndianBytes_ofNat (k : Nat) (b : List UInt8) (hk : k ≤ b.length) :
    HashSig.littleEndianBytes k (BitVec.ofNat (8 * k) (ofLittleEndian b)) = b.take k := by
  apply List.ext_getElem (by simp [HashSig.littleEndianBytes]; omega)
  intro i h1 h2
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn, List.getElem_take]
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have hi : i < k := by simpa [HashSig.littleEndianBytes] using h1
  have hd : 2 ^ (8 * i) * 2 ^ 8 ∣ 2 ^ (8 * k) := by
    rw [← Nat.pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self,
    show (2 : Nat) ^ 8 = 256 from rfl, ofLittleEndian_byte]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < b.length by omega)]

private theorem valueBytesOf_ofLittleEndianBytes (b : List UInt8) (hb : b.length = 20) :
    valueBytesOf (HashSig.ofLittleEndianBytes 20 b) = b := by
  have := littleEndianBytes_ofNat 20 b (by omega)
  rw [List.take_of_length_le (by omega)] at this
  exact this

private theorem truncate_ofNat (N : Nat) :
    HashSig.truncateHash (BitVec.ofNat 256 N) = BitVec.ofNat 160 N := by
  apply BitVec.eq_of_toNat_eq
  simp only [HashSig.truncateHash, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_zero, HashSig.digestBits]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by native_decide))

private theorem keccakHash_eq (x : List UInt8) :
    Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 x) =
      BitVec.ofNat 256 (ofLittleEndian (keccak x)) := rfl

private theorem valueBytesOf_truncate_keccak (x : List UInt8) :
    valueBytesOf (HashSig.truncateHash (BitVec.ofNat 256 (ofLittleEndian (keccak x)))) = (keccak x).take 20 := by
  rw [truncate_ofNat]
  exact littleEndianBytes_ofNat 20 _ (by rw [length_keccak]; native_decide)

private theorem valueBytesOf_th (P : BitVec 160) (A x : List UInt8) :
    valueBytesOf (Id.run (LeanXmss.Fields.th (m := Id) keccakF1600 P A x)) = HashSig.th (valueBytesOf P) A x := by
  show valueBytesOf (HashSig.truncateHash (Id.run (HashSig.OverPermutation.keccakHash (m := Id)
    keccakF1600 (HashSig.hasherInput P A x)))) = _
  rw [keccakHash_eq, valueBytesOf_truncate_keccak]
  rfl

private theorem chainLength_eq : HashSig.chainLength = 4 := rfl

private theorem chainWalk_eq (P : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (i : LeanXmss.ChainIndex) (start : Nat) (v : HashSig.Digest) :
    ∀ steps, start + steps ≤ 3 →
      valueBytesOf (Id.run (LeanXmss.Fields.chainWalk (m := Id) keccakF1600 P key i start steps v)) =
        chain (valueBytesOf P) 0 0 key.val i.val (valueBytesOf v) start (start + steps)
  | 0, _ => by
    simp [LeanXmss.Fields.chainWalk, HashSig.OverPermutation.walkChain, chain]
  | steps + 1, h => by
    have ih := chainWalk_eq P key i start v steps (by omega)
    have hlt : start + steps < HashSig.chainLength - 1 := by rw [chainLength_eq]; omega
    simp only [LeanXmss.Fields.chainWalk, HashSig.OverPermutation.walkChain] at ih ⊢
    simp only [hlt, dite_true]
    show valueBytesOf (Id.run (LeanXmss.Fields.th (m := Id) keccakF1600 P _ _)) = _
    rw [valueBytesOf_th]
    simp only [valueBytesOf, Id.run] at ih
    rw [ih]
    simp only [chain, Nat.add_sub_cancel_left, List.range'_concat, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Nat.one_mul, LeanXmss.hashDomainAddress]

private theorem climb_snoc (node : Nat → Nat → List UInt8 → List UInt8) (v : List UInt8) (idx : Nat)
    (p : List (List UInt8)) (sib : List UInt8) :
    climb node v idx (p ++ [sib]) =
      node (p.length + 1) (idx / 2 ^ (p.length + 1))
        (if idx / 2 ^ p.length % 2 = 0 then climb node v idx p ++ sib
          else sib ++ climb node v idx p) := by
  simp only [climb, List.zipIdx_append, List.foldl_append, Nat.zero_add]
  rfl

private theorem treeFold_eq (P : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (path : Fin 32 → HashSig.Digest) (v : HashSig.Digest) :
    ∀ l, l ≤ 32 →
      valueBytesOf (Id.run (LeanXmss.Fields.treeFold (m := Id) keccakF1600 P key path l v)) =
        climb (treeNode (valueBytesOf P) 0 0) (valueBytesOf v) key.val
          ((List.ofFn fun j ↦ valueBytesOf (path j)).take l)
  | 0, _ => by simp [LeanXmss.Fields.treeFold, HashSig.OverPermutation.foldPath, climb]
  | l + 1, h => by
    have ih := treeFold_eq P key path v l (by omega)
    simp only [LeanXmss.Fields.treeFold, HashSig.OverPermutation.foldPath, valueBytesOf,
      Id.run] at ih ⊢
    rw [List.take_succ_eq_append_getElem (by simp; omega), climb_snoc, ← ih]
    simp only [List.length_take, List.length_ofFn, List.getElem_ofFn,
      show min l 32 = l by omega, show l < LeanXmss.logLifetime by
        simp [LeanXmss.logLifetime]; omega, dite_true]
    show valueBytesOf (Id.run (LeanXmss.Fields.th (m := Id) keccakF1600 P _ _)) = _
    rw [valueBytesOf_th]
    simp only [LeanXmss.hashDomainAddress, treeNode, HashSig.OverPermutation.nodePayload,
      Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    by_cases hb : key.val / 2 ^ l % 2 = 0
    · simp [hb]
    · have : key.val / 2 ^ l % 2 = 1 := by omega
      simp [this]

private theorem mod_two_pow_div_mod (N m a b : Nat) (h : a + b ≤ m) :
    N % 2 ^ m / 2 ^ a % 2 ^ b = N / 2 ^ a % 2 ^ b := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self N, ← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

private theorem digit_eq (d : List UInt8) (hd : d.length = 32) (i : Nat) (hi : i < 80) :
    (HashSig.digestDigits (n := 80) (BitVec.ofNat 160 (ofLittleEndian d)) ⟨i, hi⟩).val =
      ofBigEndian d / 2 ^ (8 * d.length - 2 * (i + 1)) % 2 ^ 2 := by
  show (BitVec.extractLsb' (8 * (i / 4) + 6 - 2 * (i % 4)) 2 (BitVec.ofNat 160 (ofLittleEndian d))).toNat = _
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hr : 6 - 2 * (i % 4) + 2 ≤ 8 := by omega
  rw [mod_two_pow_div_mod _ _ _ _ (by omega),
    show 8 * (i / 4) + 6 - 2 * (i % 4) = 8 * (i / 4) + (6 - 2 * (i % 4)) by omega,
    ofLittleEndian_digit _ _ _ _ hr, hd, show 8 * 32 - 2 * (i + 1) = 8 * (31 - i / 4) + (6 - 2 * (i % 4)) by omega,
    be_digit _ _ _ _ hr (by omega), hd, show 32 - 1 - (31 - i / 4) = i / 4 by omega]

private theorem valueBytesOf_byte (a : HashSig.Digest) (j : Nat) (hj : j < 20) :
    ((valueBytesOf a)[j]'(by simp [HashSig.littleEndianBytes, hj])).toNat = a.toNat / 2 ^ (8 * j) % 2 ^ 8 := by
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn, UInt8.toNat_ofBitVec,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem valueBytesOf_inj {a b : HashSig.Digest} (h : valueBytesOf a = valueBytesOf b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro n
  have ha : a.toNat < 2 ^ 160 := a.isLt
  have hb : b.toNat < 2 ^ 160 := b.isLt
  by_cases hn : n < 160
  · have hj : n / 8 < 20 := by omega
    have e := congrArg UInt8.toNat (List.getElem_of_eq h (by simp [HashSig.littleEndianBytes, hj] :
      n / 8 < (valueBytesOf a).length))
    rw [valueBytesOf_byte _ _ hj, valueBytesOf_byte _ _ hj] at e
    have key (x : Nat) : x.testBit n = (x / 2 ^ (8 * (n / 8)) % 2 ^ 8).testBit (n % 8) := by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      simp only [show n % 8 < 8 by omega, decide_true, Bool.true_and]
      congr 1; omega
    rw [key, key b.toNat, e]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by native_decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by native_decide) (by omega)))]

private theorem ofLittleEndian_lt (d : List UInt8) : ofLittleEndian d < 256 ^ d.length := by
  induction d with
  | nil => simp [ofLittleEndian]
  | cons x d ih =>
    have hx : x.toNat < 256 := x.toNat_lt
    simp only [ofLittleEndian, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    omega

private theorem sequenceFin_id {α : Type} : ∀ {n : Nat} (f : Fin n → Id α),
    HashSig.OverPermutation.sequenceFin f = f
  | 0, f => funext fun i => i.elim0
  | n + 1, f => by
      have ih := sequenceFin_id (fun i : Fin n => f i.succ)
      show (do
        let head ← f 0
        let tail ← HashSig.OverPermutation.sequenceFin fun index : Fin n => f index.succ
        return fun i => if h : i.val = 0 then head else tail ⟨i.val - 1, by omega⟩ : Id _) = f
      rw [ih]
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      show (if h : (Fin.succ j).val = 0 then f 0 else
        f (Fin.succ ⟨(Fin.succ j).val - 1, by omega⟩)) = f j.succ
      simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte]
      rfl

/-- The fields form's digest input is the statement's, on the fields' bytes. -/
theorem digestInput_eq (R : HashSig.Randomizer) (P : HashSig.PublicParameter) (root : HashSig.Digest)
    (m : Vector UInt8 40)
    (key : LeanXmss.LeafIndex) :
    LeanXmss.digestInputFields R P root ⟨m⟩ key =
      LeanXmss.digestInput (valueBytesOf R) (valueBytesOf P) (valueBytesOf root) ⟨m⟩ key.val := by
  simp only [LeanXmss.digestInputFields, LeanXmss.digestInput, LeanXmss.framedMessage, frame,
    List.append_assoc]

/-- The fields form's message digest is the little-endian number of the statement's Keccak-256 digest. -/
theorem messageDigest_xmss (P : HashSig.PublicParameter) (root : HashSig.Digest)
    (key : LeanXmss.LeafIndex) (m : Vector UInt8 40) (R : HashSig.Randomizer) :
    Id.run (LeanXmss.Fields.messageDigest (m := Id) keccakF1600 P root key ⟨m⟩ R) =
      BitVec.ofNat 160 (ofLittleEndian (keccak (LeanXmss.digestInput (valueBytesOf R) (valueBytesOf P)
        (valueBytesOf root) ⟨m⟩ key.val))) := by
  show HashSig.truncateHash (Id.run (HashSig.OverPermutation.keccakHash (m := Id)
    keccakF1600 (LeanXmss.digestInputFields R P root ⟨m⟩ key))) = _
  rw [keccakHash_eq, truncate_ofNat, digestInput_eq]

/-- The digits of a 32-byte digest's number are FIPS 205's `base_2b` of its bytes. -/
theorem digits_list (d : List UInt8) (hd : d.length = 32) :
    (List.ofFn fun i : Fin 80 ↦ (HashSig.digestDigits (n := 80) (BitVec.ofNat 160 (ofLittleEndian d)) i).val) =
      base2b d 2 80 := by
  apply List.ext_getElem (by simp [base2b])
  intro i h1 h2
  simp only [List.getElem_ofFn, base2b, List.getElem_map, List.getElem_range]
  exact digit_eq d hd i (by simpa using h1)

section Fields

variable (pk : Vector UInt8 40) (sig : Vector UInt8 2264)

/-- The key's parameter field has the statement's parameter bytes. -/
theorem pk_parameter :
    valueBytesOf (LeanXmss.PublicKey.fields ⟨pk⟩).parameter = LeanXmss.PublicKey.parameter ⟨pk⟩ :=
  valueBytesOf_ofLittleEndianBytes _ (by simp)

/-- The key's root field has the statement's root bytes. -/
theorem pk_root : valueBytesOf (LeanXmss.PublicKey.fields ⟨pk⟩).root = LeanXmss.PublicKey.root ⟨pk⟩ :=
  valueBytesOf_ofLittleEndianBytes _ (by simp)

/-- The signature's randomizer field has the statement's randomizer bytes. -/
theorem sig_randomizer :
    valueBytesOf (LeanXmss.Signature.fields ⟨sig⟩).randomizer = LeanXmss.Signature.randomizer ⟨sig⟩ := by
  obtain ⟨⟨l⟩, hl⟩ := sig
  have hs : l.length = 2264 := by simpa using hl
  simp only [LeanXmss.Signature.fields, LeanXmss.Signature.randomizer, Vector.toList]
  exact valueBytesOf_ofLittleEndianBytes _ (by simp only [List.length_take, List.length_drop, hs]; rfl)

/-- The signature's leaf index field is the statement's leaf index. -/
theorem sig_leafIndex :
    (LeanXmss.Signature.fields ⟨sig⟩).leafIndex.val = LeanXmss.Signature.leafIndex ⟨sig⟩ := by
  simp only [LeanXmss.Signature.fields, LeanXmss.Signature.leafIndex, ofBigEndian_eq_ofLittleEndian,
    HashSig.ofLittleEndianBytes, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := ofLittleEndian_lt (sig.toList.take 4).reverse
  simp only [List.length_reverse, List.length_take, Vector.length_toList] at this
  exact this

/-- The signature's chain value `i` has the statement's chain value `i`'s bytes. -/
theorem sig_chainValues (i : Fin 80) :
    valueBytesOf ((LeanXmss.Signature.fields ⟨sig⟩).chainValues i) =
      (LeanXmss.Signature.chainValues ⟨sig⟩)[i.val]'(by simp [LeanXmss.Signature.chainValues, chunks,
        LeanXmss.chainCount]) := by
  obtain ⟨⟨l⟩, hl⟩ := sig
  have hs : l.length = 2264 := by simpa using hl
  have hi := i.isLt
  simp only [LeanXmss.Signature.fields, HashSig.digestsOfPayload, Vector.toList,
    LeanXmss.Signature.chainValues, chunks, List.getElem_map, List.getElem_range]
  rw [valueBytesOf_ofLittleEndianBytes _
    (by simp only [List.length_take, List.length_drop, hs, LeanXmss.chainCount]; omega)]
  simp only [List.drop_take, List.take_take, List.drop_drop, valueBytes, LeanXmss.chainCount]
  congr 1; omega

/-- The signature's path fields have the statement's path bytes. -/
theorem sig_path :
    (List.ofFn fun j ↦ valueBytesOf ((LeanXmss.Signature.fields ⟨sig⟩).authenticationPath j)) =
      LeanXmss.Signature.path ⟨sig⟩ := by
  obtain ⟨⟨l⟩, hl⟩ := sig
  have hs : l.length = 2264 := by simpa using hl
  apply List.ext_getElem (by simp [LeanXmss.Signature.path, chunks, LeanXmss.logLifetime,
    LeanXmss.logLifetime])
  intro j h1 h2
  have hj : j < 32 := by simpa [LeanXmss.logLifetime] using h1
  simp only [List.getElem_ofFn, LeanXmss.Signature.fields, HashSig.digestsOfPayload,
    Vector.toList, LeanXmss.Signature.path, chunks, List.getElem_map, List.getElem_range]
  rw [valueBytesOf_ofLittleEndianBytes _
    (by simp only [List.length_take, List.length_drop, hs, LeanXmss.chainCount]; omega)]
  simp only [List.drop_drop, valueBytes, LeanXmss.chainCount, LeanXmss.chainCount]

end Fields

private theorem decide_eq_valueBytesOf (a b : HashSig.Digest) :
    decide (a = b) = (valueBytesOf a == valueBytesOf b) := by
  by_cases h : a = b
  · simp [h]
  · have : valueBytesOf a ≠ valueBytesOf b := fun e ↦ h (valueBytesOf_inj e)
    simp [h, this]

/-- The chain ends a signature's values reach under the digits, as bytes, are the fields form's
recovered chains' bytes. -/
theorem ends_eq (P : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (digits : LeanXmss.ChainIndex → HashSig.WinternitzDigit)
    (values : LeanXmss.ChainIndex → HashSig.Digest) (x : List Nat) (vals : List (List UInt8))
    (hv : vals.length = 80) (hx : ∀ i : LeanXmss.ChainIndex, x.getD i 0 = (digits i).val)
    (hvals : ∀ i : LeanXmss.ChainIndex, vals[i.val]'(by rw [hv]; exact i.isLt) = valueBytesOf (values i)) :
    (vals.zipIdx.map fun v ↦ HashSig.chain (valueBytesOf P) 0 0 key.val v.2 v.1 (x.getD v.2 0)
      (LeanXmss.chainLength - 1)).flatten =
      (List.ofFn fun i ↦ valueBytesOf (Id.run (LeanXmss.Fields.recoverChain (m := Id) keccakF1600 P key
        i (digits i) (values i)))).flatten := by
  congr 1
  apply List.ext_getElem (by rw [List.length_map, List.length_ofFn, List.length_zipIdx, hv])
  intro i h1 h2
  have hi : i < 80 := by rw [List.length_ofFn] at h2; exact h2
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_zipIdx, Nat.zero_add]
  rw [hx ⟨i, hi⟩, hvals ⟨i, hi⟩]
  have hd : (digits ⟨i, hi⟩).val < 4 := (digits ⟨i, hi⟩).isLt
  have h4 : LeanXmss.chainLength = 4 := rfl
  have := chainWalk_eq P key ⟨i, hi⟩ (digits ⟨i, hi⟩).val (values ⟨i, hi⟩) (3 - (digits ⟨i, hi⟩).val)
    (by omega)
  rw [show (digits ⟨i, hi⟩).val + (3 - (digits ⟨i, hi⟩).val) = LeanXmss.chainLength - 1 by
    omega] at this
  exact this.symm

private theorem leaf_eq (P : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (digits : Fin 80 → Fin 4) (values : Fin 80 → HashSig.Digest) (x : List Nat)
    (vals : List (List UInt8)) (hv : vals.length = 80)
    (hx : ∀ i : Fin 80, x.getD i 0 = (digits i).val)
    (hvals : ∀ i : Fin 80, vals[i.val]'(by omega) = valueBytesOf (values i)) :
    valueBytesOf (Id.run (LeanXmss.Fields.leafHash (m := Id) keccakF1600 P key
      (fun i ↦ Id.run (LeanXmss.Fields.recoverChain (m := Id) keccakF1600 P key i
        (digits i) (values i))))) =
      wotsLeaf (valueBytesOf P) 0 0 key.val 4 x vals := by
  show valueBytesOf (Id.run (LeanXmss.Fields.th (m := Id) keccakF1600 P _ _)) = _
  rw [valueBytesOf_th]
  simp only [wotsLeaf, LeanXmss.hashDomainAddress, HashSig.digestsPayload, List.flatMap_def,
    List.map_ofFn]
  congr 1
  exact (ends_eq P key digits values x vals hv hx hvals).symm

private theorem digitSum_eq (d : List UInt8) (hd : d.length = 32) :
    HashSig.digitSum (HashSig.digestDigits (BitVec.ofNat 160 (ofLittleEndian d)) : LeanXmss.Encoding) =
      (base2b d 2 80).sum := by
  rw [HashSig.digitSum]
  exact congrArg List.sum (digits_list d hd)

/-- Digit `i` of FIPS 205's `base_2b` is the fields form's digit `i`. -/
theorem digestDigits_getD (d : List UInt8) (hd : d.length = 32) (i : LeanXmss.ChainIndex) :
    (base2b d 2 80).getD i 0 =
      ((HashSig.digestDigits (BitVec.ofNat 160 (ofLittleEndian d)) : LeanXmss.Encoding) i).val := by
  rw [← digits_list d hd, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have hi : i.val < 80 := i.isLt
  simp only [hi, dite_true, Option.getD_some]

private theorem xmss_verify_eq (pk m : Vector UInt8 40) (sig : Vector UInt8 2264) :
    LeanXmss.verify ⟨pk⟩ ⟨m⟩ ⟨sig⟩ = LeanXmss.verifyWithKeccak ⟨pk⟩ ⟨m⟩ ⟨sig⟩ := by
  generalize hF : LeanXmss.PublicKey.fields ⟨pk⟩ = F
  generalize hS : LeanXmss.Signature.fields ⟨sig⟩ = S
  have closed : LeanXmss.verifyWithKeccak ⟨pk⟩ ⟨m⟩ ⟨sig⟩ =
      match LeanXmss.Codeword.decode (Id.run (LeanXmss.Fields.messageDigest (m := Id)
          keccakF1600 F.parameter F.root S.leafIndex ⟨m⟩ S.randomizer)) with
      | none => false
      | some e => decide (Id.run (LeanXmss.Fields.treeFold (m := Id) keccakF1600
          F.parameter S.leafIndex S.authenticationPath 32
          (Id.run (LeanXmss.Fields.leafHash (m := Id) keccakF1600 F.parameter S.leafIndex
            (fun i ↦ Id.run (LeanXmss.Fields.recoverChain (m := Id) keccakF1600 F.parameter
              S.leafIndex i (e i) (S.chainValues i)))))) = F.root) := by
    rw [← hF, ← hS]
    show Id.run (LeanXmss.Fields.verifyFields (m := Id) keccakF1600 _ _ _) = _
    unfold LeanXmss.Fields.verifyFields LeanXmss.Fields.otsLeaf
    simp only [Id.run_bind]
    generalize Id.run (LeanXmss.Fields.messageDigest (m := Id) keccakF1600 _ _ _ _ _) = D
    cases hd : LeanXmss.Codeword.decode D with
    | none => rfl
    | some e => simp only [Id.run_bind, sequenceFin_id]; rfl
  rw [closed, messageDigest_xmss]
  have hP := pk_parameter pk
  have hR := pk_root pk
  have hρ := sig_randomizer sig
  have he := sig_leafIndex sig
  have hc := sig_chainValues sig
  have hp := sig_path sig
  rw [hF] at hP hR
  rw [hS] at hρ he hc hp
  simp only [LeanXmss.verify, ← hP, ← hR, ← hρ, ← he]
  generalize hd : keccak _ = d
  have hdl : d.length = 32 := hd ▸ length_keccak _
  simp only [LeanXmss.Codeword.decode, LeanXmss.Codeword.Valid]
  rw [digitSum_eq d hdl]
  simp only [show LeanXmss.chainCount = 80 from rfl, show LeanXmss.targetSum = 160 from rfl,
    show LeanXmss.chainLength = 4 from rfl]
  by_cases hv : (base2b d 2 80).sum = 160
  · simp only [hv, ne_eq, not_true_eq_false, ite_false, ite_true]
    rw [decide_eq_valueBytesOf, treeFold_eq _ _ _ _ _ (Nat.le_refl 32),
      List.take_of_length_le (by simp), hp, hR,
      leaf_eq F.parameter S.leafIndex _ S.chainValues (base2b d 2 80) _
        (by simp [LeanXmss.Signature.chainValues, chunks, LeanXmss.chainCount])
        (digestDigits_getD d hdl) (fun i ↦ (hc i).symm)]
  · simp only [hv, ne_eq, not_false_eq_true, ite_false, ite_true]

end LeanXmss.Bridge

/-- **The statement's leanXMSS verifier is the fields form** over Keccak-f[1600]. -/
theorem LeanXmss.verify_eq_verifyWithKeccak (publicKey : LeanXmss.PublicKey)
    (message : HashSig.Message) (signature : LeanXmss.Signature) :
    LeanXmss.verify publicKey message signature =
      LeanXmss.verifyWithKeccak publicKey message signature := by
  obtain ⟨pk⟩ := publicKey
  obtain ⟨m⟩ := message
  obtain ⟨sig⟩ := signature
  exact LeanXmss.Bridge.xmss_verify_eq pk m sig
