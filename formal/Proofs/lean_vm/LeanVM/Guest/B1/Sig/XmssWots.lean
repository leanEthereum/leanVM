/-
  LeanVM.Guest.B1.Sig.XmssWots

  leanXMSS's verification as the guest orders its checks, in bytes: the digest, each chain's walk
  from the signature's value at its digit, the leaf, and the path's nodes.
-/

module

public import LeanVM.Guest.B1.Sig.XmssVerify
public import LeanVM.Guest.B1.Sig.Codeword
public import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.B1.Sig.Bytes
import Common.Codec
import Common.LeanXmss.Codec

/-!
# leanXMSS verification in the guest's order

Every hash of the verifier is the first 20 bytes of Keccak-256 of a message shorter than a block
(`kstep pre x`, over the prefix `pre = P ‖ address`: a chain step, a node) or of the one-time key's
80 values (`kHash`: the message digest, the leaf). `xmss_verify_iff_rows` (on a key and the fields' signature) and `xmss_verify_iff_bytes` (on the
key's and the signature's bytes) say `verifyWithKeccak` holds exactly when

* the digest `D` is the first 20 bytes of Keccak-256 of the 124-byte digest input
  (`xDigestBytes`) and its bytes' digit sums add to the target `160`;
* chain `i` walks the steps from its digit `xDigit D i` (digit `i mod 4`, most significant first,
  of byte `i / 4`) to the top, from the signature's value `i`, over the prefixes
  `P ‖ address 0 0 0 e i j` (`xEnd`), `e` the signature's leaf index;
* the leaf is `kHash` of `P ‖ address 0 0 1 e` and the 80 chain ends (`xLeaf`);
* node `z` over node `z - 1` and the sibling `z - 1` ordered by bit `z - 1` of `e`, under the
  prefix `P ‖ address 0 0 2 0 z (e / 2^z)`, reaches the root at `z = 32` (`xTreeNode`).

`xmss_verify_of_bytes` is what the guest's rows give: values `D`, `ends`, `nodes` satisfying the
per-hash equalities. The bytes are the key's root and `P` (`pk.bytes` from `0` and from `20`), the
leaf index (`sig.bytes` from `0`, 4 bytes), the randomizer, the chain values and the siblings
(`sig.bytes` from `4`, `24 + 20 i` and `1624 + 20 z`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Semantics HashSig HashSig.OverPermutation LeanXmss LeanXmss.Fields
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Prefixes, digits and the hashes in bytes -/

/-- The prefix of chain `i`'s step leaving position `j` of the key at leaf index `e`: `P ‖ A`. -/
def xChainPre (Pb : List UInt8) (e i j : Nat) : List UInt8 := Pb ++ address 0 0 0 e i j

/-- The prefix of the one-time key's leaf hash. -/
def xLeafPre (Pb : List UInt8) (e : Nat) : List UInt8 := Pb ++ address 0 0 1 e

/-- The prefix of tree node `z`, the hash over node `z - 1` and its sibling. -/
def xNodePre (Pb : List UInt8) (e z : Nat) : List UInt8 := Pb ++ address 0 0 2 0 z (e / 2 ^ z)

/-- Chain `i`'s digit: digit `i mod 4`, most significant first, of byte `i / 4` of `D`. -/
def xDigit (D : List UInt8) (i : Nat) : Nat := byteDigit (D.getD (i / 4) 0).toNat (i % 4)

/-- The digest's input in bytes: `R ‖ P ‖ root ‖ M' ‖ BE_32(e)`. -/
def xDigestInput (R Pb root : List UInt8) (msg : Message) (e : Nat) : List UInt8 :=
  R ++ Pb ++ root ++ framedMessage msg ++ bigEndian 4 e

/-- The digest `D`: the first 20 bytes of Keccak-256 of its input. -/
def xDigestBytes (R Pb root : List UInt8) (msg : Message) (e : Nat) : List UInt8 :=
  kHash (xDigestInput R Pb root msg e)

/-- Chain `i`'s end: the walk from the signature's value `val i` at the digest's digit to the
chain's last position. -/
def xEnd (Pb : List UInt8) (e : Nat) (D : List UInt8) (val : Fin chainCount → List UInt8)
    (i : Fin chainCount) : List UInt8 :=
  kWalk (xChainPre Pb e i.val) (xDigit D i.val) (3 - xDigit D i.val) (val i)

/-- The one-time key's leaf: `kHash` of its prefix and the chain ends. -/
def xLeaf (Pb : List UInt8) (e : Nat) (ends : Fin chainCount → List UInt8) : List UInt8 :=
  kHash (xLeafPre Pb e ++ (List.ofFn ends).flatten)

/-- The path's nodes from node `0 = leaf`: node `z + 1` hashes node `z` and the sibling `sib z`,
the sibling first at bit `z` of `e`. -/
def xTreeNode (Pb : List UInt8) (e : Nat) (sib : Nat → List UInt8) (leaf : List UInt8) :
    Nat → List UInt8
  | 0 => leaf
  | z + 1 =>
      kstep (xNodePre Pb e (z + 1))
        (if e.testBit z then sib z ++ xTreeNode Pb e sib leaf z else xTreeNode Pb e sib leaf z ++ sib z)

/-- **The check in the guest's order, in bytes**: the digest's digit sum is the target and the
path from the leaf of the recovered chain ends reaches the root. `val i` is the signature's value
of chain `i`, `sib z` its sibling at level `z`. -/
def XmssRowsCheck (R Pb root : List UInt8) (msg : Message) (e : Nat)
    (val : Fin chainCount → List UInt8) (sib : Nat → List UInt8) : Prop :=
  let D := xDigestBytes R Pb root msg e
  ∑ g ∈ Finset.range 20, digitSum4 (D.getD g 0).toNat = targetSum ∧
    xTreeNode Pb e sib (xLeaf Pb e (xEnd Pb e D val)) logLifetime = root

/-- The truncated hash of the scheme's `Th` is `kHash` of `P ‖ A ‖ x`. -/
theorem kHash_th (P : PublicParameter) (A x : List UInt8) :
    littleEndianBytes 20 (Id.run (th (m := Id) keccakF1600 P A x)) =
      kHash (littleEndianBytes 20 P ++ A ++ x) := by
  show littleEndianBytes 20 (truncateHash (Id.run (keccakHash (m := Id) keccakF1600
    (hasherInput P A x)))) = _
  rw [le20_keccakHash]
  rfl

/-- **leanXMSS's `Th` is a step** over the prefix `P ‖ A`. -/
theorem kstep_th {pre : List UInt8} (P : PublicParameter) (A x : List UInt8)
    (hpre : pre = littleEndianBytes 20 P ++ A) (h : (pre ++ x).length < 136) :
    kstep pre x = littleEndianBytes 20 (Id.run (th (m := Id) keccakF1600 P A x)) := by
  rw [kstep_eq_kHash h, hpre, kHash_th]

/-- **A chain's walk, as the scheme's**: over prefixes that are `P` and chain `i`'s step addresses,
`kWalk` from step `d` is the scheme's `chainWalk` on the value's bytes. -/
theorem kWalk_chain {pre : Nat → List UInt8} {P : PublicParameter} {key : LeafIndex}
    {i : ChainIndex}
    (hpre : ∀ j < 3, pre j = littleEndianBytes 20 P ++ address 0 0 0 key.val i.val j) (d : Nat) :
    ∀ n, d + n ≤ 3 → ∀ x : Digest,
      kWalk pre d n (littleEndianBytes 20 x) =
        littleEndianBytes 20 (Id.run (chainWalk (m := Id) keccakF1600 P key i d n x))
  | 0, _, x => rfl
  | n + 1, hn, x => by
    have hs := chainWalk_succ P key i d n x (Nat.lt_of_lt_of_le (show d + n < 3 by omega) (by decide))
    have hl : (pre (d + n) ++ littleEndianBytes 20
        (Id.run (chainWalk (m := Id) keccakF1600 P key i d n x))).length < 136 := by
      rw [hpre (d + n) (by omega)]
      simp [littleEndianBytes, address, bigEndian]
    rw [kWalk_succ, kWalk_chain hpre d n (by omega) x, kstep_th P _ _ (hpre (d + n) (by omega)) hl]
    exact congrArg (littleEndianBytes 20) hs.symm

/-- **A chain recovered from a digit**, as the scheme's `recoverChain`. -/
theorem xEnd_recover (P : PublicParameter) (e : LeafIndex) (i : ChainIndex)
    (digit : WinternitzDigit) (x : Digest) :
    kWalk (xChainPre (littleEndianBytes 20 P) e.val i.val) digit.val (3 - digit.val)
        (littleEndianBytes 20 x) =
      littleEndianBytes 20 (Id.run (recoverChain (m := Id) keccakF1600 P e i digit x)) := by
  have hd := digit.isLt
  have h4 : LeanXmss.chainLength = 4 := rfl
  have h4' : HashSig.chainLength = 4 := rfl
  refine (kWalk_chain (pre := xChainPre (littleEndianBytes 20 P) e.val i.val) (key := e) (i := i)
    (fun j _ => rfl) digit.val (3 - digit.val) (by omega) x).trans ?_
  have : LeanXmss.chainLength - 1 - digit.val = 3 - digit.val := by omega
  simp only [recoverChain, this]

/-! ## The path -/

/-- **The path's nodes are the scheme's fold**: node `z` of `xTreeNode` over the leaf's and the
siblings' bytes is the bytes of `treeFold` to level `z`. -/
theorem xTreeNode_treeFold (P : PublicParameter) (e : LeafIndex) (path : Fin logLifetime → Digest)
    (leaf : Digest) :
    ∀ z ≤ logLifetime,
      xTreeNode (littleEndianBytes 20 P) e.val
          (fun z => littleEndianBytes 20 (if h : z < logLifetime then path ⟨z, h⟩ else 0))
          (littleEndianBytes 20 leaf) z =
        littleEndianBytes 20 (Id.run (treeFold (m := Id) keccakF1600 P e path z leaf))
  | 0, _ => rfl
  | z + 1, hz => by
    have hz' : z < logLifetime := hz
    have ih := xTreeNode_treeFold P e path leaf z (by omega)
    have h1 := treeFold_succ P e path hz' leaf
    erw [h1]
    rw [xTreeNode]
    have hl : ∀ x : List UInt8, x.length = 40 →
        (xNodePre (littleEndianBytes 20 P) e.val (z + 1) ++ x).length < 136 := fun x hx => by
      simp [xNodePre, littleEndianBytes, address, bigEndian, hx]
    have hlen : ∀ a b : Digest, (nodePayload a b).length = 40 := fun a b => by
      simp [nodePayload, littleEndianBytes]
    have hk := kstep_th (pre := xNodePre (littleEndianBytes 20 P) e.val (z + 1)) P
      (hashDomainAddress (.node (z + 1) (e.val / 2 ^ (z + 1))))
      (if e.val.testBit z then
        nodePayload (path ⟨z, hz'⟩) (Id.run (treeFold (m := Id) keccakF1600 P e path z leaf))
      else nodePayload (Id.run (treeFold (m := Id) keccakF1600 P e path z leaf)) (path ⟨z, hz'⟩))
      rfl (hl _ (by split_ifs <;> exact hlen _ _))
    refine Eq.trans (congrArg (kstep _) ?_) hk
    rw [ih]
    split_ifs
    · simp [nodePayload, hz']; rfl
    · simp [nodePayload, hz']; rfl

/-! ## The digest -/

/-- **The digest's bytes**: the first 20 bytes of Keccak-256 of the digest input. -/
theorem xmssDigest_bytes (P : PublicParameter) (root : Digest) (e : LeafIndex) (σ : SignatureFields)
    (msg : Message) :
    littleEndianBytes 20 (xmssDigest P root e σ msg) =
      xDigestBytes (littleEndianBytes 20 σ.randomizer) (littleEndianBytes 20 P)
        (littleEndianBytes 20 root) msg e.val := by
  show littleEndianBytes 20 (truncateHash (Id.run (keccakHash (m := Id) keccakF1600
    (digestInputFields σ.randomizer P root msg e)))) = _
  rw [le20_keccakHash]
  rfl

/-- **A chain's digit**, as the scheme's `digestDigits` and the guest's byte dispatch have it. -/
theorem digestDigits_xDigit (D : Digest) (i : ChainIndex) :
    (digestDigits D i).val = xDigit (littleEndianBytes 20 D) i.val := by
  have h := digestDigits_val D i.isLt
  rw [xDigit, le20_byte D (show i.val / 4 < 20 by have := i.isLt; simp only [chainCount] at this; omega)]
  exact h

/-- **The digest is a codeword** exactly when its bytes' digit sums add to the target. -/
theorem codeword_iff_bytes (D : Digest) :
    Codeword.Valid D ↔
      ∑ g ∈ Finset.range 20, digitSum4 ((littleEndianBytes 20 D).getD g 0).toNat = targetSum := by
  rw [Codeword.Valid, digitSum_bytes']

/-! ## The scheme's verification in the guest's order -/

theorem digestsPayload_flatten {n : Nat} (digests : Fin n → Digest) :
    digestsPayload digests = (List.ofFn fun i => littleEndianBytes 20 (digests i)).flatten :=
  congrArg List.flatten List.map_ofFn

/-- **leanXMSS verification of fields, in the guest's order.** -/
theorem xmss_verify_iff_rows (pk : PublicKey) (msg : Message) (σ : SignatureFields) :
    verifyWithKeccak pk msg σ.toSignature = true ↔
      XmssRowsCheck (littleEndianBytes 20 σ.randomizer) (littleEndianBytes 20 pk.fields.parameter)
        (littleEndianBytes 20 pk.fields.root) msg σ.leafIndex.val
        (fun i => littleEndianBytes 20 (σ.chainValues i))
        (fun z => littleEndianBytes 20 (if h : z < logLifetime then σ.authenticationPath ⟨z, h⟩ else 0)) := by
  rw [xmss_verify_fields_iff, codeword_iff_bytes]
  set e := σ.leafIndex with he
  set P := pk.fields.parameter
  set D := xmssDigest P pk.fields.root e σ msg with hD
  have hDb := xmssDigest_bytes P pk.fields.root e σ msg
  have hends : (xEnd (littleEndianBytes 20 P) e.val (littleEndianBytes 20 D)
      (fun i => littleEndianBytes 20 (σ.chainValues i))) =
      fun i => littleEndianBytes 20 (xmssTip P e σ D i) := by
    funext i
    rw [xEnd, ← digestDigits_xDigit D i]
    exact xEnd_recover P e i (digestDigits D i) (σ.chainValues i)
  have hleaf : xLeaf (littleEndianBytes 20 P) e.val
      (fun i => littleEndianBytes 20 (xmssTip P e σ D i)) = littleEndianBytes 20 (xmssLeaf P e σ D) := by
    have h := kHash_th P (hashDomainAddress (.leaf e)) (digestsPayload (xmssTip P e σ D))
    refine Eq.trans ?_ h.symm
    rw [xLeaf, xLeafPre, ← digestsPayload_flatten]
    rfl
  have hroot : xTreeNode (littleEndianBytes 20 P) e.val
      (fun z => littleEndianBytes 20 (if h : z < logLifetime then σ.authenticationPath ⟨z, h⟩ else 0))
      (littleEndianBytes 20 (xmssLeaf P e σ D)) logLifetime =
        littleEndianBytes 20 (xmssRoot P e σ D) :=
    xTreeNode_treeFold P e σ.authenticationPath (xmssLeaf P e σ D) logLifetime le_rfl
  have hinj : ∀ a b : Digest, littleEndianBytes 20 a = littleEndianBytes 20 b ↔ a = b := fun a b =>
    ⟨fun h => by
      have := congrArg (ofLittleEndianBytes 20) h
      rwa [ofLittleEndianBytes_littleEndianBytes_digest,
        ofLittleEndianBytes_littleEndianBytes_digest] at this,
      fun h => h ▸ rfl⟩
  rw [XmssRowsCheck]
  rw [← hDb, hends, hleaf, hroot, hinj]

/-! ## The key's and the signature's bytes -/

/-- The root's bytes: the key's last `20`. -/
theorem pk_root_bytes (pk : PublicKey) :
    littleEndianBytes 20 pk.fields.root = pk.bytes.toList.drop 20 := by
  rw [← pk.fields_toBytes, PublicKeyFields.toBytes,
    List.drop_left' (length_littleEndianBytes 20 _)]

/-- `P`'s bytes: the key's first `20`. -/
theorem pk_parameter_bytes (pk : PublicKey) :
    littleEndianBytes 20 pk.fields.parameter = pk.bytes.toList.take 20 := by
  rw [← pk.fields_toBytes, PublicKeyFields.toBytes,
    List.take_left' (length_littleEndianBytes 20 _)]

/-- The leaf index's bytes: the signature's first `4`, big-endian. -/
theorem sig_index_bytes (sig : Signature) :
    (leBytes sig.fields.leafIndex.val 4).reverse = sig.bytes.toList.take 4 := by
  have hlen : sig.bytes.toList.length = signatureByteCount := Vector.length_toList
  have hc : signatureByteCount = 2264 := rfl
  have := bytesLE_eq 4 (ofLittleEndianBytes 4 (sig.bytes.toList.take 4).reverse)
  rw [littleEndianBytes_ofLittleEndianBytes (by rw [List.length_reverse, List.length_take]; omega)] at this
  rw [← List.reverse_reverse (sig.bytes.toList.take 4), this]
  rfl

/-- The randomizer's bytes: the signature's `20` from `4`. -/
theorem sig_randomizer_bytes (sig : Signature) :
    littleEndianBytes 20 sig.fields.randomizer = (sig.bytes.toList.drop 4).take 20 := by
  have hlen : sig.bytes.toList.length = signatureByteCount := Vector.length_toList
  have hc : signatureByteCount = 2264 := rfl
  simp only [Signature.fields]
  rw [littleEndianBytes_ofLittleEndianBytes (by rw [List.length_take, List.length_drop]; omega)]

/-- Chain `i`'s value's bytes: the signature's `20` from `24 + 20 i`. -/
theorem sig_value_bytes (sig : Signature) (i : ChainIndex) :
    littleEndianBytes 20 (sig.fields.chainValues i) =
      (sig.bytes.toList.drop (24 + 20 * i.val)).take 20 := by
  have hlen : sig.bytes.toList.length = signatureByteCount := Vector.length_toList
  have hc : signatureByteCount = 2264 := rfl
  have hn : chainCount = 80 := rfl
  have hi := i.isLt
  simp only [Signature.fields, digestsOfPayload]
  rw [littleEndianBytes_ofLittleEndianBytes (by
      simp only [List.length_take, List.length_drop]; omega),
    List.drop_take, List.drop_drop, List.drop_drop, List.take_take, min_eq_left (by omega),
    show 24 + 20 * i.val = 4 + (20 + 20 * i.val) by omega]

/-- Sibling `z`'s bytes: the signature's `20` from `1624 + 20 z`. -/
theorem sig_sibling_bytes (sig : Signature) (z : Fin logLifetime) :
    littleEndianBytes 20 (sig.fields.authenticationPath z) =
      (sig.bytes.toList.drop (1624 + 20 * z.val)).take 20 := by
  have hlen : sig.bytes.toList.length = signatureByteCount := Vector.length_toList
  have hc : signatureByteCount = 2264 := rfl
  have hn : chainCount = 80 := rfl
  have hl : logLifetime = 32 := rfl
  have hz := z.isLt
  simp only [Signature.fields, digestsOfPayload]
  rw [littleEndianBytes_ofLittleEndianBytes (by simp only [List.length_take, List.length_drop]; omega),
    List.drop_drop, List.drop_drop, show 1624 + 20 * z.val = 4 + (20 + 20 * chainCount + 20 * z.val) by omega]

/-! ## The check from the guest's rows -/

/-- The path's nodes read the siblings below the level only. -/
theorem xTreeNode_congr {Pb : List UInt8} {e : Nat} {sib sib' : Nat → List UInt8} {leaf : List UInt8}
    {n : Nat} (h : ∀ z < n, sib z = sib' z) :
    ∀ m ≤ n, xTreeNode Pb e sib leaf m = xTreeNode Pb e sib' leaf m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [xTreeNode, xTreeNode, xTreeNode_congr h m (by omega), h m (by omega)]

/-- **The check from values**: a digest `D`, chain ends `ends` and nodes `nodes` that satisfy the
per-hash equalities give `XmssRowsCheck`. -/
theorem xmssRowsCheck_of (R Pb root : List UInt8) (msg : Message) (e : Nat)
    (val : Fin chainCount → List UInt8) (sib : Nat → List UInt8) (D : List UInt8)
    (ends : Fin chainCount → List UInt8) (nodes : Nat → List UInt8)
    (hD : D = kHash (xDigestInput R Pb root msg e))
    (hsum : ∑ g ∈ Finset.range 20, digitSum4 (D.getD g 0).toNat = targetSum)
    (hends : ∀ i : Fin chainCount, ends i =
      kWalk (xChainPre Pb e i.val) (xDigit D i.val) (3 - xDigit D i.val) (val i))
    (hleaf : nodes 0 = kHash (xLeafPre Pb e ++ (List.ofFn ends).flatten))
    (hnodes : ∀ z < logLifetime, nodes (z + 1) = kstep (xNodePre Pb e (z + 1))
      (if e.testBit z then sib z ++ nodes z else nodes z ++ sib z))
    (hroot : nodes logLifetime = root) :
    XmssRowsCheck R Pb root msg e val sib := by
  have hD' : xDigestBytes R Pb root msg e = D := hD.symm
  have hE : xEnd Pb e D val = ends := funext fun i => (hends i).symm
  have hN : ∀ z ≤ logLifetime, xTreeNode Pb e sib (xLeaf Pb e ends) z = nodes z := by
    intro z
    induction z with
    | zero => intro _; exact (hleaf).symm
    | succ z ih =>
      intro hz
      rw [xTreeNode, ih (by omega), hnodes z (by omega)]
  refine ⟨?_, ?_⟩
  · simp only [hD']; exact hsum
  · simp only [hD', hE]
    rw [hN logLifetime le_rfl, hroot]

/-- **leanXMSS verification on the key's and the signature's bytes, in the guest's order.** The
bytes are the key's `P` `pk.bytes[0..20]`, its root `pk.bytes[20..40]`, the leaf index
`sig.bytes[0..4]` big-endian, the randomizer `sig.bytes[4..24]`, chain `i`'s value
`sig.bytes[24 + 20 i .. 44 + 20 i]` and sibling `z` `sig.bytes[1624 + 20 z .. 1644 + 20 z]`. -/
theorem xmss_verify_iff_bytes (pk : PublicKey) (msg : Message) (sig : Signature) :
    verifyWithKeccak pk msg sig = true ↔
      XmssRowsCheck ((sig.bytes.toList.drop 4).take 20) (pk.bytes.toList.take 20)
        (pk.bytes.toList.drop 20) msg sig.fields.leafIndex.val
        (fun i => (sig.bytes.toList.drop (24 + 20 * i.val)).take 20)
        (fun z => (sig.bytes.toList.drop (1624 + 20 * z)).take 20) := by
  have h := xmss_verify_iff_rows pk msg sig.fields
  rw [sig.fields_toSignature] at h
  rw [h, sig_randomizer_bytes, pk_parameter_bytes, pk_root_bytes,
    show (fun i : ChainIndex => littleEndianBytes 20 (sig.fields.chainValues i)) =
      fun i => (sig.bytes.toList.drop (24 + 20 * i.val)).take 20 from funext (sig_value_bytes sig)]
  have hs : ∀ z < logLifetime,
      (fun z => littleEndianBytes 20 (if h : z < logLifetime then sig.fields.authenticationPath ⟨z, h⟩
        else 0)) z = (sig.bytes.toList.drop (1624 + 20 * z)).take 20 := fun z hz => by
    simp only [hz, ↓reduceDIte]
    exact sig_sibling_bytes sig ⟨z, hz⟩
  unfold XmssRowsCheck
  simp only
  rw [xTreeNode_congr (n := logLifetime) hs logLifetime le_rfl]

/-- **leanXMSS verification from the guest's rows**: given the key's and the signature's bytes
(`xmss_verify_iff_bytes`), the leaf index `e` the signature's first four bytes hold, the digest `D`,
chain ends `ends` and nodes `nodes` with every hash equal to its step over the prefix `P ‖ address`,
the signature verifies. -/
theorem xmss_verify_of_bytes (pk : PublicKey) (e : LeafIndex) (msg : Message) (sig : Signature)
    (he : sig.bytes.toList.take 4 = (leBytes e.val 4).reverse)
    (D : List UInt8) (ends : Fin chainCount → List UInt8) (nodes : Nat → List UInt8)
    (hD : D = kHash (xDigestInput ((sig.bytes.toList.drop 4).take 20) (pk.bytes.toList.take 20)
      (pk.bytes.toList.drop 20) msg e.val))
    (hsum : ∑ g ∈ Finset.range 20, digitSum4 (D.getD g 0).toNat = 160)
    (hends : ∀ i : Fin chainCount, ends i =
      kWalk (xChainPre (pk.bytes.toList.take 20) e.val i.val) (xDigit D i.val) (3 - xDigit D i.val)
        ((sig.bytes.toList.drop (24 + 20 * i.val)).take 20))
    (hleaf : nodes 0 = kHash (xLeafPre (pk.bytes.toList.take 20) e.val ++ (List.ofFn ends).flatten))
    (hnodes : ∀ z < 32, nodes (z + 1) = kstep (xNodePre (pk.bytes.toList.take 20) e.val (z + 1))
      (if e.val.testBit z then (sig.bytes.toList.drop (1624 + 20 * z)).take 20 ++ nodes z
        else nodes z ++ (sig.bytes.toList.drop (1624 + 20 * z)).take 20))
    (hroot : nodes 32 = pk.bytes.toList.drop 20) :
    verifyWithKeccak pk msg sig = true := by
  have hidx : sig.fields.leafIndex = e := by
    apply Fin.ext
    have h4 := sig_index_bytes sig
    rw [he, List.reverse_inj] at h4
    have h1 := sig.fields.leafIndex.isLt
    have h2 := e.isLt
    simp only [lifetime, logLifetime] at h1 h2
    have h5 := congrArg leNat h4
    simp only [leNat_leBytes] at h5
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h5
  subst hidx
  exact (xmss_verify_iff_bytes pk msg sig).mpr
    (xmssRowsCheck_of _ _ _ msg _ _ _ D ends nodes hD hsum hends hleaf hnodes hroot)

end
end LeanVM.Guest.B1.Sig
