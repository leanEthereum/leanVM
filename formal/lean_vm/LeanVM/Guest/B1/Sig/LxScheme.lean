/-
  LeanVM.Guest.B1.Sig.LxScheme

  leanXMSS's verification over Keccak-f[1600], as the guest computes it: a tweakable hash of cells
  holding `P ‖ A ‖ payload` as numbers, the payloads as numbers, and the verification's steps in
  `Id`.
-/

module

public import LeanVM.Guest.B1.Sig.SpBytes
public import LeanVM.Guest.B1.Sig.Shapes
import LeanVM.Guest.WithHashBridge
import LeanXmss.Codec

/-!
# leanXMSS over numbers

The guest holds leanXMSS's 18-byte values and hash inputs as cells, the numbers `cellNat` and
`cellsNat` (`SpBytes`) of their little-endian bytes. This module states the scheme's side in those
numbers.

* `cellNat_add`, `eOfNat128_cellNat`, `cellNat_word`, `cellNat_lit`, `cellNat_wcell`: cells as
  numbers, a sum the `xor` of the numbers;
* `th_keccak`, `tweakableHash_eq`, `thInput_leBytes`, `th_hashV`: the tweakable hash `Th(P, A, M)` over Keccak-f[1600]
  of a payload of `n` bytes, the number `pl`, is `hashV` of cells whose number is
  `P + 2^144 A + 2^272 pl`, read to byte `34 + n`;
* `bytesLE_digest`, `digestsPayload_leBytes`, `nodePayload_leBytes`, `messagePayload_leBytes`:
  an 18-byte value's bytes and the payloads of a leaf, a node and the message digest as the bytes
  of one number (the message's 32 bytes `leNat`'s, `leBytes_leNat`);
* `verifyWithKeccak_fields`, `verifyFields_iff`, `otsLeaf_eq`, `recoverChain_eq`,
  `chainWalk_succ`, `chainWalk_shift`, `treeFold_succ`: the verification's steps in `Id` over
  Keccak-f[1600];
* `digestDigits_val`, `decode_eq_some_iff`: a digest decodes to its base-4 digits exactly when they
  sum to the target.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier
open HashSig HashSig.OverPermutation LeanXmss LeanXmss.Verification

@[expose] public section

/-! ## Cells as numbers -/

/-- **A cell sum is the `xor` of the cells' numbers.** -/
theorem cellNat_add (a b : E) : cellNat (a + b) = cellNat a ^^^ cellNat b := by
  have hx : cellNat a ^^^ cellNat b < 2 ^ 128 := Nat.xor_lt_two_pow (cellNat_lt a) (cellNat_lt b)
  have h : a + b = eOfNat128 (cellNat a ^^^ cellNat b) := by
    rw [eOfNat128_xor, show cellNat a = eToNat a from rfl, show cellNat b = eToNat b from rfl,
      eOfNat128_eToNat, eOfNat128_eToNat]
  rw [h, cellNat_eOfNat128 hx]

/-- A cell is the cell of its number. -/
theorem eOfNat128_cellNat (x : E) : eOfNat128 (cellNat x) = x := eOfNat128_eToNat x

/-- The number of a word of two limbs below `2^64`. -/
theorem cellNat_word {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    cellNat (word a b) = a + 2 ^ 64 * b := by
  simp only [cellNat, word, ofLimbs_limb0, ofLimbs_limb1, kToNat_ofBits, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

/-- The number of a 128-bit literal. -/
theorem cellNat_lit (n : ℕ) : cellNat (lit n) = n % 2 ^ 128 := by
  rw [lit, cellNat_word (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)),
    show (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul]

/-- **A window's two cells hold the value shifted by `16 k` bits**: an 18-byte value `v` at byte
`2k`, `k < 8`, is the number `v · 2^(16k)` split at bit `128`. -/
theorem cellNat_wcell {k v : ℕ} (hk : k < 8) (hv : v < 2 ^ 144) :
    cellNat (wcell k v 0) + 2 ^ 128 * cellNat (wcell k v 1) = v * 2 ^ (16 * k) := by
  have hX : v * 2 ^ (16 * k) < 2 ^ 128 * 2 ^ 128 :=
    calc v * 2 ^ (16 * k) < 2 ^ 144 * 2 ^ 112 :=
          Nat.mul_lt_mul_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      _ = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add, ← pow_add]
  simp only [wcell, Nat.mul_zero, Nat.mul_one, pow_zero, Nat.div_one]
  generalize v * 2 ^ (16 * k) = X at hX ⊢
  have hq : X / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul hX
  rw [cellNat_eOfNat128 hq, show cellNat (eOfNat128 X) = X % 2 ^ 128 from eToNat_eOfNat128 X,
    Nat.mod_add_div]

/-! ## The tweakable hash of cells -/

/-- **`Th` over Keccak-f[1600]** is the truncated Keccak-256 of `P ‖ A ‖ payload`. -/
theorem th_keccak (P : PublicParameter) (f : TweakFields) (payload : HashInput) :
    th (m := Id) keccakF1600 P f payload = truncateHash (Node.keccakBits (thInput P f payload)) := by
  show truncateHash (keccakHash (m := Id) keccakF1600 (thInput P f payload)) = _
  rw [keccakHash_keccakF1600]

/-- **The input `P ‖ A ‖ payload` of an `n`-byte payload** is the bytes of one number:
`P`, the address's number `tweakNat f` from byte `18`, the payload's from byte `34`. -/
theorem thInput_leBytes (P : PublicParameter) (f : TweakFields) (pl n : ℕ) :
    thInput P f (leBytes pl n) = leBytes (P.toNat + 2 ^ 144 * tweakNat f + 2 ^ 272 * pl) (34 + n) := by
  have hP : P.toNat < 256 ^ 18 := by
    rw [show (256 : ℕ) ^ 18 = 2 ^ 144 by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]]
    exact P.isLt
  have hf : tweakNat f < 256 ^ 16 := by
    have h1 := f.lo.isLt
    have h2 := f.hi.isLt
    have h3 := (f.step ++ f.tag).isLt
    rw [show (256 : ℕ) ^ 16 = 2 ^ 128 by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]]
    unfold tweakNat
    omega
  have e : P.toNat + 2 ^ 144 * tweakNat f + 2 ^ 272 * pl =
      P.toNat + 256 ^ 18 * (tweakNat f + 256 ^ 16 * pl) := by
    rw [show (256 : ℕ) ^ 18 = 2 ^ 144 by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul],
      show (256 : ℕ) ^ 16 = 2 ^ 128 by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul],
      show (2 : ℕ) ^ 272 = 2 ^ 144 * 2 ^ 128 by rw [← pow_add]]
    generalize (2 : ℕ) ^ 144 = A
    generalize (2 : ℕ) ^ 128 = B
    ring
  rw [thInput, hasherInput, bytesLE_eq, addressBytes_eq, e, show 34 + n = 18 + (16 + n) by omega,
    leBytes_add_mul _ _ _ _ hP, leBytes_add_mul _ _ _ _ hf, List.append_assoc]

/-- **`Th(P, A, M)` of cells**: cells `cs` whose number is `P`, the address's number from byte
`18` and the `n`-byte payload `pl`'s from byte `34`, read to byte `34 + n`, hash to
`Th(P, A, leBytes pl n)`. -/
theorem th_hashV {cs : List E} (P : PublicParameter) (f : TweakFields) {pl n : ℕ}
    (hcs : cellsNat cs = P.toNat + 2 ^ 144 * tweakNat f + 2 ^ 272 * pl)
    (hlen : 34 + n ≤ 16 * cs.length) :
    (th (m := Id) keccakF1600 P f (leBytes pl n)).toNat = hashV cs (34 + n) := by
  rw [th_keccak, thInput_leBytes, ← hcs, ← take_cellsBytes cs hlen]
  rfl

/-- A tweakable hash of a domain is `Th` at the domain's address. -/
theorem tweakableHash_eq (P : PublicParameter) (dom : HashDomain) (payload : HashInput) :
    tweakableHash (m := Id) keccakF1600 P dom payload = th (m := Id) keccakF1600 P (hashDomainFields dom) payload :=
  rfl

/-! ## The payloads as numbers -/

private theorem pow_256 (k : ℕ) : (256 : ℕ) ^ k = 2 ^ (8 * k) := by
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]

/-- **An 18-byte value's bytes** are those of its number. -/
theorem bytesLE_digest (v : Digest) : littleEndianBytes 18 v = leBytes v.toNat 18 := bytesLE_eq 18 v

/-- **A leaf's payload** `d_0 ‖ … ‖ d_{n-1}` is the bytes of `∑ d_i · 2^(144 i)`. -/
theorem digestsPayload_leBytes : ∀ {n : ℕ} (d : Fin n → Digest),
    digestsPayload d = leBytes (∑ i : Fin n, (d i).toNat * 2 ^ (144 * i.val)) (18 * n)
  | 0, d => rfl
  | n + 1, d => by
    have ih := digestsPayload_leBytes fun i : Fin n => d i.succ
    rw [digestsPayload] at ih
    have e : ∑ i : Fin (n + 1), (d i).toNat * 2 ^ (144 * i.val) =
        (d 0).toNat + 256 ^ 18 * ∑ i : Fin n, (d i.succ).toNat * 2 ^ (144 * i.val) := by
      rw [Fin.sum_univ_succ, Finset.mul_sum, pow_256]
      simp only [Fin.val_zero, Fin.val_succ, Nat.mul_zero, pow_zero, Nat.mul_one]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [show 144 * (i.val + 1) = 8 * 18 + 144 * i.val by ring, pow_add]
      generalize (2 : ℕ) ^ (8 * 18) = A
      ring
    have h0 : (d 0).toNat < 256 ^ 18 := by rw [pow_256]; exact (d 0).isLt
    rw [digestsPayload, List.ofFn_succ]
    refine (List.flatMap_cons ..).trans ?_
    rw [ih, bytesLE_digest, e,
      show 18 * (n + 1) = 18 + 18 * n by ring, leBytes_add_mul _ _ _ _ h0]

/-- **A node's payload** `left ‖ right` is the bytes of `left + 2^144 right`. -/
theorem nodePayload_leBytes (l r : Digest) :
    nodePayload l r = leBytes (l.toNat + 2 ^ 144 * r.toNat) 36 := by
  have hl : l.toNat < 256 ^ 18 := by rw [pow_256]; exact l.isLt
  rw [nodePayload, bytesLE_digest, bytesLE_digest, show (2 : ℕ) ^ 144 = 256 ^ 18 by rw [pow_256],
    show 36 = 18 + 18 from rfl, leBytes_add_mul _ _ _ _ hl]

/-- A byte string's number is below `256` to its length. -/
theorem leNat_lt : ∀ bs : List UInt8, leNat bs < 256 ^ bs.length
  | [] => by simp [leNat]
  | b :: bs => by
    have := leNat_lt bs
    have hb := b.toNat_lt
    show b.toNat + 256 * leNat bs < 256 ^ (bs.length + 1)
    rw [pow_succ]
    omega

/-- **Bytes are those of their number.** -/
theorem leBytes_leNat : ∀ bs : List UInt8, leBytes (leNat bs) bs.length = bs
  | [] => rfl
  | b :: bs => by
    have hb : b.toNat < 256 ^ 1 := b.toNat_lt
    rw [show leNat (b :: bs) = b.toNat + 256 ^ 1 * leNat bs by simp [leNat], List.length_cons,
      Nat.add_comm bs.length 1, leBytes_add_mul _ _ _ _ hb, leBytes_leNat bs]
    refine congrArg (· :: bs) ?_
    apply UInt8.toNat_inj.mp
    simp

/-- **The message digest's payload** `M ‖ R` is the bytes of `M + 2^256 R`, `M` the number of the
message's 32 bytes. -/
theorem messagePayload_leBytes (msg : Message) (R : Randomizer) :
    msg.bytes.toList ++ littleEndianBytes 18 R =
      leBytes (leNat msg.bytes.toList + 2 ^ 256 * R.toNat) 50 := by
  have hl : msg.bytes.toList.length = 32 := by simp
  have hm := leNat_lt msg.bytes.toList
  rw [hl] at hm
  have hb := leBytes_leNat msg.bytes.toList
  rw [hl] at hb
  rw [bytesLE_digest, show (2 : ℕ) ^ 256 = 256 ^ 32 by rw [pow_256], show 50 = 32 + 18 from rfl,
    leBytes_add_mul _ _ _ _ hm, hb]

/-! ## The verification in `Id` -/

/-- **Deployed verification is `verifyFields`** over Keccak-f[1600] on the key's and the
signature's fields. -/
theorem verifyWithKeccak_fields (pk : PublicKeyFields) (msg : Message) (s : SignatureFields) :
    verifyWithKeccak pk.toPublicKey msg s.toSignature =
      Id.run (verifyFields (m := Id) keccakF1600 pk msg s) := by
  rw [verifyWithKeccak, Verification.verify, PublicKeyFields.toPublicKey_fields,
    SignatureFields.toSignature_fields]

/-- **Verification accepts** exactly when the one-time signature recovers a leaf whose path
folds to the key's root. -/
theorem verifyFields_iff (pk : PublicKeyFields) (msg : Message) (s : SignatureFields) :
    Id.run (verifyFields (m := Id) keccakF1600 pk msg s) = true ↔
      ∃ leaf, Id.run (otsLeaf (m := Id) keccakF1600 pk.parameter s.leafIndex msg s.randomizer
          s.chainValues) = some leaf ∧
        Id.run (treeFold (m := Id) keccakF1600 pk.parameter s.leafIndex s.authenticationPath
          logLifetime leaf) = pk.root := by
  cases h : Id.run (otsLeaf (m := Id) keccakF1600 pk.parameter s.leafIndex msg s.randomizer
      s.chainValues) with
  | none => simp [verifyFields, h]
  | some leaf => simp [verifyFields, h]

/-- In `Id`, `sequenceFin` is the computations' results. -/
theorem sequenceFin_id {α : Type} : ∀ {n : ℕ} (f : Fin n → Id α), sequenceFin f = f
  | 0, f => funext fun i => i.elim0
  | n + 1, f => by
    have ih := sequenceFin_id fun i : Fin n => f i.succ
    funext i
    show (if h : i.val = 0 then f 0 else (sequenceFin fun i : Fin n => f i.succ) ⟨i.val - 1, by omega⟩) = f i
    rw [ih]
    split
    · exact congrArg f (Fin.ext (by simp_all))
    · exact congrArg f (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- **The one-time signature's leaf**: when the message digest decodes, the leaf of the chains
walked from the digits, else none. -/
theorem otsLeaf_eq (P : PublicParameter) (key : LeafIndex) (msg : Message) (R : Randomizer)
    (vals : ChainIndex → Digest) :
    Id.run (otsLeaf (m := Id) keccakF1600 P key msg R vals) =
      (Codeword.decode (Id.run (messageDigest (m := Id) keccakF1600 P key msg R))).map fun enc =>
        Id.run (leafHash (m := Id) keccakF1600 P key fun i =>
          Id.run (recoverChain (m := Id) keccakF1600 P key i (enc i) (vals i))) := by
  cases h : Codeword.decode (Id.run (messageDigest (m := Id) keccakF1600 P key msg R)) with
  | none => simp [otsLeaf, h]
  | some enc =>
    simp [otsLeaf, h, sequenceFin_id]
    rfl

/-- A walk of no steps is its start. -/
theorem chainWalk_zero (P : PublicParameter) (key : LeafIndex) (i : ChainIndex) (start : ℕ)
    (v : Digest) : Id.run (chainWalk (m := Id) keccakF1600 P key i start 0 v) = v := rfl

/-- **A walk's last step**: the step leaving position `start + n` hashes the walk of `n` steps at
the chain's address of that step; past the last step the walk is `0`. -/
theorem chainWalk_succ (P : PublicParameter) (key : LeafIndex) (i : ChainIndex) (start n : ℕ)
    (v : Digest) :
    Id.run (chainWalk (m := Id) keccakF1600 P key i start (n + 1) v) =
      if h : start + n < chainLength - 1 then
        Id.run (tweakableHash (m := Id) keccakF1600 P (.chain key i ⟨start + n, h⟩)
          (leBytes (Id.run (chainWalk (m := Id) keccakF1600 P key i start n v)).toNat 18))
      else 0 := by
  rw [← bytesLE_digest]
  simp only [chainWalk, walkChain]
  split <;> rfl

/-- **A walk's first step**: within the chain, `n + 1` steps from `start` are `n` steps from
`start + 1` of the step leaving `start`. -/
theorem chainWalk_shift (P : PublicParameter) (key : LeafIndex) (i : ChainIndex) :
    ∀ (n start : ℕ) (v : Digest) (hs : start < chainLength - 1), start + n + 1 ≤ chainLength - 1 →
      Id.run (chainWalk (m := Id) keccakF1600 P key i start (n + 1) v) =
        Id.run (chainWalk (m := Id) keccakF1600 P key i (start + 1) n
          (Id.run (tweakableHash (m := Id) keccakF1600 P (.chain key i ⟨start, hs⟩)
            (leBytes v.toNat 18))))
  | 0, start, v, hs, _ => by
    rw [chainWalk_succ, dite_eq_left (by omega), chainWalk_zero]
    rfl
  | n + 1, start, v, hs, h => by
    have h1 : start + (n + 1) < chainLength - 1 := by omega
    have h2 : start + 1 + n < chainLength - 1 := by omega
    rw [chainWalk_succ, dite_eq_left h1, chainWalk_shift P key i n start v hs (by omega), chainWalk_succ,
      dite_eq_left h2]
    have e : (⟨start + (n + 1), h1⟩ : ChainStep) = ⟨start + 1 + n, h2⟩ := Fin.ext (by simp only; omega)
    rw [e]

/-- The verifier's half of chain `i`: the steps from its digit to the chain's end. -/
theorem recoverChain_eq (P : PublicParameter) (key : LeafIndex) (i : ChainIndex) (digit : WinternitzDigit)
    (v : Digest) :
    recoverChain (m := Id) keccakF1600 P key i digit v =
      chainWalk (m := Id) keccakF1600 P key i digit.val (chainLength - 1 - digit.val) v :=
  rfl

/-- A fold of no levels is the leaf. -/
theorem treeFold_zero (P : PublicParameter) (key : LeafIndex) (path : Fin logLifetime → Digest)
    (v : Digest) : Id.run (treeFold (m := Id) keccakF1600 P key path 0 v) = v := rfl

/-- **One level of the path**: the node at level `l + 1` hashes the fold to level `l` with the
sibling at level `l`, in the order bit `l` of the key's index says. -/
theorem treeFold_succ (P : PublicParameter) (key : LeafIndex) (path : Fin logLifetime → Digest)
    (l : ℕ) (v : Digest) :
    Id.run (treeFold (m := Id) keccakF1600 P key path (l + 1) v) =
      Id.run (tweakableHash (m := Id) keccakF1600 P (.node (l + 1) (key.val / 2 ^ (l + 1)))
        (if key.val.testBit l then
          nodePayload (if h : l < logLifetime then path ⟨l, h⟩ else 0)
            (Id.run (treeFold (m := Id) keccakF1600 P key path l v))
        else
          nodePayload (Id.run (treeFold (m := Id) keccakF1600 P key path l v))
            (if h : l < logLifetime then path ⟨l, h⟩ else 0))) := by
  simp only [treeFold, foldPath]
  rfl

/-! ## The codeword -/

/-- Digit `i` of a digest is its base-4 digit `i`. -/
theorem digestDigits_val {n : ℕ} (d : Digest) (i : Fin n) :
    (digestDigits d i).val = d.toNat / 4 ^ i.val % 4 := by
  show (BitVec.extractLsb' (2 * i.val) 2 d).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

/-- **A digest decodes** exactly when its `72` base-4 digits sum to the target, to its digits. -/
theorem decode_eq_some_iff (d : Digest) (enc : Encoding) :
    Codeword.decode d = some enc ↔
      (∑ i : ChainIndex, d.toNat / 4 ^ i.val % 4 = targetSum) ∧ digestDigits d = enc := by
  have hv : Codeword.Valid d ↔ ∑ i : ChainIndex, d.toNat / 4 ^ i.val % 4 = targetSum := by
    show HashSig.digitSum (digestDigits d : Encoding) = targetSum ↔ _
    rw [HashSig.digitSum]
    simp only [digestDigits_val]
  rw [Codeword.decode, ← hv]
  by_cases h : Codeword.Valid d
  · rw [ite_eq_left h]
    exact ⟨fun e => ⟨h, Option.some.inj e⟩, fun ⟨_, e⟩ => e ▸ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => absurd e (by simp), fun ⟨h', _⟩ => absurd h' h⟩

end
end LeanVM.Guest.B1.Sig
