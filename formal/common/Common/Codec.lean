module

public import Statement.HashSignatures
public import Common.MessageValue
import Mathlib.Data.List.OfFn
import Mathlib.Order.Basic

/-!
# Byte codecs: the laws of the statement's encoders and decoders

Each decoding inverts its encoding, both ways: little-endian bytes, chunked concatenations, digest
payloads and messages as numbers. Both schemes' codecs are proved from these.
-/

namespace HashSig

/-- The number whose little-endian bytes are `bytes`. -/
private def leNat (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte acc ↦ byte.toNat + 256 * acc) 0

private theorem leNat_cons (byte : UInt8) (bytes : List UInt8) :
    leNat (byte :: bytes) = byte.toNat + 256 * leNat bytes := rfl

/-- The `n` low little-endian bytes of `x`. -/
private def digits (n x : Nat) : List UInt8 :=
  List.ofFn fun i : Fin n ↦ UInt8.ofNat (x / 256 ^ i.val)

private theorem digits_succ (n x : Nat) :
    digits (n + 1) x = UInt8.ofNat x :: digits n (x / 256) := by
  simp only [digits, List.ofFn_succ, Fin.val_zero, Nat.pow_zero, Nat.div_one, Fin.val_succ,
    Nat.pow_succ', Nat.div_div_eq_div_mul]

private theorem leNat_digits (n x : Nat) : leNat (digits n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [leNat, digits, Nat.mod_one]
  | succ n ih =>
    rw [digits_succ, leNat_cons, ih, UInt8.toNat_ofNat', show 2 ^ 8 = 256 from rfl,
      show 256 ^ (n + 1) = 256 * 256 ^ n from Nat.pow_succ', Nat.mod_mul]

private theorem leNat_lt (bytes : List UInt8) : leNat bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [leNat]
  | cons byte bytes ih =>
    rw [leNat_cons, List.length_cons, Nat.pow_succ']
    have := byte.toNat_lt
    omega

private theorem digits_leNat (bytes : List UInt8) : digits bytes.length (leNat bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons byte bytes ih =>
    have hb := byte.toNat_lt
    have hdiv : (byte.toNat + 256 * leNat bytes) / 256 = leNat bytes := by omega
    rw [List.length_cons, digits_succ, leNat_cons, hdiv, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega

private theorem littleEndianBytes_eq_digits (n : Nat) (value : BitVec (8 * n)) :
    littleEndianBytes n value = digits n value.toNat := by
  unfold littleEndianBytes digits
  congr 1
  funext i
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofBitVec, UInt8.toNat_ofNat', BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- The little-endian bytes of an `8 n`-bit vector are `n` bytes. -/
public theorem length_littleEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    (littleEndianBytes n value).length = n := by
  simp [littleEndianBytes]

/-- Decoding the little-endian bytes of a bit vector gives the bit vector back. -/
public theorem ofLittleEndianBytes_littleEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    ofLittleEndianBytes n (littleEndianBytes n value) = value := by
  apply BitVec.eq_of_toNat_eq
  have hlt : value.toNat < 256 ^ n := by
    have := value.isLt
    rwa [Nat.pow_mul] at this
  change (BitVec.ofNat (8 * n) (leNat (littleEndianBytes n value))).toNat = value.toNat
  rw [BitVec.toNat_ofNat, littleEndianBytes_eq_digits, leNat_digits, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt value.isLt]

/-- Encoding the bit vector that `n` bytes decode to gives the bytes back. -/
public theorem littleEndianBytes_ofLittleEndianBytes {n : Nat} {bytes : List UInt8}
    (h : bytes.length = n) : littleEndianBytes n (ofLittleEndianBytes n bytes) = bytes := by
  subst h
  have hlt : leNat bytes < 2 ^ (8 * bytes.length) := by
    rw [Nat.pow_mul]
    exact leNat_lt bytes
  change littleEndianBytes _ (BitVec.ofNat _ (leNat bytes)) = bytes
  rw [littleEndianBytes_eq_digits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, digits_leNat]

/-! The two laws at a digest's type, which `rw` and `simp` match syntactically. -/

/-- A digest's little-endian bytes are 16 bytes. -/
public theorem length_littleEndianBytes_digest (digest : Digest) :
    (littleEndianBytes 16 digest).length = 16 :=
  length_littleEndianBytes 16 digest

/-- Decoding a digest's bytes gives the digest back. -/
public theorem ofLittleEndianBytes_littleEndianBytes_digest (digest : Digest) :
    ofLittleEndianBytes 16 (littleEndianBytes 16 digest) = digest :=
  ofLittleEndianBytes_littleEndianBytes 16 digest

/-- Decoding each half of two values' bytes gives the values back. -/
public theorem ofLittleEndianBytes_halves (a b : BitVec (8 * 16)) :
    ofLittleEndianBytes 16 ((littleEndianBytes 16 a ++ littleEndianBytes 16 b).take 16) = a ∧
      ofLittleEndianBytes 16 ((littleEndianBytes 16 a ++ littleEndianBytes 16 b).drop 16) = b := by
  have h := length_littleEndianBytes 16 a
  rw [List.take_left' h, List.drop_left' h]
  exact ⟨ofLittleEndianBytes_littleEndianBytes 16 a, ofLittleEndianBytes_littleEndianBytes 16 b⟩

/-- Encoding the values 32 bytes' halves decode to gives the bytes back. -/
public theorem littleEndianBytes_halves {bytes : List UInt8} (h : bytes.length = 32) :
    littleEndianBytes 16 (ofLittleEndianBytes 16 (bytes.take 16)) ++
      littleEndianBytes 16 (ofLittleEndianBytes 16 (bytes.drop 16)) = bytes := by
  rw [littleEndianBytes_ofLittleEndianBytes (by rw [List.length_take]; omega),
    littleEndianBytes_ofLittleEndianBytes (by rw [List.length_drop]; omega),
    List.take_append_drop]

/-- Chunk `i` of a concatenation of chunks of lengths `len j`: the `len i` elements after the
chunks before it. -/
public theorem chunk_flatten_ofFn {α : Type} {n : Nat} (chunks : Fin n → List α)
    (len : Fin n → Nat) (h : ∀ i, (chunks i).length = len i) (i : Fin n) :
    ((List.ofFn chunks).flatten.drop ((List.ofFn len).take i.val).sum).take (len i) =
      chunks i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ (f := chunks), List.flatten_cons, List.ofFn_succ (f := len)]
    induction i using Fin.cases with
    | zero =>
      rw [Fin.val_zero, List.take_zero, List.sum_nil, List.drop_zero,
        List.take_append_of_le_length (h 0).ge, List.take_of_length_le (h 0).le]
    | succ j =>
      rw [Fin.val_succ, List.take_succ_cons, List.sum_cons, ← h 0, ← List.drop_drop,
        List.drop_left' rfl]
      exact ih (fun j ↦ chunks j.succ) (fun j ↦ len j.succ) (fun j ↦ h j.succ) j

/-- Bytes whose length is the sum of the lengths `len i`, cut into chunks as
`chunk_flatten_ofFn` reads them, concatenate back to the bytes. -/
public theorem flatten_ofFn_chunk {α : Type} {n : Nat} (len : Fin n → Nat) (bytes : List α)
    (h : bytes.length = (List.ofFn len).sum) :
    (List.ofFn fun i : Fin n ↦
      (bytes.drop ((List.ofFn len).take i.val).sum).take (len i)).flatten = bytes := by
  induction n generalizing bytes with
  | zero => simpa using h
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    rw [List.ofFn_succ (f := len), List.sum_cons] at h
    have hrest := ih (fun j ↦ len j.succ) (bytes.drop (len 0)) (by simp [h])
    simp only [List.ofFn_succ (f := len), Fin.val_zero, Fin.val_succ, List.take_zero,
      List.sum_nil, List.drop_zero, List.take_succ_cons, List.sum_cons, ← List.drop_drop]
    rw [hrest, List.take_append_drop]

/-- The vector of a list's `n` elements, read with `getD`, is the list. -/
public theorem toList_ofFn_getD {α : Type} {n : Nat} (list : List α) (default : α)
    (h : list.length = n) : (Vector.ofFn fun i : Fin n ↦ list.getD i default).toList = list := by
  subst h
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [List.getD_eq_getElem?_getD]

private theorem sum_take_const (c n i : Nat) (hi : i ≤ n) :
    ((List.ofFn fun _ : Fin n ↦ c).take i).sum = c * i := by
  rw [List.ofFn_const, List.take_replicate, List.sum_replicate_nat, Nat.min_eq_left hi,
    Nat.mul_comm]

private theorem sum_const (c n : Nat) : (List.ofFn fun _ : Fin n ↦ c).sum = c * n := by
  rw [List.ofFn_const, List.sum_replicate_nat, Nat.mul_comm]

/-- A concatenation of chunks of lengths `len i` has their sum as its length. -/
public theorem length_flatten_ofFn {α : Type} {n : Nat} (chunks : Fin n → List α)
    (len : Fin n → Nat) (h : ∀ i, (chunks i).length = len i) :
    (List.ofFn chunks).flatten.length = (List.ofFn len).sum := by
  rw [List.length_flatten, List.map_ofFn]
  exact congrArg List.sum (congrArg List.ofFn (funext h))

/-- A concatenation of `n` chunks of `c` elements has `c n` elements. -/
public theorem length_flatten_ofFn_const {α : Type} {n c : Nat} (chunks : Fin n → List α)
    (h : ∀ i, (chunks i).length = c) : (List.ofFn chunks).flatten.length = c * n := by
  rw [length_flatten_ofFn chunks (fun _ ↦ c) h, sum_const]

/-- Chunk `i` of a concatenation of chunks of `c` elements each. -/
public theorem chunk_flatten_ofFn_const {α : Type} {n c : Nat} (chunks : Fin n → List α)
    (h : ∀ i, (chunks i).length = c) (i : Fin n) :
    ((List.ofFn chunks).flatten.drop (c * i.val)).take c = chunks i := by
  have := chunk_flatten_ofFn chunks (fun _ ↦ c) h i
  rwa [sum_take_const c n i.val i.isLt.le] at this

/-- `c n` elements cut into `n` chunks of `c` concatenate back to them. -/
public theorem flatten_ofFn_chunk_const {α : Type} {n : Nat} (c : Nat) (bytes : List α)
    (h : bytes.length = c * n) :
    (List.ofFn fun i : Fin n ↦ (bytes.drop (c * i.val)).take c).flatten = bytes := by
  have := flatten_ofFn_chunk (fun _ : Fin n ↦ c) bytes (by rw [h, sum_const])
  simpa only [sum_take_const c n _ (Fin.isLt _).le] using this

private theorem digestsPayload_eq_flatten {n : Nat} (digests : Fin n → Digest) :
    digestsPayload digests = (List.ofFn fun i ↦ littleEndianBytes 16 (digests i)).flatten :=
  congrArg List.flatten List.map_ofFn

/-- The payload of `n` digests has `16 n` bytes. -/
public theorem digestsPayload_length {n : Nat} (digests : Fin n → Digest) :
    (digestsPayload digests).length = 16 * n := by
  rw [digestsPayload_eq_flatten]
  exact length_flatten_ofFn_const _ fun _ ↦ length_littleEndianBytes_digest _

/-- Decoding the payload of `n` digests gives the digests back. -/
public theorem digestsOfPayload_digestsPayload {n : Nat} (digests : Fin n → Digest) :
    digestsOfPayload n (digestsPayload digests) = digests := by
  funext i
  have h := chunk_flatten_ofFn_const (c := 16) (fun i ↦ littleEndianBytes 16 (digests i))
    (fun _ ↦ length_littleEndianBytes _ _) i
  rw [digestsOfPayload, digestsPayload_eq_flatten, h]
  exact ofLittleEndianBytes_littleEndianBytes 16 _

/-- Encoding the `n` digests that `16 n` bytes decode to gives the bytes back. -/
public theorem digestsPayload_digestsOfPayload {n : Nat} {bytes : List UInt8}
    (h : bytes.length = 16 * n) : digestsPayload (digestsOfPayload n bytes) = bytes := by
  rw [digestsPayload_eq_flatten]
  conv => rhs; rw [← flatten_ofFn_chunk_const (n := n) 16 bytes h]
  congr 2
  funext i
  apply littleEndianBytes_ofLittleEndianBytes
  have hi := i.isLt
  simp only [List.length_take, List.length_drop, h]
  omega

/-! ## A message as a number -/

/-- The bytes of a value's message are the value's little-endian bytes. -/
public theorem Message.ofValue_bytes (value : BitVec 256) :
    (Message.ofValue value).bytes.toList = littleEndianBytes 32 value :=
  toList_ofFn_getD _ _ (length_littleEndianBytes 32 value)

/-- A message's value's little-endian bytes are the message's bytes. -/
public theorem Message.littleEndianBytes_value (message : Message) :
    littleEndianBytes 32 message.value = message.bytes.toList :=
  littleEndianBytes_ofLittleEndianBytes Vector.length_toList

/-- The value of a value's message is the value. -/
@[simp] public theorem Message.value_ofValue (value : BitVec 256) :
    (Message.ofValue value).value = value := by
  rw [Message.value, Message.ofValue_bytes, ofLittleEndianBytes_littleEndianBytes]

/-- The message of a message's value is the message. -/
@[simp] public theorem Message.ofValue_value (message : Message) :
    Message.ofValue message.value = message := by
  obtain ⟨bytes⟩ := message
  exact congrArg Message.mk (Vector.toList_inj.mp
    ((Message.ofValue_bytes _).trans (Message.littleEndianBytes_value _)))

end HashSig
