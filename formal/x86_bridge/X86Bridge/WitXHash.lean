module

public import X86Bridge.WireBytes
public import X86Bridge.HashDa
public import X86Bridge.DecodeRead
public import X86.Pilot.NewCall0XModel

/-!
# `lean_xmss_hints`' hashes: the x86 model's inputs are `formal/`'s

`NewCall0XModel` (`formal/x86`) states leanXMSS's tweakable hash `Th(P, A, M)` over bytes: `thB` of the input is the
digest's first 16 bytes, the address a list of bytes (`addrT`, `addrMsg`). Here `formal/`'s `LeanXmss.th` is it, as
bytes (`th_bytes`), and each verification domain's input is the x86 model's (`thInput_chain`, `thInput_leaf`,
`thInput_node`, `thInput_message`).
-/

@[expose] public section

namespace X86Bridge.Wit

open LeanVM.Protocol.KeccakHash LeanVM.FvEntry
open X86.Pilot.NewCall0XModel (thB addrT u128B lo8)

/-! ## Bytes -/

theorem mod_div_mod (x a b c : ℕ) (h : b + c ≤ a) : x % 2 ^ a / 2 ^ b % 2 ^ c = x / 2 ^ b % 2 ^ c := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < c
  · simp [hi, show i + b < a by omega]
  · simp [hi]

/-- Byte `i` of an `a`-bit number, as `littleEndianBytes` and as `byteOf` read it. -/
theorem le_byte (x a i : ℕ) (hi : 8 * i + 8 ≤ a) (ha : 8 * i + 8 ≤ 64) :
    UInt8.ofBitVec ((BitVec.ofNat a x).extractLsb' (8 * i) 8) = X86.Sym.byteOf (BitVec.ofNat 64 x) i := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, X86.Sym.byteOf, UInt8.toNat_ofNat',
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, mod_div_mod x a (8 * i) 8 hi]
  exact (mod_div_mod x 64 (8 * i) 8 (by omega)).symm

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := by simp [wordBytes]

theorem lo8_eq (w : UInt64) : lo8 w.toBitVec = wordBytes w := X86Bridge.Hash.le8_eq w

/-! ## The hash -/

theorem leNat_take16 (bs : List UInt8) (h : bs.length = 32) :
    leNat bs % 2 ^ 128 = leNat (bs.take 16) := by
  have hlt := X86Bridge.Decode.ofBytes_lt (bs.take 16)
  rw [List.length_take, show min 16 bs.length = 16 by omega] at hlt
  rw [X86Bridge.Decode.leNat_eq, X86Bridge.Decode.leNat_eq]
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [X86Bridge.Decode.ofBytes_append, List.length_take, show min 16 bs.length = 16 by omega,
    show (2 : ℕ) ^ 128 = 256 ^ 16 from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **`Truncate_16` of the hash, as bytes**: the digest's first 16 bytes. -/
theorem trunc_bytes (D : LeanVM.Protocol.Digest) :
    HashSig.littleEndianBytes 16
        (HashSig.truncateHash (BitVec.ofNat 256 ((digestBytes D).foldr (fun b acc ↦ b.toNat + 256 * acc) 0))) =
      (digestBytes D).take 16 := by
  have hl := X86Bridge.Hash.digestBytes_length D
  have hlt : leNat (digestBytes D) < 2 ^ 256 := by
    rw [X86Bridge.Decode.leNat_eq]
    have := X86Bridge.Decode.ofBytes_lt (digestBytes D)
    rwa [hl] at this
  have h16 : leNat ((digestBytes D).take 16) < 2 ^ 128 := by
    rw [X86Bridge.Decode.leNat_eq]
    have := X86Bridge.Decode.ofBytes_lt ((digestBytes D).take 16)
    rwa [List.length_take, show min 16 (digestBytes D).length = 16 by omega] at this
  have h1 : (HashSig.truncateHash
      (BitVec.ofNat 256 ((digestBytes D).foldr (fun b acc ↦ b.toNat + 256 * acc) 0))).toNat =
      leNat ((digestBytes D).take 16) := by
    unfold HashSig.truncateHash
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero,
      show (digestBytes D).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 = leNat (digestBytes D) from rfl,
      Nat.mod_eq_of_lt hlt]
    exact leNat_take16 _ hl
  have h2 : (leBits 128 ((digestBytes D).take 16)).toNat = leNat ((digestBytes D).take 16) := by
    rw [leBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]
  have e : (HashSig.truncateHash
      (BitVec.ofNat 256 ((digestBytes D).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)) : BitVec 128) =
      leBits 128 ((digestBytes D).take 16) := BitVec.eq_of_toNat_eq (h1.trans h2.symm)
  exact (congrArg (HashSig.littleEndianBytes 16) e).trans
    (X86Bridge.Wire.littleEndianBytes_leBits 16 _ (by simp [hl]))

/-- **`Th(P, A, M)` as bytes is the x86 model's `thB`** of its input. -/
theorem th_bytes (P : HashSig.PublicParameter) (f : LeanXmss.TweakFields) (payload : List UInt8) :
    HashSig.littleEndianBytes 16 (Id.run (LeanXmss.th (m := Id) LeanVM.Semantics.keccakF1600 P f payload)) =
      thB (LeanXmss.thInput P f payload) := by
  have e : Id.run (LeanXmss.th (m := Id) LeanVM.Semantics.keccakF1600 P f payload) =
      HashSig.truncateHash (BitVec.ofNat 256 ((digestBytes (keccak256 (LeanXmss.thInput P f payload))).foldr
        (fun b acc ↦ b.toNat + 256 * acc) 0)) := rfl
  refine ((congrArg (HashSig.littleEndianBytes 16) e).trans (trunc_bytes _)).trans ?_
  rw [X86Bridge.Hash.keccak256_eq, thB, lo8_eq, lo8_eq]
  simp only [digestBytes, Vector.toList_mk, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← List.append_assoc, List.take_left' (by simp [wordBytes_length])]

/-! ## The addresses -/

theorem zero_byte (k i : ℕ) : UInt8.ofBitVec ((0 : BitVec k).extractLsb' i 8) = 0 := by
  apply UInt8.toNat_inj.mp
  simp

theorem tag_byte (t s : ℕ) :
    UInt8.ofBitVec ((BitVec.ofNat 3 s ++ BitVec.ofNat 5 t).extractLsb' (8 * 0) 8) =
      UInt8.ofNat (t % 32 + 32 * (s % 8)) := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_append, UInt8.toNat_ofNat', BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq,
    Nat.mul_zero, Nat.shiftRight_zero]
  omega

/-- **An address's bytes** (`addressBytes` of `tweakFields`) are the x86 model's `addrT`. -/
theorem addressBytes_eq (t s hi lo : ℕ) :
    LeanXmss.addressBytes (LeanXmss.tweakFields t s hi lo) =
      addrT (UInt8.ofNat (t % 32 + 32 * (s % 8))) (BitVec.ofNat 64 hi) (BitVec.ofNat 64 lo) := by
  simp only [LeanXmss.addressBytes, LeanXmss.tweakFields, HashSig.littleEndianBytes, List.ofFn_succ, List.ofFn_zero,
    addrT, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]
  refine ⟨le_byte lo 32 0 (by omega) (by omega), le_byte lo 32 1 (by omega) (by omega),
    le_byte lo 32 2 (by omega) (by omega), le_byte lo 32 3 (by omega) (by omega),
    le_byte hi 24 0 (by omega) (by omega), le_byte hi 24 1 (by omega) (by omega),
    le_byte hi 24 2 (by omega) (by omega), tag_byte t s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact zero_byte _ _

/-- Only the low four bytes of an address's `lo` are read. -/
theorem addrT_mod (t : UInt8) (hi : BitVec 64) (x : ℕ) :
    addrT t hi (BitVec.ofNat 64 (x % 2 ^ 32)) = addrT t hi (BitVec.ofNat 64 x) := by
  have h : ∀ i, 8 * i + 8 ≤ 32 →
      X86.Sym.byteOf (BitVec.ofNat 64 (x % 2 ^ 32)) i = X86.Sym.byteOf (BitVec.ofNat 64 x) i :=
    fun i hi => by
      have e : BitVec.ofNat 32 (x % 2 ^ 32) = BitVec.ofNat 32 x := BitVec.eq_of_toNat_eq (by simp)
      rw [← le_byte _ 32 i hi (by omega), ← le_byte _ 32 i hi (by omega), e]
  simp only [addrT, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

/-- `layer_hi(layer, 0)`. -/
theorem layerHi_eq (layer : LeanXmss.Layer) :
    X86.Pilot.WotsMessageDigest.layerHi (BitVec.ofNat 64 layer.val) = BitVec.ofNat 64 (LeanXmss.layerHi layer 0) := by
  fin_cases layer <;> rfl

/-- `(i as u128).to_le_bytes()`. -/
theorem u128B_eq {i : ℕ} (hi : i < 2 ^ 64) : u128B i = HashSig.littleEndianBytes 16 (BitVec.ofNat 128 i) := by
  have h128 : i % 2 ^ 128 = i := Nat.mod_eq_of_lt (by omega)
  have hz : ∀ j, 8 ≤ j → UInt8.ofBitVec ((BitVec.ofNat 128 i).extractLsb' (8 * j) 8) = 0 := fun j hj => by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, h128, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl
  apply List.ext_getElem (by simp [u128B, lo8, HashSig.littleEndianBytes])
  intro k h1 h2
  have hk : k < 16 := by simpa [HashSig.littleEndianBytes] using h2
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn]
  simp only [u128B, lo8, List.getElem_append, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range]
  by_cases h8 : k < 8
  · rw [dite_eq_left h8]
    exact (le_byte i 128 k (by omega) (by omega)).symm
  · rw [dite_eq_right h8, hz k (by omega)]
    apply UInt8.toNat_inj.mp
    simp [X86.Sym.byteOf]

/-! ## Digests as numbers -/

theorem littleEndianBytes_inj {k : ℕ} {a b : BitVec (8 * k)}
    (h : HashSig.littleEndianBytes k a = HashSig.littleEndianBytes k b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < k := by omega
  have h1 := congrArg (fun l => l[i / 8]?) h
  simp only [HashSig.littleEndianBytes, List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq] at h1
  have h2 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD (i % 8)) h1
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true,
    Bool.true_and] at h2
  rwa [show 8 * (i / 8) + i % 8 = i by omega] at h2

theorem ofBytes_lo8 (x : BitVec 64) : Nat.ofBytes (lo8 x) = x.toNat := by
  have hx := x.isLt
  simp only [lo8, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append]
  simp only [Nat.ofBytes, List.foldr_cons, List.foldr_nil, X86.Sym.byteOf, UInt8.toNat_ofNat']
  omega

theorem lo8_length (x : BitVec 64) : (lo8 x).length = 8 := by simp [lo8]

/-- **`thD` is the digest of `thB`'s bytes**. -/
theorem thD_eq (inp : List UInt8) :
    X86.Pilot.NewCall0XModel.thD inp = leBits 128 (thB inp) := by
  apply BitVec.eq_of_toNat_eq
  rw [X86.Pilot.NewCall0XModel.thD, X86.Pilot.WotsCodeword.toNat_d, leBits, BitVec.toNat_ofNat,
    X86Bridge.Decode.leNat_eq, thB, X86Bridge.Decode.ofBytes_append, ofBytes_lo8, ofBytes_lo8, lo8_length]
  have h0 := (X86.Model.Keccak.lane (X86.Pilot.HasherModel.keccak256L inp) 0).toBitVec.isLt
  have h1 := (X86.Model.Keccak.lane (X86.Pilot.HasherModel.keccak256L inp) 1).toBitVec.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **`Th(P, A, M)` is the x86 model's `thD`** of its input. -/
theorem th_eq (P : HashSig.PublicParameter) (f : LeanXmss.TweakFields) (payload : List UInt8) :
    Id.run (LeanXmss.th (m := Id) LeanVM.Semantics.keccakF1600 P f payload) =
      X86.Pilot.NewCall0XModel.thD (LeanXmss.thInput P f payload) := by
  rw [thD_eq]
  apply littleEndianBytes_inj (k := 16)
  exact (th_bytes P f payload).trans
    (X86Bridge.Wire.littleEndianBytes_leBits 16 _ (by simp [thB, lo8_length])).symm

/-! ## The verification domains -/

theorem thInput_eq (P : HashSig.PublicParameter) (t s hi lo : ℕ) (payload : List UInt8) :
    LeanXmss.thInput P (LeanXmss.tweakFields t s hi lo) payload =
      HashSig.littleEndianBytes 16 P ++ addrT (UInt8.ofNat (t % 32 + 32 * (s % 8))) (BitVec.ofNat 64 hi)
        (BitVec.ofNat 64 lo) ++ payload := by
  rw [LeanXmss.thInput, HashSig.hasherInput, addressBytes_eq]

/-- A chain step's input (`chain_input`): the x86 model's `chStep` over `P`'s bytes. -/
theorem thInput_chain (P : HashSig.PublicParameter) (layer : LeanXmss.Layer) (key : LeanXmss.KeyIndex)
    (step : HashSig.ChainStep) (c : LeanXmss.ChainIndex) (v : HashSig.Digest) :
    LeanXmss.thInput P (LeanXmss.hashDomainFields (.chain layer key step))
        (LeanXmss.Verification.chainPayload c v) =
      HashSig.littleEndianBytes 16 P ++ addrT (UInt8.ofNat (1 + 32 * step.val))
        (X86.Pilot.WotsMessageDigest.layerHi (BitVec.ofNat 64 layer.val)) (BitVec.ofNat 64 key.val) ++
        HashSig.littleEndianBytes 16 v ++ u128B c.val := by
  have hs : step.val < 3 := step.isLt
  have hc : c.val < 58 := c.isLt
  rw [LeanXmss.hashDomainFields, thInput_eq, layerHi_eq, LeanXmss.Verification.chainPayload,
    u128B_eq (by omega), show 1 % 32 + 32 * (step.val % 8) = 1 + 32 * step.val by omega]
  simp only [List.append_assoc]

/-- A key's leaf input (`wots_leaf_hash`). -/
theorem thInput_leaf (P : HashSig.PublicParameter) (layer : LeanXmss.Layer) (key : LeanXmss.KeyIndex)
    (payload : List UInt8) :
    LeanXmss.thInput P (LeanXmss.hashDomainFields (.leaf layer key)) payload =
      HashSig.littleEndianBytes 16 P ++ addrT 2 (X86.Pilot.WotsMessageDigest.layerHi (BitVec.ofNat 64 layer.val))
        (BitVec.ofNat 64 key.val) ++ payload := by
  rw [LeanXmss.hashDomainFields, thInput_eq, layerHi_eq]
  rfl

/-- A bottom node's input (`node`), its index's low 32 bits. -/
theorem thInput_node (P : HashSig.PublicParameter) (level idx : ℕ) (payload : List UInt8) :
    LeanXmss.thInput P (LeanXmss.hashDomainFields (.node LeanXmss.bottomLayer level idx)) payload =
      HashSig.littleEndianBytes 16 P ++ addrT 3 (BitVec.ofNat 64 level) (BitVec.ofNat 64 (idx % 2 ^ 32)) ++
        payload := by
  rw [LeanXmss.hashDomainFields, thInput_eq, addrT_mod]
  rfl

/-- The message digest's input (`message_digest`): the x86 model's `addrMsg`. -/
theorem thInput_message (P : HashSig.PublicParameter) (layer : LeanXmss.Layer) (key : LeanXmss.KeyIndex)
    (payload : List UInt8) :
    LeanXmss.thInput P (LeanXmss.hashDomainFields (.message layer key)) payload =
      HashSig.littleEndianBytes 16 P ++
        X86.Pilot.WotsMessageDigest.addrMsg (X86.Pilot.WotsMessageDigest.layerHi (BitVec.ofNat 64 layer.val))
          (BitVec.ofNat 64 key.val) ++ payload := by
  rw [LeanXmss.hashDomainFields, thInput_eq, layerHi_eq]
  rfl

end X86Bridge.Wit

end
