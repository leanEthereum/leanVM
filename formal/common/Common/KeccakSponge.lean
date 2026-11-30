module

public import Common.DigestBytes
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
import Mathlib.Tactic

/-!
# Keccak-256 block by block

The statement's Keccak-256 over a permutation `π` (`keccak256With`) is EthLib's sponge. The proofs
read it block by block on leanVM's state (`keccak256ByBlocks`): `⌊len/136⌋` whole blocks of `136`
bytes, then the padded last one (`padBlock`), each XORed into the rate as `17` little-endian lanes
and permuted (`absorbBlockWith`), from the zero state; the digest is the first four lanes. The two
are equal, in any lawful monad (`keccak256With_eq_byBlocks`), through EthLib's absorbing phase
(`byBlocks_eq_ethLib`).
-/

@[expose] public section

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Semantics

end LeanVM.Protocol.KeccakHash

namespace LeanVM.Rpm

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ## A lane and its bytes -/

theorem or_mul_two_pow {a n : ℕ} (b : ℕ) (ha : a < 2 ^ n) : a ||| b * 2 ^ n = a + b * 2 ^ n := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt ha]; ring

theorem bytes8_or {x0 x1 x2 x3 x4 x5 x6 x7 : ℕ} (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256)
    (h3 : x3 < 256) (h4 : x4 < 256) (h5 : x5 < 256) (h6 : x6 < 256) (h7 : x7 < 256) :
    (x0 % 18446744073709551616 ||| x1 * 256 % 18446744073709551616 |||
      x2 * 65536 % 18446744073709551616 ||| x3 * 16777216 % 18446744073709551616 |||
      x4 * 4294967296 % 18446744073709551616 ||| x5 * 1099511627776 % 18446744073709551616 |||
      x6 * 281474976710656 % 18446744073709551616 |||
      x7 * 72057594037927936 % 18446744073709551616) =
    (x0 + 256 * (x1 + 256 * (x2 + 256 * (x3 + 256 * (x4 + 256 * (x5 + 256 * (x6 + 256 * x7))))))) %
      18446744073709551616 := by
  rw [Nat.mod_eq_of_lt (by omega : x0 < _), Nat.mod_eq_of_lt (by omega : x1 * 256 < _),
    Nat.mod_eq_of_lt (by omega : x2 * 65536 < _), Nat.mod_eq_of_lt (by omega : x3 * 16777216 < _),
    Nat.mod_eq_of_lt (by omega : x4 * 4294967296 < _),
    Nat.mod_eq_of_lt (by omega : x5 * 1099511627776 < _),
    Nat.mod_eq_of_lt (by omega : x6 * 281474976710656 < _),
    Nat.mod_eq_of_lt (by omega : x7 * 72057594037927936 < _), Nat.mod_eq_of_lt (by omega)]
  rw [show (256 : ℕ) = 2 ^ 8 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (65536 : ℕ) = 2 ^ 16 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (16777216 : ℕ) = 2 ^ 24 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (4294967296 : ℕ) = 2 ^ 32 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (1099511627776 : ℕ) = 2 ^ 40 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (281474976710656 : ℕ) = 2 ^ 48 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (72057594037927936 : ℕ) = 2 ^ 56 by rfl, or_mul_two_pow _ (by omega)]
  ring

/-- The 64-bit word of eight little-endian bytes. -/
def bytesLane (b : List UInt8) : UInt64 :=
  UInt64.ofNat ((List.range 8).foldr (fun i acc ↦ (b.getD i 0).toNat + 256 * acc) 0)

theorem wordBytes_len (w : UInt64) : (wordBytes w).length = 8 := rfl

/-- A lane is read back from the head of its eight bytes. -/
theorem bytesLane_wordBytes_append (w : UInt64) (rest : List UInt8) :
    bytesLane (wordBytes w ++ rest) = w := by
  apply UInt64.toNat_inj.mp
  have hw := w.toNat_lt
  simp only [bytesLane, wordBytes, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, List.foldr_cons,
    List.foldr_nil, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]
  norm_num
  omega

/-- `littleEndianLane` reads the eight bytes from `8i` as `bytesLane` does. -/
theorem leLane_eq_bytesLane (bs : List UInt8) (i : ℕ) :
    littleEndianLane bs i = bytesLane (bs.drop (8 * i)) := by
  apply UInt64.toNat_inj.mp
  have hb : ∀ k, (bs[8 * i + k]?.getD 0).toNat < 256 := fun k ↦ UInt8.toNat_lt _
  have e : ∀ k, (bs.drop (8 * i)).getD k 0 = bs.getD (8 * i + k) 0 := fun k ↦ by
    simp [List.getD_eq_getElem?_getD]
  simp only [littleEndianLane, bytesLane, e, List.range_succ, List.range_zero, List.nil_append,
    List.foldl_append, List.foldr_append, List.foldl_cons, List.foldl_nil, List.foldr_cons,
    List.foldr_nil, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    List.getD_eq_getElem?_getD, UInt64.zero_or]
  have h0 := hb 0
  simp only [Nat.add_zero] at h0
  have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  have h6 := hb 6; have h7 := hb 7
  generalize (bs[8 * i]?.getD 0).toNat = x0 at *
  generalize (bs[8 * i + 1]?.getD 0).toNat = x1 at *
  generalize (bs[8 * i + 2]?.getD 0).toNat = x2 at *
  generalize (bs[8 * i + 3]?.getD 0).toNat = x3 at *
  generalize (bs[8 * i + 4]?.getD 0).toNat = x4 at *
  generalize (bs[8 * i + 5]?.getD 0).toNat = x5 at *
  generalize (bs[8 * i + 6]?.getD 0).toNat = x6 at *
  generalize (bs[8 * i + 7]?.getD 0).toNat = x7 at *
  simp only [Nat.shiftLeft_eq, Nat.mul_zero, Nat.add_zero]
  norm_num
  exact bytes8_or h0 h1 h2 h3 h4 h5 h6 h7

/-- The bytes of `bytesLane b` are the first eight of `b`, missing ones `0`. -/
theorem wordBytes_bytesLane (b : List UInt8) :
    wordBytes (bytesLane b) = (List.range 8).map fun k ↦ b.getD k 0 := by
  have hb : ∀ k, (b.getD k 0).toNat < 256 := fun k ↦ UInt8.toNat_lt _
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
  have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  simp only [wordBytes, bytesLane, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;>
    generalize (b.getD 0 0).toNat = x0 at * <;>
    generalize (b.getD 1 0).toNat = x1 at * <;>
    generalize (b.getD 2 0).toNat = x2 at * <;>
    generalize (b.getD 3 0).toNat = x3 at * <;>
    generalize (b.getD 4 0).toNat = x4 at * <;>
    generalize (b.getD 5 0).toNat = x5 at * <;>
    generalize (b.getD 6 0).toNat = x6 at * <;>
    generalize (b.getD 7 0).toNat = x7 at * <;>
    norm_num <;> omega

/-- The bytes of `littleEndianLane bs i` are bytes `8i` to `8i + 7` of `bs`, missing ones `0`. -/
theorem wordBytes_leLane (bs : List UInt8) (i : ℕ) :
    wordBytes (littleEndianLane bs i) = (List.range 8).map fun k ↦ bs.getD (8 * i + k) 0 := by
  rw [leLane_eq_bytesLane, wordBytes_bytesLane]
  refine List.map_congr_left fun k _ ↦ ?_
  simp [List.getD_eq_getElem?_getD]

/-! ## Lists of lanes and their bytes -/

/-- The bytes of a list of lanes, each little-endian. -/
def lanesBytes (l : List UInt64) : List UInt8 := l.flatMap wordBytes

@[simp] theorem lanesBytes_nil : lanesBytes [] = [] := rfl

@[simp] theorem lanesBytes_cons (a : UInt64) (l : List UInt64) :
    lanesBytes (a :: l) = wordBytes a ++ lanesBytes l := rfl

@[simp] theorem length_lanesBytes (l : List UInt64) : (lanesBytes l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, wordBytes_len]; ring

theorem drop_lanesBytes (l : List UInt64) (i : ℕ) :
    (lanesBytes l).drop (8 * i) = lanesBytes (l.drop i) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [lanesBytes_cons, show 8 * (i + 1) = 8 + 8 * i by ring, ← List.drop_drop,
        List.drop_left' (wordBytes_len a), ih, List.drop_succ_cons]

theorem leLane_lanesBytes (l : List UInt64) (i : ℕ) (hi : i < l.length) :
    littleEndianLane (lanesBytes l) i = l[i] := by
  rw [leLane_eq_bytesLane, drop_lanesBytes, List.drop_eq_getElem_cons hi, lanesBytes_cons,
    bytesLane_wordBytes_append]

end LeanVM.Rpm

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Semantics

/-! ### The sponge, block by block -/

/-- The rate is EthLib's. -/
theorem rate_eq : rate = EthLib.Cryptography.Hash.Keccak.RATE_256 := rfl

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Absorb one block of `136` bytes with the permutation `π`: XOR its `17` lanes into the rate,
then permute. -/
def absorbBlockWith (state : KeccakState) (block : List UInt8) : m KeccakState :=
  π (Vector.ofFn fun i ↦
    if i.val < 17 then Keccak.lane state i ^^^ littleEndianLane block i else Keccak.lane state i)

/-- The last block: the remaining `0` to `135` bytes, `padFirst` after them, zeros, and `padLast`
XORed into the block's last byte (one byte `0x81` when `135` bytes remain). -/
def padBlock (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ padFirst)).modify (rate - 1) (· ^^^ padLast)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks of `136` bytes, then the
padded last block, which holds the remaining `0` to `135` bytes. -/
def absorbWith : (wholeBlockCount : ℕ) → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockWith π state (padBlock data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    absorbWith wholeBlockCount state (data.drop rate)

/-- Keccak-256 over `π`, block by block: `⌊len/136⌋` whole blocks, then the padded last one, from
the zero state; the digest is the first four lanes. -/
def keccak256ByBlocks (data : List UInt8) : m Digest256 := do
  let state ← absorbWith π (data.length / rate) (Vector.replicate 25 0) data
  pure #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3]

end With

/-! ### Block by block is EthLib's sponge -/

open EthLib.Cryptography.Hash.Keccak (Internal.laneAt Internal.absorbBlock Internal.absorbBlocks
  Internal.blockLane pad)

/-- A lane read from a byte string that a list holds is leanVM's little-endian lane. -/
theorem laneAt_mk (l : List UInt8) (i : ℕ) :
    Internal.laneAt ⟨l.toArray⟩ (8 * i) = littleEndianLane l i := by
  have e : ∀ k, EthLib.Base.byteAtOrZero (ByteArray.mk l.toArray) k = l.getD k 0 := fun k ↦ by
    rw [EthLib.Base.byteAtOrZero_eq_getD]; simp
  simp only [Internal.laneAt, littleEndianLane, e, List.range_succ, List.range_zero,
    List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil, UInt64.zero_or]
  simp

/-- Absorbing a block into EthLib's state is leanVM's XOR of its lanes into the rate. -/
theorem stateOfEthLib_absorbBlock (s : KeccakState) (read : ℕ → UInt64) (start : ℕ)
    (block : List UInt8) (h : ∀ i < 17, read (start + 8 * i) = littleEndianLane block i) :
    stateOfEthLib (Internal.absorbBlock 136 (stateToEthLib s) read start) =
      Vector.ofFn fun i : Fin 25 ↦
        if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i := by
  have key : ∀ i : ℕ, Internal.blockLane 136 read start i =
      if i < 17 then littleEndianLane block i else 0 := by
    intro i
    unfold Internal.blockLane
    by_cases hi : i < 17
    · simp only [hi, show 8 * i + 8 ≤ 136 by omega, ite_true]
      exact h i hi
    · simp only [hi, show ¬ 8 * i + 8 ≤ 136 by omega, ite_false]
  apply Vector.ext
  intro i hi
  interval_cases i <;>
    simp [stateOfEthLib, Internal.absorbBlock, stateToEthLib, Keccak.lane, key]

/-- A byte of the padded last block, by position. -/
theorem getD_padBlock (r : List UInt8) (h : r.length < 136) (j : ℕ) (hj : j < 136) :
    (padBlock r).getD j 0 =
      ((if j < r.length then r.getD j 0 else 0) ^^^ (if r.length = j then 0x01 else 0)) ^^^
        (if 135 = j then 0x80 else 0) := by
  simp only [padBlock, rate, padFirst, padLast, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases h1 : j < r.length
  · simp [List.getElem?_append_left h1, h1, show r.length ≠ j by omega,
      show 135 ≠ j by omega]
  · rw [List.getElem?_append_right (by omega)]
    simp only [List.getElem?_replicate, show j - r.length < 136 - r.length by omega, ite_true]
    by_cases h2 : r.length = j <;> by_cases h3 : 135 = j <;> simp [h1, h2, h3]

/-- The bytes of the padded last block are those of EthLib's padded message. -/
theorem getD_padBlock_eq_pad (data : List UInt8) (j : ℕ) (hj : j < 136) :
    (padBlock (data.drop (136 * (data.length / 136)))).getD j 0 =
      EthLib.Base.byteAtOrZero (pad 136 ⟨data.toArray⟩) (136 * (data.length / 136) + j) := by
  set r := data.drop (136 * (data.length / 136)) with hr
  have hrl : r.length = data.length % 136 := by rw [hr, List.length_drop]; omega
  have hlt : r.length < 136 := by omega
  rw [getD_padBlock r hlt j hj]
  have hd : r.getD j 0 = data.getD (136 * (data.length / 136) + j) 0 := by
    simp [hr, List.getD_eq_getElem?_getD]
  by_cases h1 : j < r.length
  · rw [EthLib.Cryptography.Hash.Keccak.byteAtOrZero_pad_of_lt _ (by simp; omega),
      EthLib.Base.byteAtOrZero_eq_getD]
    simp only [h1, ite_true, show r.length ≠ j by omega, show 135 ≠ j by omega, ite_false,
      UInt8.xor_zero]
    simpa [List.getD_eq_getElem?_getD, h1] using hd
  · rw [EthLib.Cryptography.Hash.Keccak.byteAtOrZero_pad_of_le _ (by simp; omega)]
    simp only [ByteArray.size, List.size_toArray, EthLib.Cryptography.Hash.Keccak.paddingByte]
    have e : 136 * (data.length / 136) + j - data.length = j - r.length := by omega
    have e2 : 136 - data.length % 136 = 136 - r.length := by omega
    have c1 : (j - r.length = 0) = (r.length = j) := propext (by omega)
    have c2 : (j - r.length + 1 = 136 - r.length) = (135 = j) := propext (by omega)
    have hlt' : j - r.length < 136 - r.length := by omega
    have hg : r.getD j 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show r.length ≤ j by omega)]
    rw [e, e2]
    simp only [h1, hlt', hg, c1, c2, ite_true, ite_false, UInt8.zero_xor]
    by_cases h2 : r.length = j <;> by_cases h3 : 135 = j <;> simp [h2, h3]

/-- The digest's bytes are those of the first four lanes of EthLib's state. -/
theorem digest_toBytes_eq (st : KeccakState) :
    Digest256.toBytes #v[Keccak.lane st 0, Keccak.lane st 1, Keccak.lane st 2, Keccak.lane st 3] =
      EthLib.Cryptography.Hash.Keccak.Internal.squeeze256 (stateToEthLib st) := by
  apply Vector.ext
  intro j hj
  interval_cases j <;>
    simp [Digest256.toBytes, KeccakHash.digestBytes, KeccakHash.wordBytes,
      EthLib.Cryptography.Hash.Keccak.Internal.squeeze256,
      EthLib.Cryptography.Hash.Keccak.Internal.squeezeLanes256,
      EthLib.Cryptography.Hash.Keccak.Lanes4.bytes, stateToEthLib, Keccak.lane, List.range_succ]

/-- A whole block of the message reads the same lanes from leanVM's block and from `P`. -/
theorem leLane_take_drop (data : List UInt8) (k : ℕ) (hk : 136 * k + 136 ≤ data.length)
    (i : ℕ) (hi : i < 17) :
    littleEndianLane ((data.drop (136 * k)).take 136) i =
      Internal.laneAt (pad 136 ⟨data.toArray⟩) (136 * k + 8 * i) := by
  rw [← laneAt_mk]
  refine EthLib.Cryptography.Hash.Keccak.laneAt_congr fun t ht ↦ ?_
  rw [EthLib.Cryptography.Hash.Keccak.byteAtOrZero_pad_of_lt _ (by simp; omega),
    EthLib.Base.byteAtOrZero_eq_getD, EthLib.Base.byteAtOrZero_eq_getD]
  simp [List.getElem?_drop, show 8 * i + t < 136
    by omega, show 136 * k + (8 * i + t) = 136 * k + 8 * i + t by omega]

/-- The padded last block reads the same lanes as `P`. -/
theorem leLane_padBlock (data : List UInt8) (i : ℕ) (hi : i < 17) :
    littleEndianLane (padBlock (data.drop (136 * (data.length / 136)))) i =
      Internal.laneAt (pad 136 ⟨data.toArray⟩) (136 * (data.length / 136) + 8 * i) := by
  rw [← laneAt_mk]
  refine EthLib.Cryptography.Hash.Keccak.laneAt_congr fun t ht ↦ ?_
  rw [EthLib.Base.byteAtOrZero_eq_getD, show 136 * (data.length / 136) + 8 * i + t =
    136 * (data.length / 136) + (8 * i + t) by omega, ← getD_padBlock_eq_pad _ _ (by omega)]
  simp

/-- leanVM's absorbing, block by block, is EthLib's, from block `k` of the padded message. -/
theorem absorbWith_eq_absorbBlocks {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (data : List UInt8) (n : ℕ) :
    ∀ (k : ℕ), k + n = data.length / 136 → ∀ s : KeccakState,
      stateToEthLib <$> absorbWith π n s (data.drop (136 * k)) =
        Internal.absorbBlocks (fun S ↦ stateToEthLib <$> π (stateOfEthLib S)) 136
          (Internal.laneAt (pad 136 ⟨data.toArray⟩)) (n + 1) (136 * k) (stateToEthLib s) := by
  induction n with
  | zero =>
    intro k hk s
    obtain rfl : k = data.length / 136 := by omega
    simp only [absorbWith, absorbBlockWith, Internal.absorbBlocks, bind_pure]
    rw [stateOfEthLib_absorbBlock s _ _ (padBlock (data.drop (136 * (data.length / 136))))
        (fun i hi ↦ (leLane_padBlock data i hi).symm)]
  | succ n ih =>
    intro k hk s
    have hk' : 136 * k + 136 ≤ data.length := by omega
    rw [absorbWith, Internal.absorbBlocks, map_bind, bind_map_left,
      show (data.drop (136 * k)).take rate = (data.drop (136 * k)).take 136 from rfl]
    rw [absorbBlockWith, stateOfEthLib_absorbBlock s _ _ ((data.drop (136 * k)).take 136)
      (fun i hi ↦ (leLane_take_drop data k hk' i hi).symm)]
    refine bind_congr fun t ↦ ?_
    have := ih (k + 1) (by omega) t
    rw [show 136 * (k + 1) = 136 * k + 136 by ring, ← List.drop_drop] at this
    exact this

/-- **Keccak-256 block by block is EthLib's**, over `π` carried to EthLib's layout. -/
theorem byBlocks_eq_ethLib {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (data : List UInt8) :
    Digest256.toBytes <$> keccak256ByBlocks π data =
      EthLib.Cryptography.Hash.Keccak.keccak256With
        (fun s ↦ stateToEthLib <$> π (stateOfEthLib s)) ⟨data.toArray⟩ := by
  have h := absorbWith_eq_absorbBlocks π data (data.length / 136) 0 (by omega)
    (Vector.replicate 25 0)
  rw [EthLib.Cryptography.Hash.Keccak.keccak256With_eq_squeeze256,
    EthLib.Cryptography.Hash.Keccak.spongeAbsorb_eq, EthLib.Cryptography.Hash.Keccak.blockCount,
    show (⟨data.toArray⟩ : ByteArray).size = data.length by simp [ByteArray.size],
    keccak256ByBlocks]
  simp only [show EthLib.Cryptography.Hash.Keccak.RATE_256 = 136 from rfl,
    show rate = 136 from rfl]
  rw [List.drop_zero, Nat.mul_zero] at h
  rw [← show stateToEthLib (Vector.replicate 25 0) = EthLib.Cryptography.Hash.Keccak.State.zero
    from rfl, ← h]
  simp only [bind_pure_comp, Functor.map_map]
  exact congrArg (· <$> _) (funext digest_toBytes_eq)

/-- A digest's bytes, read back as four words, are the digest. -/
theorem ofFn_littleEndianLane_toBytes (d : Digest256) :
    (Vector.ofFn fun i : Fin 4 ↦ littleEndianLane (Digest256.toBytes d).toList i) = d := by
  have e : (Digest256.toBytes d).toList = LeanVM.Rpm.lanesBytes d.toList := by
    simp [Digest256.toBytes, digestBytes, LeanVM.Rpm.lanesBytes]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn, e, LeanVM.Rpm.leLane_lanesBytes _ _ (by simpa using hi)]
  simp

/-- **The statement's Keccak-256 is Keccak-256 block by block**, over any `π` in any lawful
monad. -/
theorem keccak256With_eq_byBlocks {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (data : List UInt8) :
    keccak256With π data = keccak256ByBlocks π data := by
  have h := byBlocks_eq_ethLib π data
  simp only [keccak256With, bind_pure_comp]
  rw [← h]
  show (fun a : Vector UInt8 32 ↦ Vector.ofFn fun i : Fin 4 ↦ littleEndianLane a.toList i) <$>
      (Digest256.toBytes <$> keccak256ByBlocks π data) = _
  rw [Functor.map_map]
  simp only [ofFn_littleEndianLane_toBytes, id_map']

/-- **The statement's Keccak-256 over `π` is EthLib's**, its digest's bytes those of EthLib's. -/
theorem keccak256With_eq_ethLib {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (data : List UInt8) :
    Digest256.toBytes <$> keccak256With π data =
      EthLib.Cryptography.Hash.Keccak.keccak256With
        (fun s ↦ stateToEthLib <$> π (stateOfEthLib s)) ⟨data.toArray⟩ := by
  rw [keccak256With_eq_byBlocks, byBlocks_eq_ethLib]

/-- Keccak-256 over a function in `Id`, block by block. -/
theorem keccak256With_id (f : KeccakState → KeccakState) (data : List UInt8) :
    keccak256With (m := Id) (fun s ↦ pure (f s)) data =
      pure ((fun state : KeccakState ↦
        #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3])
        (absorbWith (m := Id) (fun s ↦ pure (f s)) (data.length / rate) (Vector.replicate 25 0)
          data)) := by
  rw [keccak256With_eq_byBlocks]
  rfl

end LeanVM.Protocol.KeccakHash

end
