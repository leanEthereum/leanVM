module

public import Statement.HashSignatures

/-!
# Keccak-256 on lanes

Keccak-256 of the little-endian bytes of a list of words is the sponge over the words padded to
blocks of 17 lanes (`keccak256_wordsBytes`); the hash `H` of leanXMSS and leanSPHINCS truncated to
16 bytes is the digest's first two lanes (`truncateHash_keccakHash`).
-/

@[expose] public section

namespace LeanCircuitFormal.Hash

open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (keccak256 wordBytes digestBytes absorbWith littleEndianLane
  padBlock rate padFirst padLast)

/-- The little-endian bytes of a list of words. -/
def wordsBytes (ws : List UInt64) : List UInt8 := ws.flatMap wordBytes

/-- A state's first four lanes: a Keccak-256 digest. -/
def digestOf (s : KeccakState) : Digest256 :=
  #v[LeanVM.Semantics.Keccak.lane s 0, LeanVM.Semantics.Keccak.lane s 1,
    LeanVM.Semantics.Keccak.lane s 2, LeanVM.Semantics.Keccak.lane s 3]

/-- Keccak-256's padding of a word stream to whole blocks of 17 lanes: `1` in the first lane after
the words, `2^63` XORed into the last block's last lane. -/
def padWords (ws : List UInt64) : List UInt64 :=
  let total := 17 * (ws.length / 17 + 1)
  (List.range total).map fun l ↦
    ws.getD l 0 ^^^ (if l = ws.length then 1 else 0) ^^^
      (if l = total - 1 then 0x8000000000000000 else 0)

/-- XOR a block's 17 lanes into the rate, then permute. -/
def absorbLanes (s : KeccakState) (blk : Nat → UInt64) : KeccakState :=
  keccakF1600 (Vector.ofFn fun i ↦
    if i.val < 17 then LeanVM.Semantics.Keccak.lane s i ^^^ blk i
    else LeanVM.Semantics.Keccak.lane s i)

/-- The sponge's state after absorbing `b` blocks of the padded stream. -/
def spongeState (ws : List UInt64) : Nat → KeccakState
  | 0 => Vector.replicate 25 0
  | b + 1 => absorbLanes (spongeState ws b) fun l ↦ (padWords ws).getD (17 * b + l) 0

/-! ### Bytes of words -/

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := rfl

theorem wordsBytes_cons (a : UInt64) (l : List UInt64) :
    wordsBytes (a :: l) = wordBytes a ++ wordsBytes l := List.flatMap_cons

theorem length_wordsBytes (l : List UInt64) : (wordsBytes l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [wordsBytes_cons, List.length_append, ih, wordBytes_length, List.length_cons]; omega

theorem getElem?_wordsBytes (l : List UInt64) (j : ℕ) :
    (wordsBytes l)[j]? = l[j / 8]?.map fun w ↦ (w >>> (8 * (j % 8)).toUInt64).toUInt8 := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
    rw [wordsBytes_cons]
    by_cases hj : j < 8
    · rw [List.getElem?_append_left (by rw [wordBytes_length]; exact hj), Nat.div_eq_of_lt hj,
        Nat.mod_eq_of_lt hj]
      simp [wordBytes, hj]
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 8 := ⟨j - 8, by omega⟩
      rw [List.getElem?_append_right (by rw [wordBytes_length]; omega), wordBytes_length,
        Nat.add_sub_cancel, ih, Nat.add_div_right _ (by omega), Nat.add_mod_right,
        List.getElem?_cons_succ]

theorem getElem_wordsBytes (l : List UInt64) (j : ℕ) (h : j < (wordsBytes l).length) :
    (wordsBytes l)[j] =
      (l[j / 8]'(by rw [length_wordsBytes] at h; omega) >>> (8 * (j % 8)).toUInt64).toUInt8 := by
  have e := getElem?_wordsBytes l j
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by rw [length_wordsBytes] at h; omega)]
    at e
  exact Option.some_injective _ e

theorem getD_wordsBytes (l : List UInt64) (i k : ℕ) (hk : k < 8) :
    (wordsBytes l).getD (8 * i + k) 0 = (l.getD i 0 >>> (8 * k).toUInt64).toUInt8 := by
  rw [List.getD_eq_getElem?_getD, getElem?_wordsBytes, show (8 * i + k) / 8 = i by omega,
    show (8 * i + k) % 8 = k by omega, List.getD_eq_getElem?_getD]
  cases l[i]? <;> simp [UInt64.zero_shiftRight]

theorem take_wordsBytes (l : List UInt64) (i : ℕ) :
    (wordsBytes l).take (8 * i) = wordsBytes (l.take i) := by
  induction l generalizing i with
  | nil => simp [wordsBytes]
  | cons a l ih =>
    cases i with
    | zero => simp [wordsBytes]
    | succ i =>
      rw [wordsBytes_cons, List.take_append, wordBytes_length,
        List.take_of_length_le (by rw [wordBytes_length]; omega),
        show 8 * (i + 1) - 8 = 8 * i by omega, ih, List.take_succ_cons, wordsBytes_cons]

theorem drop_wordsBytes (l : List UInt64) (i : ℕ) :
    (wordsBytes l).drop (8 * i) = wordsBytes (l.drop i) := by
  induction l generalizing i with
  | nil => simp [wordsBytes]
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [wordsBytes_cons, List.drop_append, wordBytes_length,
        List.drop_of_length_le (by rw [wordBytes_length]; omega),
        show 8 * (i + 1) - 8 = 8 * i by omega, ih, List.drop_succ_cons, List.nil_append]

theorem toNat_shiftAmount (k : ℕ) (hk : k < 8) : (8 * k).toUInt64.toNat % 64 = 8 * k := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- Byte `k` of a word. -/
theorem toNat_byte (w : UInt64) (k : ℕ) (hk : k < 8) :
    (w >>> (8 * k).toUInt64).toUInt8.toNat = w.toNat / 2 ^ (8 * k) % 2 ^ 8 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, toNat_shiftAmount k hk,
    Nat.shiftRight_eq_div_pow]

theorem or_mul_two_pow {a n : ℕ} (b : ℕ) (ha : a < 2 ^ n) : a ||| b * 2 ^ n = a + b * 2 ^ n := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt ha]; ring

/-- ORing a word's low `n` bytes back in place gives its low `8n` bits. -/
theorem toNat_foldl_bytes (w : UInt64) : ∀ n ≤ 8,
    ((List.range n).foldl (fun acc k ↦ acc |||
      ((w >>> (8 * k).toUInt64).toUInt8.toUInt64 <<< (8 * k).toUInt64)) 0).toNat =
      w.toNat % 2 ^ (8 * n)
  | 0, _ => by rw [List.range_zero, List.foldl_nil, Nat.mul_zero, pow_zero, Nat.mod_one]; rfl
  | n + 1, hn => by
    have hb : w.toNat / 2 ^ (8 * n) % 2 ^ 8 * 2 ^ (8 * n) < 2 ^ 64 :=
      calc _ < 2 ^ 8 * 2 ^ (8 * n) :=
            mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
        _ = 2 ^ (8 * n + 8) := by rw [← pow_add, Nat.add_comm]
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, UInt64.toNat_or,
      toNat_foldl_bytes w n (by omega), UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      toNat_byte w n (by omega), toNat_shiftAmount n (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hb, or_mul_two_pow _ (Nat.mod_lt _ (by positivity)),
      show 8 * (n + 1) = 8 * n + 8 by ring, pow_add, Nat.mod_mul]
    ring

theorem littleEndianLane_wordsBytes (l : List UInt64) (i : ℕ) :
    littleEndianLane (wordsBytes l) i = l.getD i 0 := by
  unfold littleEndianLane
  rw [List.foldl_ext _ _ _ fun acc k hk ↦ by rw [getD_wordsBytes l i k (List.mem_range.mp hk)]]
  exact UInt64.toNat_inj.mp (by
    rw [toNat_foldl_bytes _ 8 le_rfl, Nat.mod_eq_of_lt (b := 2 ^ (8 * 8)) (UInt64.toNat_lt _)])

/-! ### The padding -/

theorem getD_padWords (ws : List UInt64) (j : ℕ) :
    (padWords ws).getD j 0 = if j < 17 * (ws.length / 17 + 1) then
      ws.getD j 0 ^^^ (if j = ws.length then 1 else 0) ^^^
        (if j = 17 * (ws.length / 17 + 1) - 1 then 0x8000000000000000 else 0) else 0 := by
  simp only [padWords]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hj : j < 17 * (ws.length / 17 + 1)
  · rw [List.getElem?_range hj]; simp only [hj, ↓reduceIte]; rfl
  · rw [List.getElem?_eq_none (by simpa using hj)]; simp only [hj, ↓reduceIte]; rfl

theorem getD_padWords_drop (ws : List UInt64) (h : 17 ≤ ws.length) (j : ℕ) :
    (padWords ws).getD (17 + j) 0 = (padWords (ws.drop 17)).getD j 0 := by
  rw [getD_padWords, getD_padWords, List.length_drop, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_drop,
    show (ws.length - 17) / 17 = ws.length / 17 - 1 by omega]
  split_ifs <;> first | rfl | omega

theorem getElem?_append_replicate (bs : List UInt8) (n j : ℕ) (hj : j < bs.length + n) :
    (bs ++ List.replicate n 0)[j]? = some (bs.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_replicate, List.getElem?_eq_none (by omega)]
    simp only [show j - bs.length < n by omega, ↓reduceIte]; rfl

theorem byte_one (k : ℕ) (hk : k < 8) :
    ((1 : UInt64) >>> (8 * k).toUInt64).toUInt8 = if k = 0 then 1 else 0 := by
  interval_cases k <;> rfl

theorem byte_top (k : ℕ) (hk : k < 8) :
    ((0x8000000000000000 : UInt64) >>> (8 * k).toUInt64).toUInt8 = if k = 7 then 0x80 else 0 := by
  interval_cases k <;> rfl

/-- The last block of fewer than 17 words, padded, is the padded words. -/
theorem padBlock_wordsBytes (ws : List UInt64) (h : ws.length < 17) :
    padBlock (wordsBytes ws) = wordsBytes (padWords ws) := by
  apply List.ext_getElem?
  intro j
  rw [getElem?_wordsBytes]
  simp only [padBlock, rate, padFirst, padLast, List.getElem?_modify, length_wordsBytes, padWords,
    Nat.div_eq_of_lt h, List.getElem?_map]
  by_cases hj : j < 136
  · obtain ⟨q, k, hk, rfl⟩ : ∃ q k, k < 8 ∧ j = 8 * q + k := ⟨j / 8, j % 8, by omega, by omega⟩
    rw [List.getElem?_range (by omega), show (8 * q + k) / 8 = q by omega,
      show (8 * q + k) % 8 = k by omega,
      getElem?_append_replicate _ _ _ (by rw [length_wordsBytes]; omega), getD_wordsBytes _ _ _ hk]
    simp only [Option.map_eq_map, Option.map_some, UInt64.shiftRight_xor, UInt64.toUInt8_xor,
      Option.some.injEq, apply_ite (fun x : UInt64 ↦ (x >>> (8 * k).toUInt64).toUInt8),
      byte_one k hk, byte_top k hk, UInt64.zero_shiftRight]
    split_ifs <;> first | omega | simp only [UInt64.toUInt8_ofNat, UInt8.xor_zero]
  · rw [List.getElem?_eq_none (by simp [length_wordsBytes]; omega),
      List.getElem?_eq_none (by simp; omega)]
    rfl

/-! ### The sponge -/

/-- The sponge from the state `s` over the lane stream `f`, after `b` blocks. -/
def absorbFrom (s : KeccakState) (f : ℕ → UInt64) : ℕ → KeccakState
  | 0 => s
  | b + 1 => absorbLanes (absorbFrom s f b) fun l ↦ f (17 * b + l)

theorem spongeState_eq (ws : List UInt64) :
    ∀ b, spongeState ws b = absorbFrom (Vector.replicate 25 0) (fun j ↦ (padWords ws).getD j 0) b
  | 0 => rfl
  | b + 1 => by rw [spongeState, absorbFrom, spongeState_eq ws b]

theorem absorbFrom_succ (s : KeccakState) (f : ℕ → UInt64) :
    ∀ b, absorbFrom s f (b + 1) = absorbFrom (absorbLanes s f) (fun j ↦ f (17 + j)) b
  | 0 => by simp only [absorbFrom, Nat.mul_zero, Nat.zero_add]
  | b + 1 => by
    rw [absorbFrom, absorbFrom_succ s f b, absorbFrom]
    simp only [Nat.mul_add, Nat.mul_one, Nat.add_comm 17, Nat.add_assoc]

theorem absorbLanes_congr (s : KeccakState) {f g : ℕ → UInt64} (h : ∀ l < 17, f l = g l) :
    absorbLanes s f = absorbLanes s g := by
  refine congrArg keccakF1600 (Vector.ext fun i hi ↦ ?_)
  simp only [Vector.getElem_ofFn]
  split_ifs with hi
  · rw [h _ hi]
  · rfl

/-- Keccak-f[1600] in `Id`. -/
abbrev permId : KeccakState → Id KeccakState := fun s ↦ pure (keccakF1600 s)

theorem absorbWith_zero (s : KeccakState) (data : List UInt8) :
    absorbWith permId 0 s data = absorbLanes s (littleEndianLane (padBlock data)) := rfl

theorem absorbWith_succ (n : ℕ) (s : KeccakState) (data : List UInt8) :
    absorbWith permId (n + 1) s data =
      absorbWith permId n (absorbLanes s (littleEndianLane (data.take (8 * 17))))
        (data.drop (8 * 17)) :=
  rfl

/-- Absorbing the bytes of words is the sponge over the padded words. -/
theorem absorbWith_wordsBytes : ∀ (n : ℕ) (ws : List UInt64) (s : KeccakState),
    ws.length / 17 = n →
      absorbWith permId n s (wordsBytes ws) = absorbFrom s (fun j ↦ (padWords ws).getD j 0) (n + 1)
  | 0, ws, s, h => by
    rw [absorbWith_zero, padBlock_wordsBytes ws (by omega), absorbFrom, absorbFrom]
    refine absorbLanes_congr s fun l _ ↦ ?_
    rw [littleEndianLane_wordsBytes, Nat.mul_zero, Nat.zero_add]
  | n + 1, ws, s, h => by
    have hl : 17 ≤ ws.length := by omega
    have e1 : absorbLanes s (littleEndianLane (wordsBytes (ws.take 17))) =
        absorbLanes s fun j ↦ (padWords ws).getD j 0 := by
      refine absorbLanes_congr s fun l hl' ↦ ?_
      rw [littleEndianLane_wordsBytes, getD_padWords, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hl', ← List.getD_eq_getElem?_getD]
      split_ifs <;> first | omega | simp only [UInt64.xor_zero]
    have e2 : (fun j ↦ (padWords (ws.drop 17)).getD j 0) = fun j ↦ (padWords ws).getD (17 + j) 0 :=
      funext fun j ↦ (getD_padWords_drop ws hl j).symm
    rw [absorbWith_succ, take_wordsBytes, drop_wordsBytes,
      absorbWith_wordsBytes n (ws.drop 17) _ (by rw [List.length_drop]; omega),
      absorbFrom_succ s _ (n + 1), e1, e2]

theorem keccak256_eq (data : List UInt8) :
    keccak256 data =
      digestOf (absorbWith permId (data.length / rate) (Vector.replicate 25 0) data) :=
  rfl

/-- **Keccak-256 on words**: the first four lanes of the sponge over the padded words. -/
theorem keccak256_wordsBytes (ws : List UInt64) :
    keccak256 (wordsBytes ws) = digestOf (spongeState ws (ws.length / 17 + 1)) := by
  have hn : (wordsBytes ws).length / rate = ws.length / 17 := by
    rw [length_wordsBytes]; unfold rate; omega
  rw [keccak256_eq, hn, absorbWith_wordsBytes _ ws _ rfl, spongeState_eq]

/-- A short stream is one block: the permutation of its padded lanes. -/
theorem spongeState_one (ws : List UInt64) (h : ws.length ≤ 16) :
    spongeState ws 1 = keccakF1600 (Vector.ofFn fun l ↦ (padWords ws).getD l.val 0) := by
  have hl : ws.length / 17 = 0 := Nat.div_eq_of_lt (by omega)
  rw [spongeState_eq, absorbFrom, absorbFrom]
  refine congrArg keccakF1600 (Vector.ext fun i hi ↦ ?_)
  have h0 : LeanVM.Semantics.Keccak.lane (Vector.replicate 25 0) i = 0 := by
    simp [LeanVM.Semantics.Keccak.lane, hi]
  simp only [Vector.getElem_ofFn, h0, UInt64.zero_xor, Nat.mul_zero, Nat.zero_add]
  split_ifs with hi17
  · rfl
  · rw [getD_padWords, hl]
    simp only [show ¬ i < 17 * (0 + 1) by omega, ↓reduceIte]

/-! ### Digests and messages as words -/

/-- A 16-byte digest of two words, the first its low 64 bits. -/
def digW (p : UInt64 × UInt64) : HashSig.Digest := BitVec.ofNat 128 (p.1.toNat + 2 ^ 64 * p.2.toNat)

/-- A 32-byte message of four words, the first its low 64 bits. -/
def msgW (a b c d : UInt64) : HashSig.Message :=
  BitVec.ofNat 256 (a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat + 2 ^ 192 * d.toNat)

/-- The number whose base-`2^64` digits, least significant first, are the words. -/
def wordsNat (l : List UInt64) : ℕ := l.foldr (fun w acc ↦ w.toNat + 2 ^ 64 * acc) 0

theorem wordsNat_digit (l : List UInt64) (q : ℕ) :
    wordsNat l / 2 ^ (64 * q) % 2 ^ 64 = (l.getD q 0).toNat := by
  induction l generalizing q with
  | nil => simp [wordsNat]
  | cons a l ih =>
    have ha := a.toNat_lt
    cases q with
    | zero =>
      rw [wordsNat, List.foldr_cons, Nat.mul_zero, pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      rfl
    | succ q =>
      rw [wordsNat, List.foldr_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (64 * q)),
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha,
        Nat.zero_add]
      exact ih q

theorem wordsNat_byte (l : List UInt64) (j : ℕ) :
    wordsNat l / 2 ^ (8 * j) % 2 ^ 8 = (l.getD (j / 8) 0).toNat / 2 ^ (8 * (j % 8)) % 2 ^ 8 := by
  rw [← wordsNat_digit l (j / 8),
    show 2 ^ 64 = 2 ^ (8 * (j % 8)) * 2 ^ (64 - 8 * (j % 8)) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 8 ≤ 64 - 8 * (j % 8))),
    show 64 * (j / 8) + 8 * (j % 8) = 8 * j by omega]

/-- The little-endian bytes of a number of `n` bytes whose base-`2^64` digits are words. -/
theorem littleEndianBytes_wordsNat (l : List UInt64) (n : ℕ) (hn : n = 8 * l.length) :
    HashSig.littleEndianBytes n (BitVec.ofNat (8 * n) (wordsNat l)) = wordsBytes l := by
  refine List.ext_getElem (by simp [HashSig.littleEndianBytes, length_wordsBytes, hn])
    fun j h1 h2 ↦ ?_
  simp only [HashSig.littleEndianBytes, List.length_ofFn] at h1
  rw [getElem_wordsBytes]
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    toNat_byte _ _ (Nat.mod_lt _ (by omega)), Nat.shiftRight_eq_div_pow,
    show 2 ^ (8 * n) = 2 ^ (8 * j) * 2 ^ (8 * n - 8 * j) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), wordsNat_byte,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem littleEndianBytes_digW (p : UInt64 × UInt64) :
    HashSig.littleEndianBytes 16 (digW p) = wordsBytes [p.1, p.2] := by
  have e : digW p = BitVec.ofNat (8 * 16) (wordsNat [p.1, p.2]) := by
    simp only [digW, wordsNat, List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
    rfl
  rw [e, littleEndianBytes_wordsNat _ 16 rfl]

theorem littleEndianBytes_msgW (a b c d : UInt64) :
    HashSig.littleEndianBytes 32 (msgW a b c d) = wordsBytes [a, b, c, d] := by
  have e : msgW a b c d = BitVec.ofNat (8 * 32) (wordsNat [a, b, c, d]) := by
    simp only [msgW, wordsNat, List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
    congr 1
    ring
  rw [e, littleEndianBytes_wordsNat _ 32 rfl]

theorem digW_injective : Function.Injective digW := fun p q h ↦ by
  have e := congrArg (HashSig.littleEndianBytes 16) h
  rw [littleEndianBytes_digW, littleEndianBytes_digW] at e
  have e0 := congrArg (littleEndianLane · 0) e
  have e1 := congrArg (littleEndianLane · 1) e
  simp only [littleEndianLane_wordsBytes, List.getD_cons_zero, List.getD_cons_succ] at e0 e1
  exact Prod.ext e0 e1

theorem foldr_range_bytes (x : ℕ) : ∀ n acc,
    (List.range n).foldr (fun k acc ↦ x / 2 ^ (8 * k) % 2 ^ 8 + 2 ^ 8 * acc) acc =
      x % 2 ^ (8 * n) + 2 ^ (8 * n) * acc
  | 0, acc => by
    rw [List.range_zero, List.foldr_nil, Nat.mul_zero, pow_zero, Nat.mod_one, Nat.one_mul,
      Nat.zero_add]
  | n + 1, acc => by
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, foldr_range_bytes x n,
      show 8 * (n + 1) = 8 * n + 8 by ring, pow_add, Nat.mod_mul]
    ring

theorem foldr_wordBytes (w : UInt64) (acc : ℕ) :
    (wordBytes w).foldr (fun b acc ↦ b.toNat + 256 * acc) acc = w.toNat + 2 ^ 64 * acc := by
  rw [wordBytes, List.foldr_map, List.foldr_ext _
    (fun k acc ↦ w.toNat / 2 ^ (8 * k) % 2 ^ 8 + 2 ^ 8 * acc) _ fun k hk acc ↦ ?_]
  · rw [foldr_range_bytes, Nat.mod_eq_of_lt (b := 2 ^ (8 * 8)) (UInt64.toNat_lt _)]
  · rw [toNat_byte w k (List.mem_range.mp hk)]
    rfl

theorem foldr_wordsBytes (l : List UInt64) :
    (wordsBytes l).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 = wordsNat l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [wordsBytes_cons, List.foldr_append, ih, foldr_wordBytes]; rfl

/-- **`Truncate_16 ∘ H`**: the first two lanes of the Keccak-256 digest. -/
theorem truncateHash_keccakHash (input : List UInt8) :
    HashSig.truncateHash (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 input) =
      digW ((keccak256 input)[0], (keccak256 input)[1]) := by
  show HashSig.truncateHash (BitVec.ofNat 256
    ((digestBytes (keccak256 input)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)) = _
  generalize keccak256 input = d
  have e : d.toList = [d[0], d[1], d[2], d[3]] := by
    refine List.ext_getElem (by simp) fun i h _ ↦ ?_
    simp only [Vector.length_toList] at h
    interval_cases i <;> simp
  rw [show digestBytes d = wordsBytes d.toList from rfl, e, foldr_wordsBytes]
  apply BitVec.eq_of_toNat_eq
  simp only [HashSig.truncateHash, HashSig.digestBits, digW, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.shiftRight_zero, wordsNat, List.foldr_cons, List.foldr_nil]
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num : 128 ≤ 256)),
    show d[0].toNat + 2 ^ 64 * (d[1].toNat + 2 ^ 64 * (d[2].toNat +
        2 ^ 64 * (d[3].toNat + 2 ^ 64 * 0))) =
      d[0].toNat + 2 ^ 64 * d[1].toNat + 2 ^ 128 * (d[2].toNat + 2 ^ 64 * d[3].toNat) by ring,
    Nat.add_mul_mod_self_left]

theorem digestBytes_eq (d : Digest256) : digestBytes d = wordsBytes d.toList := rfl

theorem wordsBytes_append (a b : List UInt64) : wordsBytes (a ++ b) = wordsBytes a ++ wordsBytes b :=
  List.flatMap_append

end LeanCircuitFormal.Hash

end
