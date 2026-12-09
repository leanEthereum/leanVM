module

public import Mathlib.Data.List.GetD
public import Common.Lemmas
public import Statement.Keccak

/-!
# Encoding Keccak states and digests

The 25 little-endian lanes of a Keccak state encode 200 bytes. The first 32 bytes encode the digest.
Absorbing a padded block through the lane and byte representations gives corresponding states.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- The 200 bytes of a Keccak state, as `common` splits them (32 digest bytes, 104 more bytes
of the rate, 64 bytes of capacity): byte `8i + k` is byte `k` of lane `i`, little-endian
(`keccak_hash`'s `u64::from_le_bytes`, `crates/verifier/src/hash.rs`). -/
def KState.toRpm (s : KeccakState) : Common.KState :=
  Common.KState.ofBytes (s.toList.flatMap wordBytes)

/-- A digest of 32 bytes as four little-endian words (`Digest::words`, `hash.rs`). -/
def Digest256.ofRpm (d : Common.DigestBytes) : Digest256 :=
  #v[littleEndianLane d.toList 0, littleEndianLane d.toList 1, littleEndianLane d.toList 2,
      littleEndianLane d.toList 3]

/-- A query on the bytes of the states. -/
def permQueryToRpm : Common.PermutationQuery KeccakState → Common.PermutationQuery Common.KState
  | .forward x => .forward (KState.toRpm x)
  | .inverse y => .inverse (KState.toRpm y)

end LeanVM

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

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

theorem getD_lanesBytes (l : List UInt64) (j : ℕ) (hj : j < 8 * l.length) :
    (lanesBytes l).getD j 0 = (wordBytes (l[j / 8]'(by omega))).getD (j % 8) 0 := by
  have hj' : j / 8 < l.length := by omega
  conv_lhs => rw [show j = 8 * (j / 8) + j % 8 by omega]
  rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, drop_lanesBytes,
    List.drop_eq_getElem_cons hj', lanesBytes_cons,
    List.getElem?_append_left (by rw [wordBytes_len]; omega), ← List.getD_eq_getElem?_getD]

theorem lanesBytes_ofFn_leLane (bs : List UInt8) (n : ℕ) (h : bs.length = 8 * n) :
    lanesBytes (List.ofFn fun i : Fin n ↦ littleEndianLane bs i) = bs := by
  refine List.ext_getElem (by simp [h]) fun j h1 h2 ↦ ?_
  have hj : j < 8 * (List.ofFn fun i : Fin n ↦ littleEndianLane bs i).length :=
      by simp [h] at h2 ⊢; omega
  have e := getD_lanesBytes _ j hj
  rw [List.getD_eq_getElem _ _ h1] at e
  rw [e, List.getElem_ofFn, wordBytes_leLane, List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by omega)]
  congr 1
  omega

/-! ## The state -/

@[simp] theorem length_toBytes (x : Common.KState) : x.toBytes.length = 200 := by
  simp [Common.KState.toBytes]

/-- Lengths of byte lists, for `omega`. -/
macro "len_omega" : tactic =>
  `(tactic| (simp only [List.length_append, List.length_ofFn, Vector.length_toList,
    Common.KState.toBytes] at *; omega))

theorem ofBytes_toBytes (x : Common.KState) : Common.KState.ofBytes x.toBytes = x := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  simp only [Common.KState.ofBytes, Common.KState.toBytes, Prod.mk.injEq]
  refine ⟨⟨Vector.ext fun i hi ↦ ?_, Vector.ext fun i hi ↦ ?_⟩, Vector.ext fun i hi ↦ ?_⟩ <;>
    simp only [Vector.getElem_ofFn] <;>
    rw [List.getD_eq_getElem _ _ (by len_omega)]
  · rw [List.getElem_append_left (by len_omega), List.getElem_append_left (by len_omega),
      Vector.getElem_toList]
  · rw [List.getElem_append_left (by len_omega), List.getElem_append_right (by len_omega),
      Vector.getElem_toList]
    simp only [Vector.length_toList, Nat.add_sub_cancel_left]
  · rw [List.getElem_append_right (by len_omega), Vector.getElem_toList]
    simp only [List.length_append, Vector.length_toList, Nat.add_sub_cancel_left]

theorem toBytes_ofBytes (bs : List UInt8) (h : bs.length = 200) :
    (Common.KState.ofBytes bs).toBytes = bs := by
  refine List.ext_getElem (by len_omega) fun j h1 h2 ↦ ?_
  simp only [Common.KState.ofBytes, Common.KState.toBytes, Vector.toList_ofFn]
  by_cases j1 : j < 32
  · rw [List.getElem_append_left (by len_omega), List.getElem_append_left (by len_omega),
      List.getElem_ofFn, List.getD_eq_getElem _ _ (by omega)]
  · by_cases j2 : j < 136
    · rw [List.getElem_append_left (by len_omega), List.getElem_append_right (by len_omega),
        List.getElem_ofFn, List.getD_eq_getElem _ _ (by len_omega)]
      simp only [List.length_ofFn]
      congr 1; omega
    · rw [List.getElem_append_right (by len_omega), List.getElem_ofFn,
        List.getD_eq_getElem _ _ (by len_omega)]
      simp only [List.length_append, List.length_ofFn]
      have e : 136 + (j - (32 + 104)) = j := by omega
      simp only [e]

/-- The lane state of 200 bytes: lane `i` is bytes `8i` to `8i + 7`, little-endian. -/
def KState.ofRpm (x : Common.KState) : KeccakState := Vector.ofFn fun i : Fin 25 ↦ littleEndianLane x.toBytes i

theorem toBytes_toRpm (s : KeccakState) : (KState.toRpm s).toBytes = lanesBytes s.toList :=
  toBytes_ofBytes (lanesBytes s.toList) (by simp)

theorem ofRpm_toRpm (s : KeccakState) : KState.ofRpm (KState.toRpm s) = s := by
  refine Vector.ext fun i hi ↦ ?_
  rw [KState.ofRpm, Vector.getElem_ofFn, toBytes_toRpm, leLane_lanesBytes _ _ (by simpa)]
  simp

theorem toRpm_ofRpm (x : Common.KState) : KState.toRpm (KState.ofRpm x) = x := by
  show Common.KState.ofBytes (lanesBytes (KState.ofRpm x).toList) = x
  rw [KState.ofRpm, Vector.toList_ofFn, lanesBytes_ofFn_leLane _ 25 (by simp), ofBytes_toBytes]

/-- **The Keccak state as lanes and as bytes.** -/
def stateEquiv : KeccakState ≃ Common.KState where
  toFun := KState.toRpm
  invFun := KState.ofRpm
  left_inv := ofRpm_toRpm
  right_inv := toRpm_ofRpm

@[simp] theorem stateEquiv_apply (s : KeccakState) : stateEquiv s = KState.toRpm s := rfl

@[simp] theorem stateEquiv_symm_apply (x : Common.KState) :
    stateEquiv.symm x = KState.ofRpm x := rfl

/-- Byte `j` of a state is byte `j % 8` of lane `j / 8`. -/
theorem toBytes_toRpm_getElem (s : KeccakState) (j : ℕ) (hj : j < 200) :
    (KState.toRpm s).toBytes[j]'(by simp; omega) =
      (wordBytes (s[j / 8]'(by omega))).getD (j % 8) 0 := by
  have h := getD_lanesBytes s.toList j (by simp; omega)
  rw [← toBytes_toRpm, List.getD_eq_getElem _ _ (by simp; omega)] at h
  rw [h]
  simp

/-- The zero state. -/
theorem lanesBytes_replicate_zero (n : ℕ) :
    lanesBytes (List.replicate n 0) = List.replicate (8 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, lanesBytes_cons, ih, show 8 * (n + 1) = 8 + 8 * n by ring,
      ← List.replicate_append_replicate]
    rfl

theorem toRpm_zero : KState.toRpm (Vector.replicate 25 0) = Common.KState.zero := by
  rw [← ofBytes_toBytes Common.KState.zero]
  show Common.KState.ofBytes (lanesBytes (Vector.replicate 25 0).toList) = _
  rw [Vector.toList_replicate, lanesBytes_replicate_zero]
  simp only [Common.KState.zero, Common.KState.toBytes, Vector.toList_replicate,
    List.replicate_append_replicate]

/-! ## The digest -/

/-- The 32 bytes of a digest. -/
def Digest256.toRpm (d : Digest256) : Common.DigestBytes :=
  Vector.ofFn fun i : Fin 32 ↦ (lanesBytes d.toList).getD i 0

theorem toList_digestToRpm (d : Digest256) : (Digest256.toRpm d).toList = lanesBytes d.toList := by
  refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
  simp only [Digest256.toRpm, Vector.toList_ofFn, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ h2]

theorem digestOfRpm_toRpm (d : Digest256) : Digest256.ofRpm (Digest256.toRpm d) = d := by
  have e : ∀ k (hk : k < 4), littleEndianLane (Digest256.toRpm d).toList k = d[k] := fun k hk ↦ by
    rw [toList_digestToRpm, leLane_lanesBytes _ _ (by simpa)]
    simp
  refine Vector.ext fun i hi ↦ ?_
  interval_cases i
  · exact e 0 (by norm_num)
  · exact e 1 (by norm_num)
  · exact e 2 (by norm_num)
  · exact e 3 (by norm_num)

theorem digestToRpm_ofRpm (d : Common.DigestBytes) : Digest256.toRpm (Digest256.ofRpm d) = d := by
  apply Vector.toList_inj.mp
  rw [toList_digestToRpm]
  have e : (Digest256.ofRpm d).toList = List.ofFn fun i : Fin 4 ↦ littleEndianLane d.toList i := by
    simp [Digest256.ofRpm, List.ofFn_succ]
  rw [e, lanesBytes_ofFn_leLane _ 4 (by simp)]

/-- **The digest as lanes and as bytes.** -/
def digestEquiv : Digest256 ≃ Common.DigestBytes where
  toFun := Digest256.toRpm
  invFun := Digest256.ofRpm
  left_inv := digestOfRpm_toRpm
  right_inv := digestToRpm_ofRpm

@[simp] theorem digestEquiv_apply (d : Digest256) : digestEquiv d = Digest256.toRpm d := rfl

@[simp] theorem digestEquiv_symm_apply (d : Common.DigestBytes) :
    digestEquiv.symm d = Digest256.ofRpm d := rfl

/-! ## Absorbing a block -/

theorem wordBytes_getD (w : UInt64) (k : ℕ) (hk : k < 8) :
    (wordBytes w).getD k 0 = (w >>> (8 * k).toUInt64).toUInt8 := by
  rw [wordBytes, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem wordBytes_xor_getD (a b : UInt64) (k : ℕ) (hk : k < 8) :
    (wordBytes (a ^^^ b)).getD k 0 = (wordBytes a).getD k 0 ^^^ (wordBytes b).getD k 0 := by
  rw [wordBytes_getD _ _ hk, wordBytes_getD _ _ hk, wordBytes_getD _ _ hk, UInt64.shiftRight_xor,
    UInt64.toUInt8_xor]

theorem wordBytes_leLane_getD (bs : List UInt8) (i k : ℕ) (hk : k < 8) :
    (wordBytes (littleEndianLane bs i)).getD k 0 = bs.getD (8 * i + k) 0 := by
  rw [wordBytes_leLane, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem lane_eq_getElem (s : KeccakState) (i : ℕ) (hi : i < 25) : Keccak.lane s i = s[i] := by
  simp [Keccak.lane, Array.getD_eq_getD_getElem?, hi]

/-- Byte `j` of a state, through `toRpm`. -/
theorem lanesBytes_getD (s : KeccakState) (j : ℕ) (hj : j < 200) :
    (lanesBytes s.toList).getD j 0 = (wordBytes (s[j / 8]'(by omega))).getD (j % 8) 0 := by
  rw [getD_lanesBytes _ _ (by simp; omega)]
  simp

theorem toRpm_fst_fst (s : KeccakState) (j : ℕ) (hj : j < 32) :
    (KState.toRpm s).1.1[j] = (wordBytes (s[j / 8]'(by omega))).getD (j % 8) 0 := by
  rw [← lanesBytes_getD s j (by omega)]
  simp [KState.toRpm, Common.KState.ofBytes, lanesBytes]

theorem toRpm_fst_snd (s : KeccakState) (j : ℕ) (hj : j < 104) :
    (KState.toRpm s).1.2[j] =
      (wordBytes (s[(32 + j) / 8]'(by omega))).getD ((32 + j) % 8) 0 := by
  rw [← lanesBytes_getD s (32 + j) (by omega)]
  simp [KState.toRpm, Common.KState.ofBytes, lanesBytes]

theorem toRpm_snd (s : KeccakState) (j : ℕ) (hj : j < 64) :
    (KState.toRpm s).2[j] =
      (wordBytes (s[(136 + j) / 8]'(by omega))).getD ((136 + j) % 8) 0 := by
  rw [← lanesBytes_getD s (136 + j) (by omega)]
  simp [KState.toRpm, Common.KState.ofBytes, lanesBytes]

/-- **XORing a block's lanes into the rate is XORing its bytes** (`absorbBlock`, `absorb`). -/
theorem toRpm_absorbInput (s : KeccakState) (block : List UInt8) :
    KState.toRpm (Vector.ofFn fun i : Fin 25 ↦
        if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i) =
      Common.absorb (KState.toRpm s) (Common.KBlock.ofBytes block) := by
  set v : KeccakState := Vector.ofFn fun i : Fin 25 ↦
    if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i with hv
  have hin : ∀ i (hi : i < 17), v[i]'(by omega) = s[i]'(by omega) ^^^ littleEndianLane block i := by
    intro i hi
    rw [hv, Vector.getElem_ofFn]
    simp only [hi, ↓reduceIte, lane_eq_getElem s i (by omega)]
  have hout : ∀ i (hi : 17 ≤ i) (hi' : i < 25), v[i] = s[i] := by
    intro i hi hi'
    rw [hv, Vector.getElem_ofFn]
    simp only [show ¬ i < 17 by omega, ↓reduceIte, lane_eq_getElem s i hi']
  have hblk : ∀ j (hj : j < 136), (wordBytes (v[j / 8]'(by omega))).getD (j % 8) 0 =
      (wordBytes (s[j / 8]'(by omega))).getD (j % 8) 0 ^^^ block.getD j 0 := by
    intro j hj
    rw [hin (j / 8) (by omega), wordBytes_xor_getD _ _ _ (by omega),
      wordBytes_leLane_getD _ _ _ (by omega)]
    congr 2
    omega
  refine Prod.ext (Prod.ext (Vector.ext fun j hj ↦ ?_) (Vector.ext fun j hj ↦ ?_))
    (Vector.ext fun j hj ↦ ?_)
  · change _ = (Vector.zipWith (· ^^^ ·) (KState.toRpm s).1.1 _)[j]
    rw [Vector.getElem_zipWith, toRpm_fst_fst _ _ hj, toRpm_fst_fst _ _ hj, hblk j (by omega),
      Common.KBlock.ofBytes, Vector.getElem_ofFn]
  · change _ = (Vector.zipWith (· ^^^ ·) (KState.toRpm s).1.2 _)[j]
    rw [Vector.getElem_zipWith, toRpm_fst_snd _ _ hj, toRpm_fst_snd _ _ hj,
      hblk (32 + j) (by omega), Common.KBlock.ofBytes, Vector.getElem_ofFn]
  · change (KState.toRpm v).2[j] = (KState.toRpm s).2[j]
    rw [toRpm_snd _ _ hj, toRpm_snd _ _ hj, hout _ (by omega) (by omega)]

/-! ## The padding -/

theorem length_padBlock (data : List UInt8) (h : data.length < 136) :
    (padBlock data).length = 136 := by
  simp only [padBlock, List.length_modify, List.length_append, List.length_replicate, rate]
  omega

/-- The last block: the padding of fewer than `136` bytes is `padBlock`. -/
theorem keccakPadBytes_eq_padBlock (data : List UInt8) (h : data.length < 136) :
    Common.keccakPadBytes data = padBlock data := by
  have hm : data.length % 136 = data.length := Nat.mod_eq_of_lt h
  unfold Common.keccakPadBytes
  simp only [hm]
  apply List.ext_getElem?
  intro j
  simp only [padBlock, rate, padFirst, padLast, List.getElem?_modify]
  rcases Nat.lt_or_ge j data.length with hj | hj
  · have h1 : ¬ data.length = j := by omega
    have h2 : ¬ 136 - 1 = j := by omega
    rw [apply_ite (fun l : List UInt8 ↦ l[j]?)]
    simp [List.getElem?_append_left hj, h1, h2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [apply_ite (fun l : List UInt8 ↦ l[data.length + k]?)]
  simp only [List.append_assoc, List.getElem?_append_right hj, Nat.add_sub_cancel_left,
    List.getElem?_replicate]
  by_cases h135 : data.length = 135
  · rcases k with _ | k <;> simp [h135]
  · rcases k with _ | k
    · simp [h, h135]
      omega
    · have e1 : (136 - 1 = data.length + (k + 1)) = (k = 134 - data.length) := propext (by omega)
      have e2 : (data.length = data.length + (k + 1)) = False := eq_false (by omega)
      simp only [h135, e1, e2, ↓reduceIte, List.singleton_append, List.getElem?_cons_succ,
        List.getElem?_append, List.length_replicate, List.getElem?_replicate]
      rcases Nat.lt_trichotomy k (134 - data.length) with hk | rfl | hk
      · simp [hk, show k + 1 < 136 - data.length by omega]
        omega
      · simp [show 134 - data.length + 1 < 136 - data.length by omega]
      · simp only [show ¬ k < 134 - data.length by omega,
          show ¬ k + 1 < 136 - data.length by omega, ↓reduceIte]
        exact List.getElem?_eq_none (by simp only [List.length_singleton]; omega)

/-- Long data: the padding of at least `136` bytes is the first block, then the padding of the
rest. -/
theorem keccakPadBytes_of_le (data : List UInt8) (h : 136 ≤ data.length) :
    Common.keccakPadBytes data = data.take 136 ++ Common.keccakPadBytes (data.drop 136) := by
  have hm : (data.drop 136).length % 136 = data.length % 136 := by
    rw [List.length_drop]; omega
  unfold Common.keccakPadBytes
  rw [hm]
  split_ifs <;> simp only [List.append_assoc, ← List.append_assoc (data.take 136),
    List.take_append_drop]

theorem toBlocks_of_le (l : List UInt8) (h : 136 ≤ l.length) :
    Common.toBlocks l = Common.KBlock.ofBytes (l.take 136) :: Common.toBlocks (l.drop 136) := by
  match l, h with
  | b :: bs, _ => rw [Common.toBlocks]

theorem leLane_append_left (l r : List UInt8) (i : ℕ) (h : 8 * i + 8 ≤ l.length) :
    littleEndianLane (l ++ r) i = littleEndianLane l i := by
  unfold littleEndianLane
  refine List.foldl_ext _ _ _ fun a k hk ↦ ?_
  simp only [List.mem_range] at hk
  rw [List.getD_append _ _ _ _ (by omega)]

/-- The 32 bytes of a digest are `Digest256.toRpm`'s. -/
theorem toBytes_eq_toRpm (d : Digest256) : d.toBytes = Digest256.toRpm d := by
  apply Vector.toList_inj.mp
  rw [toList_digestToRpm]
  simp [Digest256.toBytes, digestBytes, lanesBytes]

theorem toBytes_ofRpm (d : Common.DigestBytes) : (Digest256.ofRpm d).toBytes = d := by
  rw [toBytes_eq_toRpm, digestToRpm_ofRpm]

end LeanVM.RpmVcv
