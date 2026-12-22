module

public import ProverAsm.Model.Execute.Emit
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A placed write's fills

`placeFills_splice`: the fills `isa::place_value` computes from the limbs `L` of the written cells
before a placed write (`placeFillsOf`) are the statement's fills (`placeFills`) of the limbs after
it, the cells' bytes with the value's twenty bytes spliced in at byte `o`. Each fill is a limb, or
its bytes before or past the value, which the splice leaves as they were.

The lemmas on a lane's little-endian bytes (`bytesLane`, `leLane_eq_bytesLane`,
`wordBytes_leLane_getD`, `lanesBytes`, `getD_lanesBytes`) are `Common.Lanes`'s, which this package
does not import.
-/

namespace ProverAsm.Model.Execute.Bytes

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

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


/-! ## Bytes and masks -/

/-- Byte `t` of a lane, little-endian. -/
def byte (x : UInt64) (t : Nat) : UInt8 := (wordBytes x).getD t 0

/-- Lanes with the same eight bytes are equal. -/
theorem eq_of_bytes {x y : UInt64} (h : ∀ t < 8, byte x t = byte y t) : x = y := by
  rw [← bytesLane_wordBytes_append x [], ← bytesLane_wordBytes_append y []]
  rw [List.append_nil, List.append_nil]
  congr 1
  apply List.ext_getElem (by simp [wordBytes_len])
  intro t h1 h2
  have := h t (by simpa [wordBytes_len] using h1)
  simp only [byte, List.getD_eq_getElem?_getD] at this
  rwa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some,
    Option.getD_some] at this

theorem byte_and (x M : UInt64) {t : Nat} (ht : t < 8) : byte (x &&& M) t = byte x t &&& byte M t := by
  rw [byte, byte, byte, wordBytes_getD _ _ ht, wordBytes_getD _ _ ht, wordBytes_getD _ _ ht,
    UInt64.shiftRight_and, UInt64.toUInt8_and]

/-- Lanes masked alike are equal where the mask has bytes. -/
theorem and_eq_of_bytes {x y M : UInt64} (h : ∀ t < 8, byte M t ≠ 0 → byte x t = byte y t) :
    x &&& M = y &&& M := by
  refine eq_of_bytes fun t ht ↦ ?_
  rw [byte_and _ _ ht, byte_and _ _ ht]
  by_cases hM : byte M t = 0
  · rw [hM, UInt8.and_zero, UInt8.and_zero]
  · rw [h t ht hM]

theorem lowBytes_byte : ∀ j < 8, ∀ t < 8, byte (lowBytes j) t ≠ 0 → t < j := by decide

theorem notLowBytes_byte : ∀ j < 8, ∀ t < 8, byte (~~~lowBytes j) t ≠ 0 → j ≤ t := by decide

theorem byteMask_low : ∀ j < 8, byteMask 0 j = lowBytes j := by decide

theorem byteMask_high : ∀ j < 8, byteMask j 8 = ~~~lowBytes j := by decide

/-! ## The splice -/

/-- The bytes of the limbs `L` with `val` spliced in at byte `o`. -/
def splice (L : List UInt64) (o : Nat) (val : List UInt8) : List UInt8 :=
  (lanesBytes L).take o ++ val ++ (lanesBytes L).drop (o + 20)

/-- A spliced limb's byte outside the value is the limb's own. -/
theorem byte_splice {L : List UInt64} {val : List UInt8} (hval : val.length = 20) {o : Nat}
    (ho : o + 20 ≤ 8 * L.length) {k t : Nat} (hk : k < L.length) (ht : t < 8)
    (hout : 8 * k + t < o ∨ o + 20 ≤ 8 * k + t) :
    byte (littleEndianLane (splice L o val) k) t = byte L[k] t := by
  have hj : 8 * k + t < 8 * L.length := by omega
  have e1 : (8 * k + t) / 8 = k := by omega
  have e2 : (8 * k + t) % 8 = t := by omega
  have hP : (lanesBytes L).getD (8 * k + t) 0 = byte L[k] t := by
    rw [getD_lanesBytes _ _ hj, byte]
    simp only [e1, e2]
  rw [byte, wordBytes_leLane_getD _ _ _ ht, ← hP, splice]
  have hA : ((lanesBytes L).take o).length = o := by simp; omega
  simp only [List.getD_eq_getElem?_getD]
  rcases hout with h | h
  · rw [List.getElem?_append_left (by simp only [List.length_append, hA, hval]; omega),
      List.getElem?_append_left (by rw [hA]; exact h), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp only [List.length_append, hA, hval]; omega),
      List.getElem?_drop]
    congr 2
    simp only [List.length_append, hA, hval]
    omega

/-! ## The two folds -/

/-- `placeFills`'s step. -/
def stepS (o : Nat) (fills : UInt64 × UInt64 × UInt64 × UInt64) (x : UInt64 × Nat) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let stop := o + keccakValueBytes
  let (own, k) := x
  let (fillB, partB, partA, fillA) := fills
  if 8 * k + 8 ≤ o then (own, partB, partA, fillA)
  else if stop ≤ 8 * k then (fillB, partB, partA, own)
  else (fillB, if 8 * k < o then own &&& lowBytes (o - 8 * k) else partB,
    if stop < 8 * k + 8 then own &&& ~~~lowBytes (stop - 8 * k) else partA, fillA)

theorem placeFills_eq_foldl (o : Nat) (limbs : List UInt64) :
    placeFills o limbs = limbs.zipIdx.foldl (stepS o) (0, 0, 0, 0) := rfl

/-- `placeFillsOf`'s step on the limbs `limbs`. -/
def stepR (o : Nat) (limbs : List UInt64) (f : Vector UInt64 4) (k : Nat) : Vector UInt64 4 :=
  let stop := o + keccakValueBytes
  let own := limbs.getD k 0
  let (lo, hi) := (8 * k, 8 * k + 8)
  if hi ≤ o then f.set 0 own
  else if stop ≤ lo then f.set 3 own
  else if lo < o then f.set 1 (own &&& byteMask 0 (o - lo))
  else if stop < hi then f.set 2 (own &&& byteMask (stop - lo) 8)
  else f

theorem placeFillsOf_eq_foldl (prior : List (K × K)) (o : Nat) :
    placeFillsOf prior o = (List.range (prior.flatMap fun (a, b) ↦ [a.lane, b.lane]).length).foldl
      (stepR o (prior.flatMap fun (a, b) ↦ [a.lane, b.lane])) (Vector.replicate 4 0) := rfl

/-- A fill vector as `placeFills`'s tuple. -/
def tup (f : Vector UInt64 4) : UInt64 × UInt64 × UInt64 × UInt64 := (f[0], f[1], f[2], f[3])

/-- What a step of the two folds needs of limb `k`: the new limb `a` agrees with the old `b` where
the fill takes it. -/
def Agree (o : Nat) (a b : UInt64) (k : Nat) : Prop :=
  (8 * k + 8 ≤ o → a = b) ∧ (o + 20 ≤ 8 * k → a = b) ∧
  (¬ 8 * k + 8 ≤ o → ¬ o + 20 ≤ 8 * k → 8 * k < o →
    a &&& lowBytes (o - 8 * k) = b &&& byteMask 0 (o - 8 * k)) ∧
  (¬ 8 * k + 8 ≤ o → ¬ o + 20 ≤ 8 * k → ¬ 8 * k < o → o + 20 < 8 * k + 8 →
    a &&& ~~~lowBytes (o + 20 - 8 * k) = b &&& byteMask (o + 20 - 8 * k) 8)

theorem step_tup {o : Nat} {limbs : List UInt64} {a : UInt64} {k : Nat}
    (h : Agree o a (limbs.getD k 0) k) (f : Vector UInt64 4) :
    stepS o (tup f) (a, k) = tup (stepR o limbs f k) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold stepS stepR tup keccakValueBytes
  dsimp only
  by_cases c1 : 8 * k + 8 ≤ o
  · simp [c1, h1 c1]
  by_cases c2 : o + 20 ≤ 8 * k
  · simp [c1, c2, h2 c2]
  by_cases c3 : 8 * k < o
  · have c4 : ¬ o + 20 < 8 * k + 8 := by omega
    simp [c1, c2, c3, c4, h3 c1 c2 c3]
  by_cases c4 : o + 20 < 8 * k + 8
  · simp [c1, c2, c3, c4, h4 c1 c2 c3 c4]
  · simp [c1, c2, c3, c4]

/-- **The two folds agree** on new limbs `F k` that agree with the old ones. -/
theorem foldl_tup {o : Nat} {limbs : List UInt64} {F : Nat → UInt64} :
    ∀ n, (∀ k < n, Agree o (F k) (limbs.getD k 0) k) →
      ((List.range n).map F).zipIdx.foldl (stepS o) (0, 0, 0, 0) =
        tup ((List.range n).foldl (stepR o limbs) (Vector.replicate 4 0))
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.foldl_append,
      List.foldl_append, foldl_tup n (fun k hk ↦ h k (by omega))]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, List.zipIdx_cons,
      List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    exact step_tup (h n (by omega)) _

/-- A spliced limb agrees with the old one where the fills take it. -/
theorem agree_splice {L : List UInt64} {val : List UInt8} (hval : val.length = 20) {o : Nat}
    (ho : o + 20 ≤ 8 * L.length) {k : Nat} (hk : k < L.length) :
    Agree o (littleEndianLane (splice L o val) k) (L.getD k 0) k := by
  rw [List.getD_eq_getElem _ _ hk]
  refine ⟨fun h ↦ eq_of_bytes fun t ht ↦ byte_splice hval ho hk ht (.inl (by omega)),
    fun h ↦ eq_of_bytes fun t ht ↦ byte_splice hval ho hk ht (.inr (by omega)),
    fun h1 h2 h3 ↦ ?_, fun h1 h2 h3 h4 ↦ ?_⟩
  · rw [byteMask_low _ (by omega)]
    exact and_eq_of_bytes fun t ht hM ↦
      byte_splice hval ho hk ht (.inl (by have := lowBytes_byte _ (by omega) t ht hM; omega))
  · rw [byteMask_high _ (by omega)]
    exact and_eq_of_bytes fun t ht hM ↦
      byte_splice hval ho hk ht (.inr (by have := notLowBytes_byte _ (by omega) t ht hM; omega))

/-- **A placed write's fills**: `isa::place_value`'s, from the limbs before the write
(`placeFillsOf`), are the statement's (`placeFills`) of the limbs after it, the value's twenty
bytes spliced in at byte `o`. -/
theorem placeFills_splice (prior : List (K × K)) {o : Nat} {val : List UInt8}
    (hval : val.length = 20)
    (ho : o + 20 ≤ 8 * (prior.flatMap fun (a, b) ↦ [a.lane, b.lane]).length) :
    placeFills o ((List.range (prior.flatMap fun (a, b) ↦ [a.lane, b.lane]).length).map
      (littleEndianLane (splice (prior.flatMap fun (a, b) ↦ [a.lane, b.lane]) o val))) =
      tup (placeFillsOf prior o) := by
  rw [placeFills_eq_foldl, placeFillsOf_eq_foldl]
  exact foldl_tup _ fun k hk ↦ agree_splice hval ho hk

end

end ProverAsm.Model.Execute.Bytes
