/-
  LeanVM.Guest.B1.Pcs.ClaimDigits

  The bytes of a leanPCS claim as numbers, eight a lane, and the cells that hold them.
-/

module

public import LeanVM.Guest.B1.Pcs.ByteNat
public import LeanVM.Protocol.Pcs.Claim
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A claim's bytes, a lane at a time

`pcs_claim` (`lean_ethereum.py`) lays a claim's bytes out in cells, sixteen bytes a cell, from
pieces of the root's lanes and of the elements. Here the bytes are a list of numbers below `256`
(`claimDigits`), lane `k` the number of its eight bytes from `8 k` (`chunkNat`), and the cells
those of the lanes two at a time (`cellsOfDigits`).

* `cellsBytes_cellsOfDigits`: the cells' bytes are the digits', then zeros up to a whole cell;
* `claimBytes_eq_digits`: a claim's bytes are `claimDigits` of its root's words and its elements;
* `chunkNat_claim_head`: lanes `0` to `5`, from the root's lanes and the first element;
* `chunkNat_claim_q`, `chunkNat_claim_r`, `chunkNat_claim_s`, `chunkNat_claim_last`: an element's
  lanes, from its pieces (`pNat`, `qNat`, `rNat`, `sNat`, with `elementPieces_nat`);
* `carryNat`, `chunkNat_claim_p`, `chunkNat_claim_end`: the lane an element starts in;
* `oodDigits`, `oodBytes_eq_digits`, `chunkNat_ood`: the input of an out-of-domain coordinate's
  hash before its counter byte, and its lanes.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes)
open LeanPcs

@[expose] public section

/-! ## Lanes of digits -/

/-- Lane `k` of bytes given as numbers: the number of the eight from `8 k`. -/
def chunkNat (D : List ℕ) (k : ℕ) : ℕ := leNat ((D.drop (8 * k)).take 8)

theorem chunkNat_lt {D : List ℕ} (hD : ∀ d ∈ D, d < 256) (k : ℕ) : chunkNat D k < 2 ^ 64 := by
  have h := leNat_lt (bs := (D.drop (8 * k)).take 8)
    fun d hd ↦ hD d (List.mem_of_mem_drop (List.mem_of_mem_take hd))
  refine lt_of_lt_of_le h ?_
  rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num]
  exact Nat.pow_le_pow_right (by norm_num) (by rw [List.length_take]; omega)

theorem chunkNat_drop16 (D : List ℕ) (k : ℕ) : chunkNat (D.drop 16) k = chunkNat D (k + 2) := by
  rw [chunkNat, chunkNat, List.drop_drop]
  congr 3
  ring

/-- Past the bytes, a lane is zero. -/
theorem chunkNat_of_le {D : List ℕ} {k : ℕ} (h : D.length ≤ 8 * k) : chunkNat D k = 0 := by
  rw [chunkNat, List.drop_eq_nil_of_le h]
  rfl

/-- Zero bytes after the bytes change no lane. -/
theorem chunkNat_append_zeros (D : List ℕ) (z k : ℕ) :
    chunkNat (D ++ List.replicate z 0) k = chunkNat D k := by
  rw [chunkNat, chunkNat, List.drop_append, List.drop_replicate, List.take_append,
    List.take_replicate, leNat_append, leNat_replicate_zero, Nat.mul_zero, Nat.add_zero]

/-! ## Cells of digits -/

/-- The first `len` cells of bytes given as numbers, two lanes a cell. -/
def cellsOfDigits (D : List ℕ) (len : ℕ) : List E :=
  (List.range len).map fun c ↦ Sig.cellOf (chunkNat D (2 * c)) (chunkNat D (2 * c + 1))

@[simp] theorem length_cellsOfDigits (D : List ℕ) (len : ℕ) :
    (cellsOfDigits D len).length = len := by simp [cellsOfDigits]

theorem getElem_cellsOfDigits (D : List ℕ) (len c : ℕ) (hc : c < (cellsOfDigits D len).length) :
    (cellsOfDigits D len)[c] = Sig.cellOf (chunkNat D (2 * c)) (chunkNat D (2 * c + 1)) := by
  simp [cellsOfDigits]

theorem cellsOfDigits_limb2 (D : List ℕ) (len : ℕ) : ∀ c ∈ cellsOfDigits D len, c.limb 2 = 0 := by
  intro c hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
  rfl

theorem cellsOfDigits_succ (D : List ℕ) (len : ℕ) :
    cellsOfDigits D (len + 1) =
      Sig.cellOf (chunkNat D 0) (chunkNat D 1) :: cellsOfDigits (D.drop 16) len := by
  rw [cellsOfDigits, List.range_succ_eq_map, List.map_cons, List.map_map, cellsOfDigits]
  refine congrArg₂ _ rfl (List.map_congr_left fun c _ ↦ ?_)
  rw [Function.comp_apply, chunkNat_drop16, chunkNat_drop16]
  rfl

theorem cellsOfDigits_append_zeros (D : List ℕ) (z len : ℕ) :
    cellsOfDigits (D ++ List.replicate z 0) len = cellsOfDigits D len := by
  simp only [cellsOfDigits, chunkNat_append_zeros]

/-- The bytes of a cell of two full lanes. -/
private theorem cellBytes_chunks {D : List ℕ} (hD : ∀ d ∈ D, d < 256) (hl : 16 ≤ D.length) :
    cellBytes (Sig.cellOf (chunkNat D 0) (chunkNat D 1)) = (D.take 16).map UInt8.ofNat := by
  have h0 : ∀ d ∈ D.take 8, d < 256 := fun d hd ↦ hD d (List.mem_of_mem_take hd)
  have h1 : ∀ d ∈ (D.drop 8).take 8, d < 256 :=
    fun d hd ↦ hD d (List.mem_of_mem_drop (List.mem_of_mem_take hd))
  rw [cellBytes, Sig.cellOf, ofLimbs_limb0, ofLimbs_limb1,
    toBytes_ofBits_digits (chunkNat_lt hD 0), toBytes_ofBits_digits (chunkNat_lt hD 1), chunkNat,
    chunkNat, Nat.mul_zero, List.drop_zero, Nat.mul_one,
    digits8_leNat_of_length (by rw [List.length_take]; omega) h0,
    digits8_leNat_of_length (by rw [List.length_take, List.length_drop]; omega) h1,
    ← List.map_append, ← List.take_add]

/-- The cells of a whole number of cells' bytes hold them. -/
theorem cellsBytes_cellsOfDigits_exact : ∀ (len : ℕ) (D : List ℕ), D.length = 16 * len →
    (∀ d ∈ D, d < 256) → cellsBytes (cellsOfDigits D len) = D.map UInt8.ofNat
  | 0, D, hl, _ => by
    rw [List.length_eq_zero_iff.mp hl]
    rfl
  | len + 1, D, hl, hD => by
    rw [cellsOfDigits_succ, cellsBytes_cons, cellBytes_chunks hD (by omega),
      cellsBytes_cellsOfDigits_exact len (D.drop 16) (by rw [List.length_drop]; omega)
        fun d hd ↦ hD d (List.mem_of_mem_drop hd),
      ← List.map_append, List.take_append_drop]

/-- **The cells of bytes hold them, then zeros** up to a whole cell. -/
theorem cellsBytes_cellsOfDigits {D : List ℕ} {len : ℕ} (hD : ∀ d ∈ D, d < 256)
    (hl : D.length ≤ 16 * len) :
    cellsBytes (cellsOfDigits D len) =
      D.map UInt8.ofNat ++ List.replicate (16 * len - D.length) 0 := by
  rw [← cellsOfDigits_append_zeros D (16 * len - D.length),
    cellsBytes_cellsOfDigits_exact len _ (by rw [List.length_append, List.length_replicate]; omega)
      (fun d hd ↦ by
        rcases List.mem_append.mp hd with hd | hd
        · exact hD d hd
        · rw [(List.mem_replicate.mp hd).2]
          norm_num),
    List.map_append, List.map_replicate]
  rfl

/-! ## A claim's digits -/

/-- **The bytes of a claim on `2^n` words, as numbers**: the version, `n`, the root's lanes `rs`
and the elements `xs`, the out-of-domain value, the point and the value. -/
def claimDigits (n : ℕ) (rs : List ℕ) (xs : List E) : List ℕ :=
  1 :: n :: (rs.flatMap digits8 ++ xs.flatMap elementDigits)

private theorem length_flatMap_digits8 (rs : List ℕ) :
    (rs.flatMap digits8).length = 8 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_digits8, List.length_cons]
    ring

theorem length_flatMap_elementDigits (xs : List E) :
    (xs.flatMap elementDigits).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_elementDigits, List.length_cons]
    ring

theorem length_claimDigits (n : ℕ) (rs : List ℕ) (xs : List E) :
    (claimDigits n rs xs).length = 2 + 8 * rs.length + 24 * xs.length := by
  rw [claimDigits, List.length_cons, List.length_cons, List.length_append, length_flatMap_digits8,
    length_flatMap_elementDigits]
  ring

theorem claimDigits_lt {n : ℕ} (hn : n < 256) (rs : List ℕ) (xs : List E) :
    ∀ d ∈ claimDigits n rs xs, d < 256 := by
  intro d hd
  rw [claimDigits, List.mem_cons, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_flatMap] at hd
  rcases hd with rfl | rfl | ⟨r, -, hd⟩ | ⟨x, -, hd⟩
  · norm_num
  · exact hn
  · exact digits8_lt r d hd
  · exact elementDigits_lt x d hd

/-- A word's bytes are its number's digits. -/
theorem wordBytes_eq_digits (w : UInt64) : wordBytes w = (digits8 w.toNat).map UInt8.ofNat :=
  toBytes_eq_digits (K.ofLane w)

/-- **A claim's bytes are its digits**: those of its root's words and of its elements, the
out-of-domain value, the point and the value. -/
theorem claimBytes_eq_digits (n : ℕ) (commitment : Commitment) (claim : PcsClaim n) :
    claimBytes ⟨n, 1⟩ commitment claim =
      (claimDigits n (commitment.root.toList.map UInt64.toNat)
        (commitment.oodValue :: (claim.point.toList ++ [claim.value]))).map UInt8.ofNat := by
  rw [claimBytes_eq, claimDigits]
  simp only [List.map_cons, List.map_append, List.map_flatMap, List.flatMap_map,
    ← wordBytes_eq_digits, ← elementBytes_eq_digits]
  rfl

/-! ## An element's lanes -/

/-- The number of an element's first six bytes: its piece `P` is this, two bytes up. -/
def pNat (x : E) : ℕ := leNat ((elementDigits x).take 6)

/-- The number of an element's bytes `6` to `13`, its piece `Q`. -/
def qNat (x : E) : ℕ := leNat (((elementDigits x).drop 6).take 8)

/-- The number of an element's bytes `14` to `21`, its piece `R`. -/
def rNat (x : E) : ℕ := leNat (((elementDigits x).drop 14).take 8)

/-- The number of an element's bytes `22` and `23`, its piece `S`. -/
def sNat (x : E) : ℕ := leNat ((elementDigits x).drop 22)

theorem pNat_lt (x : E) : pNat x < 2 ^ 48 := by
  have h := leNat_lt (bs := (elementDigits x).take 6)
    fun d hd ↦ elementDigits_lt x d (List.mem_of_mem_take hd)
  rw [List.length_take, length_elementDigits] at h
  exact lt_of_lt_of_le h (by norm_num)

theorem sNat_lt (x : E) : sNat x < 2 ^ 16 := by
  have h := leNat_lt (bs := (elementDigits x).drop 22)
    fun d hd ↦ elementDigits_lt x d (List.mem_of_mem_drop hd)
  rw [List.length_drop, length_elementDigits] at h
  exact lt_of_lt_of_le h (by norm_num)

theorem qNat_lt (x : E) : qNat x < 2 ^ 64 := by
  have h := leNat_lt (bs := ((elementDigits x).drop 6).take 8)
    fun d hd ↦ elementDigits_lt x d (List.mem_of_mem_drop (List.mem_of_mem_take hd))
  rw [List.length_take, List.length_drop, length_elementDigits] at h
  exact lt_of_lt_of_le h (by norm_num)

theorem rNat_lt (x : E) : rNat x < 2 ^ 64 := by
  have h := leNat_lt (bs := ((elementDigits x).drop 14).take 8)
    fun d hd ↦ elementDigits_lt x d (List.mem_of_mem_drop (List.mem_of_mem_take hd))
  rw [List.length_take, List.length_drop, length_elementDigits] at h
  exact lt_of_lt_of_le h (by norm_num)

/-- **An element's four pieces, as words of numbers.** -/
theorem elementPieces_nat (x : E) :
    elementPieces x = [word (2 ^ 16 * pNat x) 0, word (qNat x) 0, word (rNat x) 0,
      word (sNat x) 0] := by
  rw [elementPieces_eq, pNat, qNat, rNat, sNat]
  refine congrArg₂ _ (congrArg (word · 0) ?_) rfl
  simp only [leNat]
  ring

/-- The digits of elements from element `j` on. -/
theorem drop_flatMap_elementDigits : ∀ (xs : List E) (j : ℕ) (hj : j < xs.length),
    (xs.flatMap elementDigits).drop (24 * j) =
      elementDigits xs[j] ++ (xs.flatMap elementDigits).drop (24 * (j + 1))
  | x :: xs, 0, _ => by
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, Nat.zero_add, Nat.mul_one,
      List.drop_left' (length_elementDigits x)]
    rfl
  | x :: xs, j + 1, hj => by
    rw [List.flatMap_cons, show 24 * (j + 1) = (elementDigits x).length + 24 * j by
        rw [length_elementDigits]; ring,
      show 24 * (j + 1 + 1) = (elementDigits x).length + 24 * (j + 1) by
        rw [length_elementDigits]; ring,
      ← List.drop_drop, ← List.drop_drop, List.drop_left,
      drop_flatMap_elementDigits xs j (by simpa using hj)]
    rfl

/-- The digits of a claim past its root are its elements'. -/
theorem drop_claimDigits {rs : List ℕ} (hrs : rs.length = 5) (n : ℕ) (xs : List E) (m : ℕ) :
    (claimDigits n rs xs).drop (42 + m) = (xs.flatMap elementDigits).drop m := by
  rw [claimDigits, show 42 + m = (40 + m) + 1 + 1 by ring, List.drop_succ_cons,
    List.drop_succ_cons, show 40 + m = (rs.flatMap digits8).length + m by
      rw [length_flatMap_digits8, hrs],
    ← List.drop_drop, List.drop_left]

section Lanes

variable {rs : List ℕ} (hrs : rs.length = 5) (n : ℕ) (xs : List E) (j : ℕ) (hj : j < xs.length)

include hrs hj

/-- **Lane `6 + 3 j` of a claim** is element `j`'s piece `Q`. -/
theorem chunkNat_claim_q : chunkNat (claimDigits n rs xs) (6 + 3 * j) = qNat xs[j] := by
  rw [chunkNat, show 8 * (6 + 3 * j) = 42 + (24 * j + 6) by ring, drop_claimDigits hrs,
    ← List.drop_drop, drop_flatMap_elementDigits xs j hj,
    List.drop_append_of_le_length (by rw [length_elementDigits]; norm_num),
    List.take_append_of_le_length (by rw [List.length_drop, length_elementDigits]; norm_num)]
  rfl

/-- **Lane `7 + 3 j` of a claim** is element `j`'s piece `R`. -/
theorem chunkNat_claim_r : chunkNat (claimDigits n rs xs) (7 + 3 * j) = rNat xs[j] := by
  rw [chunkNat, show 8 * (7 + 3 * j) = 42 + (24 * j + 14) by ring, drop_claimDigits hrs,
    ← List.drop_drop, drop_flatMap_elementDigits xs j hj,
    List.drop_append_of_le_length (by rw [length_elementDigits]; norm_num),
    List.take_append_of_le_length (by rw [List.length_drop, length_elementDigits]; norm_num)]
  rfl

/-- The eight bytes from an element's byte `22`: its last two, then what follows it. -/
private theorem chunk_s : ((claimDigits n rs xs).drop (8 * (8 + 3 * j))).take 8 =
    (elementDigits xs[j]).drop 22 ++ ((xs.flatMap elementDigits).drop (24 * (j + 1))).take 6 := by
  rw [show 8 * (8 + 3 * j) = 42 + (24 * j + 22) by ring, drop_claimDigits hrs,
    ← List.drop_drop, drop_flatMap_elementDigits xs j hj,
    List.drop_append_of_le_length (by rw [length_elementDigits]; norm_num), List.take_append,
    List.take_of_length_le (by rw [List.length_drop, length_elementDigits]; norm_num),
    List.length_drop,
    length_elementDigits]

/-- **Lane `8 + 3 j` of a claim**, an element following: element `j`'s piece `S`, then the next
one's piece `P`. -/
theorem chunkNat_claim_s (hj1 : j + 1 < xs.length) :
    chunkNat (claimDigits n rs xs) (8 + 3 * j) = sNat xs[j] + 2 ^ 16 * pNat xs[j + 1] := by
  rw [chunkNat, chunk_s hrs n xs j hj, drop_flatMap_elementDigits xs (j + 1) hj1,
    List.take_append_of_le_length (by rw [length_elementDigits]; norm_num), leNat_append,
    List.length_drop, length_elementDigits]
  rfl

/-- **The last lane of a claim** is its last element's piece `S`. -/
theorem chunkNat_claim_last (hj1 : j + 1 = xs.length) :
    chunkNat (claimDigits n rs xs) (8 + 3 * j) = sNat xs[j] := by
  have hnil : (xs.flatMap elementDigits).drop (24 * xs.length) = [] :=
    List.drop_eq_nil_of_le (by rw [length_flatMap_elementDigits])
  rw [chunkNat, chunk_s hrs n xs j hj, hj1, hnil, List.take_nil, List.append_nil]
  rfl

end Lanes

/-- **Lanes `0` to `5` of a claim**: the version, `n` and the root's lanes two bytes up, then the
first element's piece `P`. -/
theorem chunkNat_claim_head {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64)
    (h2 : r2 < 2 ^ 64) (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) (n : ℕ) (x : E) (xs : List E) :
    let D := claimDigits n [r0, r1, r2, r3, r4] (x :: xs)
    chunkNat D 0 = 1 + 2 ^ 8 * n + 2 ^ 16 * (r0 % 2 ^ 48) ∧
      chunkNat D 1 = r0 / 2 ^ 48 + 2 ^ 16 * (r1 % 2 ^ 48) ∧
      chunkNat D 2 = r1 / 2 ^ 48 + 2 ^ 16 * (r2 % 2 ^ 48) ∧
      chunkNat D 3 = r2 / 2 ^ 48 + 2 ^ 16 * (r3 % 2 ^ 48) ∧
      chunkNat D 4 = r3 / 2 ^ 48 + 2 ^ 16 * (r4 % 2 ^ 48) ∧
      chunkNat D 5 = r4 / 2 ^ 48 + 2 ^ 16 * pNat x := by
  intro D
  have h6 : ∀ rest : List ℕ, ((elementDigits x ++ rest).take 6) = (elementDigits x).take 6 :=
    fun rest ↦ List.take_append_of_le_length (by rw [length_elementDigits]; norm_num)
  simp only [D, claimDigits, chunkNat, List.flatMap_cons, List.flatMap_nil, digits8_eq,
      List.append_nil,
    List.cons_append, List.nil_append, Nat.reduceMul, List.drop_succ_cons,
    List.drop_zero, List.take_succ_cons, List.take_zero, leNat, h6, pNat]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## The lane an element starts in -/

/-- The two bytes before element `e` of a claim, in the lane it starts in: the root's last two
before the first element, else the element before's piece `S`. -/
def carryNat (r4 : ℕ) (xs : List E) (e : ℕ) : ℕ :=
  if e = 0 then r4 / 2 ^ 48 else sNat (xs.getD (e - 1) 0)

theorem carryNat_lt {r4 : ℕ} (h4 : r4 < 2 ^ 64) (xs : List E) (e : ℕ) :
    carryNat r4 xs e < 2 ^ 16 := by
  rw [carryNat]
  split_ifs
  · omega
  · exact sNat_lt _

section Carry

variable {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64) (h2 : r2 < 2 ^ 64)
  (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) (n : ℕ) (xs : List E) {e : ℕ}

include h0 h1 h2 h3 h4

/-- **Lane `5 + 3 e` of a claim**, where element `e` starts: the two bytes before it, then its
piece `P`. -/
theorem chunkNat_claim_p (he : e < xs.length) :
    chunkNat (claimDigits n [r0, r1, r2, r3, r4] xs) (5 + 3 * e) =
      carryNat r4 xs e + 2 ^ 16 * pNat xs[e] := by
  rcases e with _ | e
  · rcases xs with _ | ⟨x, xs⟩
    · exact absurd he (Nat.lt_irrefl 0)
    · exact (chunkNat_claim_head h0 h1 h2 h3 h4 n x xs).2.2.2.2.2
  · rw [show 5 + 3 * (e + 1) = 8 + 3 * e by ring,
      chunkNat_claim_s rfl n xs e (Nat.lt_of_succ_lt he) he, carryNat,
          ite_eq_right (Nat.succ_ne_zero e),
      Nat.add_sub_cancel, List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt he)]

omit h0 h1 h2 h3 h4 in
/-- Past its last lane a claim has no bytes. -/
theorem chunkNat_claim_past {k : ℕ} (hk : 6 + 3 * xs.length ≤ k) :
    chunkNat (claimDigits n [r0, r1, r2, r3, r4] xs) k = 0 :=
  chunkNat_of_le (by rw [length_claimDigits, List.length_cons, List.length_cons, List.length_cons,
    List.length_cons, List.length_cons, List.length_nil]; omega)

omit h0 h1 h2 h3 h4 in
/-- **The last lane of a claim**, after its last element: that element's piece `S`. -/
theorem chunkNat_claim_end (he : e = xs.length) (hpos : 0 < e) :
    chunkNat (claimDigits n [r0, r1, r2, r3, r4] xs) (5 + 3 * e) = carryNat r4 xs e := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hlt : e < xs.length := by omega
  rw [show 5 + 3 * (e + 1) = 8 + 3 * e by ring, chunkNat_claim_last rfl n xs e hlt he, carryNat,
    ite_eq_right (Nat.succ_ne_zero e), Nat.add_sub_cancel, List.getD_eq_getElem _ _ hlt]

end Carry

/-! ## The input of an out-of-domain coordinate's hash -/

/-- **The bytes an out-of-domain coordinate's hash starts with, as numbers**: the tag
`leanPCS-ood`, the version, `n` and the root's lanes `rs`. -/
def oodDigits (n : ℕ) (rs : List ℕ) : List ℕ :=
  [108, 101, 97, 110, 80, 67, 83, 45, 111, 111, 100, 1, n] ++ rs.flatMap digits8

theorem length_oodDigits (n : ℕ) (rs : List ℕ) : (oodDigits n rs).length = 13 + 8 * rs.length := by
  rw [oodDigits, List.length_append, length_flatMap_digits8]
  rfl

theorem oodDigits_lt {n : ℕ} (hn : n < 256) (rs : List ℕ) : ∀ d ∈ oodDigits n rs, d < 256 := by
  intro d hd
  rw [oodDigits, List.mem_append, List.mem_flatMap] at hd
  rcases hd with hd | ⟨r, -, hd⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  · exact digits8_lt r d hd

/-- **The hash input of an out-of-domain coordinate, before its counter byte, is its digits.** -/
theorem oodBytes_eq_digits (n : ℕ) (root : Digest320) :
    "leanPCS-ood".toUTF8.toList ++ [version.toUInt8, n.toUInt8] ++ LeanPcs.digestBytes root =
      (oodDigits n (root.toList.map UInt64.toNat)).map UInt8.ofNat := by
  rw [show "leanPCS-ood".toUTF8.toList =
      ([108, 101, 97, 110, 80, 67, 83, 45, 111, 111, 100] : List ℕ).map UInt8.ofNat by
    decide +kernel, oodDigits]
  simp only [List.map_cons, List.map_flatMap, List.flatMap_map, ← wordBytes_eq_digits,
    LeanPcs.digestBytes, List.cons_append, List.nil_append, List.map_nil]
  rfl

/-- **The lanes of an out-of-domain coordinate's hash input**: the tag, the version and `n`, then
the root's lanes five bytes up. -/
theorem chunkNat_ood {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64)
    (h2 : r2 < 2 ^ 64) (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) (n : ℕ) :
    let D := oodDigits n [r0, r1, r2, r3, r4]
    chunkNat D 0 = 3266028167502062956 ∧
      chunkNat D 1 = 23359343 + 2 ^ 32 * n + 2 ^ 40 * (r0 % 2 ^ 24) ∧
      chunkNat D 2 = r0 / 2 ^ 24 + 2 ^ 40 * (r1 % 2 ^ 24) ∧
      chunkNat D 3 = r1 / 2 ^ 24 + 2 ^ 40 * (r2 % 2 ^ 24) ∧
      chunkNat D 4 = r2 / 2 ^ 24 + 2 ^ 40 * (r3 % 2 ^ 24) ∧
      chunkNat D 5 = r3 / 2 ^ 24 + 2 ^ 40 * (r4 % 2 ^ 24) ∧
      chunkNat D 6 = r4 / 2 ^ 24 ∧ chunkNat D 7 = 0 := by
  intro D
  simp only [D, oodDigits, chunkNat, List.flatMap_cons, List.flatMap_nil, digits8_eq,
    List.append_nil, List.cons_append, List.nil_append, Nat.reduceMul, List.drop_succ_cons,
    List.drop_zero, List.take_succ_cons, List.take_zero, List.take_nil, List.drop_nil, leNat]
  refine ⟨trivial, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩

end
end LeanVM.Guest.B1.Pcs
