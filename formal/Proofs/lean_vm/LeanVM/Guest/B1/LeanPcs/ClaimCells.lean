/-
  LeanVM.Guest.B1.LeanPcs.ClaimCells

  The cells `lean_pcs_claim` writes, as the cells of the claim's bytes: from the root's lanes and the
  elements' pieces to `cellsOfDigits`.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ClaimDigits
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The claim's cells, from pieces

`lean_pcs_claim` (`LeanVM/Guest/Program/`) writes the claim's cells as sums of pieces: the root's lanes two
bytes up, then for each pair of elements three cells and a carry, the two lanes the next pair's
first cell starts from. Each such sum is a cell of the claim's digits (`cellAt`) or a carry
(`carryCell`):

* `head_cells`: the first two cells and the first carry, from the root's lanes;
* `pair_cells`: a pair's three cells and the next carry, from the carry and the two elements'
  pieces;
* `odd_cells`, `even_cell`: the last cells, for an odd and an even number of variables;
* `ood_cells`: the four words an out-of-domain coordinate's hash starts from.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

/-! ## Cells and carries of digits -/

/-- Cell `c` of bytes given as numbers: its lanes `2 c` and `2 c + 1`. -/
def cellAt (D : List ℕ) (c : ℕ) : E := Sig.cellOf (chunkNat D (2 * c)) (chunkNat D (2 * c + 1))

theorem cellsOfDigits_eq (D : List ℕ) (len : ℕ) :
    cellsOfDigits D len = (List.range len).map (cellAt D) := rfl

theorem getElem_cellsOfDigits' (D : List ℕ) (len c : ℕ) (hc : c < (cellsOfDigits D len).length) :
    (cellsOfDigits D len)[c] = cellAt D c := getElem_cellsOfDigits D len c hc

/-- **The carry before pair `j`**: the lane `4 + 6 j` and the first two bytes of the lane after
it, which the pair's first element completes. -/
def carryCell (D : List ℕ) (j : ℕ) : E :=
  Sig.cellOf (chunkNat D (4 + 6 * j)) (chunkNat D (5 + 6 * j) % 2 ^ 16)

/-- The carries of the first `p` pairs and the one after them. -/
def carryCells (D : List ℕ) (p : ℕ) : List E := (List.range (p + 1)).map (carryCell D)

@[simp] theorem length_carryCells (D : List ℕ) (p : ℕ) : (carryCells D p).length = p + 1 := by
  simp [carryCells]

theorem getElem_carryCells (D : List ℕ) (p j : ℕ) (hj : j < (carryCells D p).length) :
    (carryCells D p)[j] = carryCell D j := by
  simp [carryCells]

/-- Two words of `K` as a cell: `a + Y_TOWER·b`. -/
theorem word_pack (a b : ℕ) : word a 0 + word 0 1 * word b 0 = Sig.cellOf a b := by
  rw [word_y, Sig.pack_y]

/-- A word of two limbs is the cell of its numbers. -/
theorem word_eq_cellOf (a b : ℕ) : word a b = Sig.cellOf a b := by
  rw [word, Sig.cellOf, K.ofBits_zero]

/-- A piece two bytes up joins a cell whose high lane holds two bytes. -/
theorem cellOf_add_piece {a b : ℕ} (p : ℕ) (hb : b < 2 ^ 16) :
    Sig.cellOf a b + word 0 1 * word (2 ^ 16 * p) 0 = Sig.cellOf a (b + 2 ^ 16 * p) := by
  rw [← word_pack, add_assoc, ← mul_add, word_add_disjoint p hb, word_pack]

section Claim

variable {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64) (h2 : r2 < 2 ^ 64)
  (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) (n : ℕ) (xs : List E)

include h0 h1 h2 h3 h4

/-- The first two bytes of the lane element `e` starts in, or of the lane after the last
element. -/
theorem chunk_p_mod {e : ℕ} (he : e ≤ xs.length) (hx : 0 < xs.length) :
    chunkNat (claimDigits n [r0, r1, r2, r3, r4] xs) (5 + 3 * e) % 2 ^ 16 = carryNat r4 xs e := by
  have hc := carryNat_lt h4 xs e
  rcases Nat.lt_or_ge e xs.length with hlt | hge
  · rw [chunkNat_claim_p h0 h1 h2 h3 h4 n xs hlt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · have hee : e = xs.length := Nat.le_antisymm he hge
    rw [chunkNat_claim_end n xs hee (hee ▸ hx), Nat.mod_eq_of_lt hc]

/-- The rest of the lane element `e` starts in is its piece `P`. -/
theorem chunk_p_div {e : ℕ} (he : e < xs.length) :
    chunkNat (claimDigits n [r0, r1, r2, r3, r4] xs) (5 + 3 * e) / 2 ^ 16 = pNat xs[e] := by
  have hc := carryNat_lt h4 xs e
  rw [chunkNat_claim_p h0 h1 h2 h3 h4 n xs he, Nat.add_mul_div_left _ _ (by norm_num),
    Nat.div_eq_of_lt hc, Nat.zero_add]

/-- A carry joined by the piece `P` of the element starting in its lane is that cell. -/
private theorem carry_add_piece {j : ℕ} (hj : 2 * j < xs.length) :
    carryCell (claimDigits n [r0, r1, r2, r3, r4] xs) j +
        word 0 1 * word (2 ^ 16 * pNat xs[2 * j]) 0 =
      cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) (2 + 3 * j) := by
  rw [carryCell, cellOf_add_piece _ (Nat.mod_lt _ (by norm_num)), cellAt,
    show 2 * (2 + 3 * j) = 4 + 6 * j by ring, show 4 + 6 * j + 1 = 5 + 6 * j by ring,
    show 5 + 6 * j = 5 + 3 * (2 * j) by ring, ← chunk_p_div h0 h1 h2 h3 h4 n xs hj,
    Nat.mod_add_div]

/-- **A pair's cells**: the carry joined by the first element's piece `P`, its `Q` and `R`, its
`S` with the second's `P` and `Q`, and the next carry, the second's `R` and `S`. -/
theorem pair_cells {j : ℕ} (hj : 2 * j + 1 < xs.length) :
    let D := claimDigits n [r0, r1, r2, r3, r4] xs
    carryCell D j + word 0 1 * word (2 ^ 16 * pNat xs[2 * j]) 0 = cellAt D (2 + 3 * j) ∧
      Sig.cellOf (qNat xs[2 * j]) (rNat xs[2 * j]) = cellAt D (3 + 3 * j) ∧
      Sig.cellOf (sNat xs[2 * j] + 2 ^ 16 * pNat xs[2 * j + 1]) (qNat xs[2 * j + 1]) =
        cellAt D (4 + 3 * j) ∧
      Sig.cellOf (rNat xs[2 * j + 1]) (sNat xs[2 * j + 1]) = carryCell D (j + 1) := by
  intro D
  have hj0 : 2 * j < xs.length := by omega
  refine ⟨carry_add_piece h0 h1 h2 h3 h4 n xs hj0, ?_, ?_, ?_⟩
  · rw [cellAt, show 2 * (3 + 3 * j) = 6 + 3 * (2 * j) by ring,
      show 6 + 3 * (2 * j) + 1 = 7 + 3 * (2 * j) by ring, chunkNat_claim_q rfl n xs _ hj0,
      chunkNat_claim_r rfl n xs _ hj0]
  · rw [cellAt, show 2 * (4 + 3 * j) = 5 + 3 * (2 * j + 1) by ring,
      show 5 + 3 * (2 * j + 1) + 1 = 6 + 3 * (2 * j + 1) by ring,
      chunkNat_claim_p h0 h1 h2 h3 h4 n xs hj, chunkNat_claim_q rfl n xs _ hj, carryNat,
      ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj0]
  · rw [carryCell, show 4 + 6 * (j + 1) = 7 + 3 * (2 * j + 1) by ring,
      show 5 + 6 * (j + 1) = 5 + 3 * (2 * j + 2) by ring, chunkNat_claim_r rfl n xs _ hj,
      chunk_p_mod h0 h1 h2 h3 h4 n xs (by omega) (by omega), carryNat,
      ite_eq_right (by omega), show 2 * j + 2 - 1 = 2 * j + 1 by omega,
      List.getD_eq_getElem _ _ hj]

/-- **The last three cells of a claim of an odd number of variables**: the carry joined by the
value's piece `P`, its `Q` and `R`, and its `S`. -/
theorem odd_cells {p : ℕ} (hp : 2 * p + 1 = xs.length) :
    let D := claimDigits n [r0, r1, r2, r3, r4] xs
    carryCell D p + word 0 1 * word (2 ^ 16 * pNat xs[2 * p]) 0 = cellAt D (2 + 3 * p) ∧
      Sig.cellOf (qNat xs[2 * p]) (rNat xs[2 * p]) = cellAt D (3 + 3 * p) ∧
      word (sNat xs[2 * p]) 0 = cellAt D (4 + 3 * p) := by
  intro D
  have hp0 : 2 * p < xs.length := by omega
  refine ⟨carry_add_piece h0 h1 h2 h3 h4 n xs hp0, ?_, ?_⟩
  · rw [cellAt, show 2 * (3 + 3 * p) = 6 + 3 * (2 * p) by ring,
      show 6 + 3 * (2 * p) + 1 = 7 + 3 * (2 * p) by ring, chunkNat_claim_q rfl n xs _ hp0,
      chunkNat_claim_r rfl n xs _ hp0]
  · rw [cellAt, show 2 * (4 + 3 * p) = 5 + 3 * (2 * p + 1) by ring,
      chunkNat_claim_end n xs hp (by omega),
      chunkNat_claim_past n xs (by omega), carryNat, ite_eq_right (Nat.succ_ne_zero _),
      Nat.add_sub_cancel, List.getD_eq_getElem _ _ hp0]
    exact word_eq_cellOf _ _

omit h0 h1 h2 h3 in
/-- **The last cell of a claim of an even number of variables** is the last carry. -/
theorem even_cell {p : ℕ} (hp : 2 * p = xs.length) (hpos : 0 < p) :
    carryCell (claimDigits n [r0, r1, r2, r3, r4] xs) p =
      cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) (2 + 3 * p) := by
  rw [carryCell, cellAt, show 2 * (2 + 3 * p) = 4 + 6 * p by ring,
    show 4 + 6 * p + 1 = 5 + 6 * p by ring, show 5 + 6 * p = 5 + 3 * (2 * p) by ring,
    chunkNat_claim_end n xs hp (by omega),
    Nat.mod_eq_of_lt (carryNat_lt h4 xs _)]

end Claim

/-- **The first two cells of a claim and its first carry**, as `lean_pcs_claim` sums them from `n`'s
word and the root's lanes' pieces. -/
theorem head_cells {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64) (h2 : r2 < 2 ^ 64)
    (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) {n : ℕ} (hn : n < 256) (xs : List E)
    (hx : 0 < xs.length) :
    let D := claimDigits n [r0, r1, r2, r3, r4] xs
    word 1 0 + word n 0 * word 256 0 + word (r0 % 2 ^ 48) 0 * word 65536 0 +
        word 0 1 * (word (r0 / 2 ^ 48) 0 + word (r1 % 2 ^ 48) 0 * word 65536 0) = cellAt D 0 ∧
      word (r1 / 2 ^ 48) 0 + word (r2 % 2 ^ 48) 0 * word 65536 0 +
        word 0 1 * (word (r2 / 2 ^ 48) 0 + word (r3 % 2 ^ 48) 0 * word 65536 0) = cellAt D 1 ∧
      word (r3 / 2 ^ 48) 0 + word (r4 % 2 ^ 48) 0 * word 65536 0 +
        word 0 1 * word (r4 / 2 ^ 48) 0 = carryCell D 0 := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_length_pos hx
  intro D
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := chunkNat_claim_head h0 h1 h2 h3 h4 n x xs
  have e5' := chunk_p_mod h0 h1 h2 h3 h4 n (x :: xs) (e := 0) (Nat.zero_le _) hx
  simp (disch := omega) only [word_add_shl 8 (c := 256) (by norm_num),
    word_add_shl 16 (c := 65536) (by norm_num), word_pack]
  refine ⟨?_, ?_, ?_⟩
  · rw [cellAt, e0, e1]
    exact congrArg₂ Sig.cellOf (by omega) (by omega)
  · rw [cellAt, e2, e3]
    exact congrArg₂ Sig.cellOf (by omega) (by omega)
  · rw [carryCell, e4, e5', carryNat, ite_eq_left rfl]
    exact congrArg₂ Sig.cellOf (by omega) rfl

/-- **The four words an out-of-domain coordinate's hash starts from**, as `lean_pcs_claim` sums them
from `n`'s word and the root's lanes' pieces: the cells of `oodDigits`. -/
theorem ood_cells {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64) (h2 : r2 < 2 ^ 64)
    (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) {n : ℕ} (hn : n < 256) :
    cellsOfDigits (oodDigits n [r0, r1, r2, r3, r4]) 4 =
      [litField (guest_const% LEAN_PCS_OOD_HEAD) +
          word 0 1 * (word n 0 * word 4294967296 0 + word (r0 % 2 ^ 24) 0 * word 1099511627776 0),
        word (r0 / 2 ^ 24) 0 + word (r1 % 2 ^ 24) 0 * word 1099511627776 0 +
          word 0 1 * (word (r1 / 2 ^ 24) 0 + word (r2 % 2 ^ 24) 0 * word 1099511627776 0),
        word (r2 / 2 ^ 24) 0 + word (r3 % 2 ^ 24) 0 * word 1099511627776 0 +
          word 0 1 * (word (r3 / 2 ^ 24) 0 + word (r4 % 2 ^ 24) 0 * word 1099511627776 0),
        word (r4 / 2 ^ 24) 0] := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := chunkNat_ood h0 h1 h2 h3 h4 n
  have hc0 : ∀ lo hi : ℕ, hi < 2 ^ 32 → word lo hi +
      word 0 1 * (word n 0 * word 4294967296 0 + word (r0 % 2 ^ 24) 0 * word 1099511627776 0) =
      Sig.cellOf lo (hi + 2 ^ 32 * n + 2 ^ 40 * (r0 % 2 ^ 24)) := fun lo hi hhi ↦ by
    rw [show word lo hi = word lo 0 + word 0 1 * word hi 0 by rw [word_pack, word_eq_cellOf],
      add_assoc, ← mul_add, word_shl 32 (by norm_num) (by omega),
      word_add_shl 40 (by norm_num) (by omega) (by omega),
      show 4294967296 * n + 1099511627776 * (r0 % 2 ^ 24) =
        2 ^ 32 * (n + 256 * (r0 % 2 ^ 24)) by ring,
      word_add_disjoint _ hhi, word_pack]
    exact congrArg (Sig.cellOf _) (by ring)
  have hhi : guest_const% LEAN_PCS_OOD_HEAD / u64Bound % u64Bound < 2 ^ 32 := by decide
  rw [litField, hc0 _ _ hhi]
  simp (disch := omega) only [word_add_shl 40 (c := 1099511627776) (by norm_num), word_pack]
  simp only [cellsOfDigits, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Nat.reduceMul, Nat.reduceAdd, e0, e1, e2, e3, e4, e5, e6, e7]
  refine List.cons_eq_cons.mpr ⟨rfl, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, ?_⟩⟩⟩
  · exact congrArg₂ Sig.cellOf (by omega) (by omega)
  · exact congrArg₂ Sig.cellOf (by omega) (by omega)
  · exact congrArg (· :: []) (word_eq_cellOf _ _).symm

end
end LeanVM.Guest.B1.LeanPcs
