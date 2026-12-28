/-
  LeanVM.Guest.B1.LeanPcs.HashShape

  The shapes of a claim's and a statement's hashes: the constants the guest sets by size, and what
  they are.
-/

module

public import LeanVM.Guest.B1.LeanPcs.HashBytes
public import LeanVM.Guest.B1.LeanPcs.AbsorbRef
public import LeanVM.Core.Pow
public import LeanVM.Guest.B1.LeanPcs.Shape
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Protocol.LeanPcs.Ladder
import LeanVM.Core.Value.Tower

/-!
# The hashes' shapes, by size

`lean_pcs_claim_shape(n)` and `lean_pcs_statement_shape(k)` give the constants a claim's and a
statement's hashes need: the pairs of whole blocks and the tail of each hash, and the word each adds
to the cell of the message's end, SHAKE256's padding byte, after the count byte for a statement.
Every size's constants are what `tail_shake` asks of the message's length (`ShakeShapeOk`), decided
once (`claimShape_ok`, `statementShape_ok`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## The tags' cells -/

/-- `LEAN_PCS_CLAIM_TAG_0`: the claim tag's first cell. -/
def claimTag0 : E := litField (guest_const% LEAN_PCS_CLAIM_TAG_0)

/-- `LEAN_PCS_CLAIM_TAG_1`: the claim tag's second cell. -/
def claimTag1 : E := litField (guest_const% LEAN_PCS_CLAIM_TAG_1)

/-- The claim tag's two cells. -/
def claimTagCells : List E := [claimTag0, claimTag1]

/-- `LEAN_PCS_OOD_HEAD`: the out-of-domain tag and the version, the first twelve bytes of an
out-of-domain coordinate's hash input. -/
def oodHead : E := litField (guest_const% LEAN_PCS_OOD_HEAD)

/-! ## A hash's shape, as arithmetic -/

/-- The cell of the message's end, among a hash's cells at `p` pairs and the tail `s`. -/
def hashLast (p s : ℕ) : ℕ := pairCells * p + tailOff (tailOdd s) + tailJ s

/-- **A message of `D` bytes is hashed in `p` pairs and the tail `s`**: the message's end is in
the cell `hashLast p s`, and it has `2 p` whole blocks, one more if the tail is odd. -/
def ShakeShapeOk (D p s : ℕ) : Prop :=
  s < leanPcsTails ∧ p < 64 ∧ D / 16 = hashLast p s ∧
    D / rate = 2 * p + (if tailOdd s then 1 else 0)

instance (D p s : ℕ) : Decidable (ShakeShapeOk D p s) := by unfold ShakeShapeOk; infer_instance

/-! ## The pad -/

/-- **The word a claim's hash adds to the cell of the message's end**, the message ending at byte
`off` of it: SHAKE256's `0x1F`. -/
theorem pad_eq {D off : ℕ} (hD : D % 16 = off) (ho : off = 2 ∨ off = 10) :
    litField (31 * 2 ^ (8 * off)) = byteCell D 0x1F := by
  have h : ∀ off ∈ [2, 10], litField (31 * 2 ^ (8 * off)) = byteCell off 0x1F := by decide
  have e : byteCell D 0x1F = byteCell off 0x1F :=
    byteCell_congr _ (by rw [hD]; rcases ho with rfl | rfl <;> rfl)
  rw [e]
  exact h off (by simpa using ho)

/-! ## A claim's hashes -/

/-- The last cell of a claim of `n` variables, among its cells. -/
def claimLast (n : ℕ) : ℕ := (11 + 3 * n) / 2

/-- The whole blocks of the tag and a claim of `n` variables. -/
def claimWhole (n : ℕ) : ℕ := (122 + 24 * n) / 136

/-- The whole blocks of a claim of `n` variables, the seed's input. -/
def seedWhole (n : ℕ) : ℕ := (90 + 24 * n) / 136

/-- The byte after a claim of `n` variables, within its last cell. -/
def claimOff (n : ℕ) : ℕ := 10 - 8 * (n % 2)

/-- The tail of the hash of the tag and a claim of `n` variables. -/
def claimSel (n : ℕ) : ℕ := 2 + claimLast n - 17 * claimWhole n / 2 + 9 * (claimWhole n % 2)

/-- The tail of the hash of a claim of `n` variables, the seed's. -/
def seedSel (n : ℕ) : ℕ := claimLast n - 17 * seedWhole n / 2 + 9 * (seedWhole n % 2)

/-- **`lean_pcs_claim_shape(n)`**: `g` to the elements' pairs, `n`'s parity, `g` to the last claim
cell, the block pairs and the tail of the claim hash's SHAKE256 (of the tag and the claim) and of
the seed's (of the claim), and what both add to the last claim cell. -/
def claimShape (n : ℕ) : List E :=
  [word (2 ^ (n / 2 + 1)) 0, word (n % 2) 0, word (2 ^ claimLast n) 0,
    word (2 ^ (claimWhole n / 2)) 0, word (2 ^ claimSel n) 0,
    word (2 ^ (seedWhole n / 2)) 0, word (2 ^ seedSel n) 0, litField (31 * 2 ^ (8 * claimOff n))]

/-- **Every size's claim is hashed as its shape says**: the tag and the claim in
`claimWhole n / 2` pairs and the tail `claimSel n`, over the tag's two cells and the claim's; the
claim in `seedWhole n / 2` pairs and the tail `seedSel n`, over the claim's cells; and the claim
ends at byte `claimOff n` of its last cell. -/
theorem claimShape_ok {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    ShakeShapeOk (122 + 24 * n) (claimWhole n / 2) (claimSel n) ∧
      hashLast (claimWhole n / 2) (claimSel n) = claimLast n + 2 ∧
      ShakeShapeOk (90 + 24 * n) (seedWhole n / 2) (seedSel n) ∧
      hashLast (seedWhole n / 2) (seedSel n) = claimLast n ∧
      (122 + 24 * n) % 16 = claimOff n ∧ (90 + 24 * n) % 16 = claimOff n ∧
      (claimOff n = 2 ∨ claimOff n = 10) ∧ claimSel n < 64 ∧ seedSel n < 64 := by
  have h : ∀ n ∈ LeanPcs.sizes,
      ShakeShapeOk (122 + 24 * n) (claimWhole n / 2) (claimSel n) ∧
      hashLast (claimWhole n / 2) (claimSel n) = claimLast n + 2 ∧
      ShakeShapeOk (90 + 24 * n) (seedWhole n / 2) (seedSel n) ∧
      hashLast (seedWhole n / 2) (seedSel n) = claimLast n ∧
      (122 + 24 * n) % 16 = claimOff n ∧ (90 + 24 * n) % 16 = claimOff n ∧
      (claimOff n = 2 ∨ claimOff n = 10) ∧ claimSel n < 64 ∧ seedSel n < 64 := by
    decide +kernel
  exact h n (LeanPcs.mem_sizes h16 h32)

/-- The first three words of a claim's shape: `g` to the elements' pairs, the parity, `g` to the
last claim cell. -/
theorem claimShape_head {n : ℕ} (h32 : n ≤ 32) :
    (claimShape n).take 3 = [gen ^ (n / 2 + 1), word (n % 2) 0, gen ^ ((11 + 3 * n) / 2)] := by
  simp only [claimShape, List.take_succ_cons, List.take_zero, claimLast]
  rw [word_two_pow (by omega), word_two_pow (by omega)]

/-! ## A statement's hash -/

/-- `LEAN_PCS_PERIOD`: `34` claims, whose hashes are `1360` bytes, ten whole blocks. A statement's
shape repeats every `LEAN_PCS_PERIOD` claims (`statement_period`). -/
abbrev leanPcsPeriod : ℕ := guest_const% LEAN_PCS_PERIOD

/-- `LEAN_PCS_PERIOD_CELLS`: the whole cells of a period's hashes. -/
abbrev leanPcsPeriodCells : ℕ := guest_const% LEAN_PCS_PERIOD_CELLS

/-- `LEAN_PCS_PERIOD_PAIRS`: the block pairs of a period's hashes. -/
abbrev leanPcsPeriodPairs : ℕ := guest_const% LEAN_PCS_PERIOD_PAIRS

/-- The byte after the hashes of a statement of `k` claims, within the cell after their whole
cells. -/
def statementOff (k : ℕ) : ℕ := 8 * (k % 2)

/-- The tail of the hash of a statement of `k` claims. -/
def statementSel (k : ℕ) : ℕ :=
  2 + statementHalf k - 17 * statementWhole k / 2 + 9 * (statementWhole k % 2)

/-- **`lean_pcs_statement_shape(k)`**, `1 ≤ k ≤ LEAN_PCS_PERIOD`: `g` to the whole cells of the
hashes, `k`'s parity, `g` to the block pairs and to the tail of its hash, and, in the cell after the
whole cells, where the count byte goes and SHAKE256's padding byte after it. -/
def statementShape (k : ℕ) : List E :=
  [word (Pow.gpowM (statementHalf k)) 0, word (k % 2) 0, word (Pow.gpowM (statementWhole k / 2)) 0,
    word (Pow.gpowM (statementSel k)) 0, litField (2 ^ (8 * statementOff k)),
    litField (31 * 2 ^ (8 * statementOff k + 8))]

/-- **A statement's shape repeats every `LEAN_PCS_PERIOD` claims**: `LEAN_PCS_PERIOD · m` more claims
are `LEAN_PCS_PERIOD_CELLS · m` more whole cells and `LEAN_PCS_PERIOD_PAIRS · m` more block pairs, at
the same parity, tail and offset. -/
theorem statement_period (k m : ℕ) :
    statementHalf (k + leanPcsPeriod * m) = statementHalf k + leanPcsPeriodCells * m ∧
      statementWhole (k + leanPcsPeriod * m) / 2 = statementWhole k / 2 + leanPcsPeriodPairs * m ∧
      statementSel (k + leanPcsPeriod * m) = statementSel k ∧ (k + leanPcsPeriod * m) % 2 = k % 2 ∧
      statementOff (k + leanPcsPeriod * m) = statementOff k := by
  simp only [leanPcsPeriod, leanPcsPeriodCells, leanPcsPeriodPairs]
  have hH : statementHalf (k + 34 * m) = statementHalf k + 85 * m := by
    simp only [statementHalf]; omega
  have hW : statementWhole (k + 34 * m) = statementWhole k + 10 * m := by
    simp only [statementWhole]; omega
  have hO : statementOff (k + 34 * m) = statementOff k := by simp only [statementOff]; omega
  refine ⟨hH, by rw [hW]; omega, ?_, by omega, hO⟩
  rw [statementSel, statementSel, hH, hW,
    show 17 * (statementWhole k + 10 * m) / 2 = 17 * statementWhole k / 2 + 85 * m by omega,
    show 2 + (statementHalf k + 85 * m) = 2 + statementHalf k + 85 * m by omega,
    Nat.add_sub_add_right, show (statementWhole k + 10 * m) % 2 = statementWhole k % 2 by omega]

/-- **The word a statement's hash adds to the cell after the hashes' whole cells**: the count byte
`k` after the tag and the hashes, `32 + 40 k` bytes, then SHAKE256's `0x1F`. -/
def statementPad (k : ℕ) : E := byteCell (32 + 40 * k) k + byteCell (32 + 40 * k + 1) 0x1F

/-- **The pad from the count's word**: the count's word where the count byte goes, then the padding
byte, the shape's last two words. -/
theorem statementPad_eq (k : ℕ) :
    word k 0 * litField (2 ^ (8 * statementOff k)) + litField (31 * 2 ^ (8 * statementOff k + 8)) =
      statementPad k := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have e1 : (32 + 40 * k) % 16 = 0 := by omega
    have e2 : (32 + 40 * k + 1) % 16 = 1 := by omega
    have hl1 : litField (2 ^ (8 * (8 * 0))) = word 1 0 := by rw [litField, u64Bound]; congr 1
    have hl2 : litField (31 * 2 ^ (8 * (8 * 0) + 8)) = word 7936 0 := by rw [litField, u64Bound]; congr 1
    have hb1 : byteCell 0 k = word k 0 := by rw [byteCell, ite_pos' (by decide)]; congr 1; simp
    have hb2 : byteCell 1 0x1F = word 7936 0 := by rw [byteCell, ite_pos' (by decide)]
    rw [statementPad, ← byteCell_mod, e1, ← byteCell_mod (32 + 40 * k + 1), e2, statementOff, h,
      hl1, hl2, hb1, hb2, word_one, mul_one]
  · have e1 : (32 + 40 * k) % 16 = 8 := by omega
    have e2 : (32 + 40 * k + 1) % 16 = 9 := by omega
    have hl1 : litField (2 ^ (8 * (8 * 1))) = word 0 1 := by rw [litField, u64Bound]; congr 1
    have hl2 : litField (31 * 2 ^ (8 * (8 * 1) + 8)) = word 0 7936 := by rw [litField, u64Bound]; congr 1
    have hb1 : byteCell 8 k = word 0 k := by rw [byteCell, ite_neg' (by decide)]; congr 1; simp
    have hb2 : byteCell 9 0x1F = word 0 7936 := by rw [byteCell, ite_neg' (by decide)]
    have hy : word k 0 * word 0 1 = word 0 k := by
      rw [word_y, show word k 0 = ofK (K.ofBits k) from rfl, mul_comm,
        ← zero_add (y * ofK (K.ofBits k)), ← ofK_zero, ofK_add_y_mul_ofK]
      rfl
    rw [statementPad, ← byteCell_mod, e1, ← byteCell_mod (32 + 40 * k + 1), e2, statementOff, h,
      hl1, hl2, hb1, hb2, hy]

/-- **Every statement is hashed as its shape says**: the tag, the `40 k` bytes of the hashes and
the count byte in `statementWhole k / 2` pairs and the tail `statementSel k`, over the tag's two
cells, the hashes' whole cells and one more, which holds the count byte. One kernel check over the
counts. -/
theorem statementShape_ok {k : ℕ} (h1 : 1 ≤ k) (h255 : k ≤ guest_const% LEAN_PCS_MAX_CLAIMS) :
    ShakeShapeOk (32 + 40 * k + 1) (statementWhole k / 2) (statementSel k) ∧
      hashLast (statementWhole k / 2) (statementSel k) = statementHalf k + 2 ∧
      statementSel k < 64 ∧ statementHalf k < 2 ^ 20 := by
  have h : ∀ k ∈ List.range' 1 (guest_const% LEAN_PCS_MAX_CLAIMS),
      ShakeShapeOk (32 + 40 * k + 1) (statementWhole k / 2) (statementSel k) ∧
      hashLast (statementWhole k / 2) (statementSel k) = statementHalf k + 2 ∧
      statementSel k < 64 ∧ statementHalf k < 2 ^ 20 := by decide +kernel
  exact h k (by rw [List.mem_range'_1]; omega)

/-- **The shape's words** at `1 ≤ k ≤ LEAN_PCS_PERIOD` claims: `g` to the whole cells, the parity,
`g` to the pairs and to the tail, where the count byte goes and the padding byte. -/
theorem statementShape_words {k : ℕ} (h1 : 1 ≤ k) (hP : k ≤ leanPcsPeriod) :
    statementShape k = [gen ^ statementHalf k, word (k % 2) 0, gen ^ (statementWhole k / 2),
      gen ^ statementSel k, litField (2 ^ (8 * statementOff k)),
      litField (31 * 2 ^ (8 * statementOff k + 8))] := by
  obtain ⟨⟨-, hp, -⟩, -, hsel, hhalf⟩ := statementShape_ok h1 (by simp only [leanPcsPeriod] at hP; omega)
  rw [statementShape, word_gpowM hhalf, word_gpowM (by omega), word_gpowM (by omega)]

end
end LeanVM.Guest.B1.LeanPcs
