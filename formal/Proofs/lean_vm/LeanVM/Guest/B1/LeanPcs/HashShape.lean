/-
  LeanVM.Guest.B1.LeanPcs.HashShape

  The shapes of a claim's and a statement's hashes: the constants the guest sets by size, and what
  they are.
-/

module

public import LeanVM.Guest.B1.LeanPcs.HashBytes
public import LeanVM.Guest.B1.LeanPcs.AbsorbRef
public import LeanVM.Core.Pow
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Protocol.LeanPcs.Ladder

/-!
# The hashes' shapes, by size

`lean_pcs_claim_shape(n)` and `lean_pcs_statement_shape(k)` (`LeanVM/Guest/Program/`) give the constants a
claim's and a statement's hashes need: the pairs of whole blocks and the tail of each hash, and
the word each adds to the cell of the message's end: SHAKE256's padding byte, after the count byte
for a statement.

* `claimTag0`, `claimTag1`, `claimTagCells`, `oodHead`: the claim tag's two cells and the first
  cell of an out-of-domain coordinate's hash input, the guest's constants.
* `claimShape n`, `statementShape k`: the constants, in the guest's order.
* `ShakeShapeOk D p s`: what `tail_shake` asks of a message of `D` bytes absorbed in `p` pairs and
  the tail `s`, as arithmetic.
* `claimShape_ok`, `statementShape_ok`: every size's constants are such a shape, decided once.
* `pad_eq`, `statementPad_eq`: a claim's pad is the padding's first byte where the message ends,
  and a statement's the count byte there, then that byte.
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

/-- The whole cells of the hashes of a statement of `k` claims. -/
def statementHalf (k : ℕ) : ℕ := 5 * k / 2

/-- The whole blocks of the tag, the hashes and the count byte of a statement of `k` claims. -/
def statementWhole (k : ℕ) : ℕ := (33 + 40 * k) / 136

/-- The byte after the hashes of a statement of `k` claims, within the cell after their whole
cells. -/
def statementOff (k : ℕ) : ℕ := 8 * (k % 2)

/-- The tail of the hash of a statement of `k` claims. -/
def statementSel (k : ℕ) : ℕ :=
  2 + statementHalf k - 17 * statementWhole k / 2 + 9 * (statementWhole k % 2)

/-- **`lean_pcs_statement_shape(k)`**: `g` to the whole cells of the hashes, `k`'s parity, `g` to the
last lane, the block pairs and the tail of its hash, and what it adds to the cell after the whole
cells. -/
def statementShape (k : ℕ) : List E :=
  [word (2 ^ statementHalf k) 0, word (k % 2) 0, word (Pow.gpowM (5 * k - 1)) 0,
    word (2 ^ (statementWhole k / 2)) 0, word (2 ^ statementSel k) 0,
    litField (k * 2 ^ (8 * statementOff k) + 31 * 2 ^ (8 * statementOff k + 8))]

/-- **The word a statement's hash adds to the cell after the hashes' whole cells**: the count byte
`k` after the tag and the hashes, `32 + 40 k` bytes, then SHAKE256's `0x1F`. -/
def statementPad (k : ℕ) : E := byteCell (32 + 40 * k) k + byteCell (32 + 40 * k + 1) 0x1F

/-- The last word of a statement's shape is its pad. -/
theorem statementPad_eq {k : ℕ} (h1 : 1 ≤ k) (h16 : k ≤ 16) :
    litField (k * 2 ^ (8 * statementOff k) + 31 * 2 ^ (8 * statementOff k + 8)) =
      statementPad k := by
  have h : ∀ k ∈ List.range' 1 16,
      litField (k * 2 ^ (8 * statementOff k) + 31 * 2 ^ (8 * statementOff k + 8)) =
        statementPad k := by decide +kernel
  exact h k (by rw [List.mem_range'_1]; omega)

/-- **Every statement is hashed as its shape says**: the tag, the `40 k` bytes of the hashes and
the count byte in `statementWhole k / 2` pairs and the tail `statementSel k`, over the tag's two
cells, the hashes' whole cells and one more, which holds the count byte. -/
theorem statementShape_ok {k : ℕ} (h1 : 1 ≤ k) (h16 : k ≤ 16) :
    ShakeShapeOk (32 + 40 * k + 1) (statementWhole k / 2) (statementSel k) ∧
      hashLast (statementWhole k / 2) (statementSel k) = statementHalf k + 2 ∧
      statementSel k < 64 ∧ statementHalf k < 64 := by
  have h : ∀ k ∈ List.range' 1 16,
      ShakeShapeOk (32 + 40 * k + 1) (statementWhole k / 2) (statementSel k) ∧
      hashLast (statementWhole k / 2) (statementSel k) = statementHalf k + 2 ∧
      statementSel k < 64 ∧ statementHalf k < 64 := by decide +kernel
  exact h k (by rw [List.mem_range'_1]; omega)

end
end LeanVM.Guest.B1.LeanPcs
