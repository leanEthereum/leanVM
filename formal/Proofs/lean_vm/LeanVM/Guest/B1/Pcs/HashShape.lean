/-
  LeanVM.Guest.B1.Pcs.HashShape

  The shapes of a claim's and a statement's hashes: the constants the guest sets by size, and what
  they are.
-/

module

public import LeanVM.Guest.B1.Pcs.HashBytes
public import LeanVM.Guest.B1.Pcs.AbsorbRef
public import LeanVM.Core.Pow
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Bits

/-!
# The hashes' shapes, by size

`pcs_claim_shape(n)` and `pcs_statement_shape(k)` (`LeanVM/Guest/Program/`) give the constants a
claim's and a statement's hashes need: the pairs of whole blocks and the tail of each hash, and
the words each adds to the message's last cell.

* `claimTag0`, `claimTag1`, `claimTagCells`, `oodHead`: the claim tag's two cells and the first
  cell of an out-of-domain coordinate's hash input, the guest's constants.
* `claimShape n`, `statementShape k`: the constants, in the guest's order.
* `KeccakShapeOk D p s`, `ShakeShapeOk D p s`: what `tail_keccak` and `tail_shake` ask of a message
  of `D` bytes absorbed in `p` pairs and the tail `s`, as arithmetic.
* `claimShape_ok`, `statementShape_ok`: every size's constants are such a shape, decided once.
* `pads_eq`: the pads are the counter byte and the padding's first byte where the message ends.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## The tags' cells -/

/-- `PCS_CLAIM_TAG_0`: the claim tag's first cell. -/
def claimTag0 : E := litField (guest_const% PCS_CLAIM_TAG_0)

/-- `PCS_CLAIM_TAG_1`: the claim tag's second cell. -/
def claimTag1 : E := litField (guest_const% PCS_CLAIM_TAG_1)

/-- The claim tag's two cells. -/
def claimTagCells : List E := [claimTag0, claimTag1]

/-- `PCS_OOD_HEAD`: the out-of-domain tag and the version, the first twelve bytes of an
out-of-domain coordinate's hash input. -/
def oodHead : E := litField (guest_const% PCS_OOD_HEAD)

/-! ## A hash's shape, as arithmetic -/

/-- The cell of the message's end, among a hash's cells at `p` pairs and the tail `s`. -/
def hashLast (p s : ℕ) : ℕ := pairCells * p + tailOff (tailOdd s) + tailJ s

/-- **A message of `D` bytes and a counter byte is hashed in `p` pairs and the tail `s`**: the
message's end and the two bytes after it are in the cell `hashLast p s`, and the message and the
counter have `2 p` whole blocks, one more if the tail is odd. -/
def KeccakShapeOk (D p s : ℕ) : Prop :=
  s < pcsTails ∧ p < 64 ∧ 16 * hashLast p s ≤ D ∧ (D + 1) / 16 = hashLast p s ∧
    D / rate = 2 * p + (if tailOdd s then 1 else 0) ∧
    (D + 1) / rate = 2 * p + (if tailOdd s then 1 else 0)

instance (D p s : ℕ) : Decidable (KeccakShapeOk D p s) := by unfold KeccakShapeOk; infer_instance

/-- **A message of `D` bytes is hashed by SHAKE256 in `p` pairs and the tail `s`**: the message's
end is in the cell `hashLast p s`, and it has `2 p` whole blocks, one more if the tail is odd. -/
def ShakeShapeOk (D p s : ℕ) : Prop :=
  s < pcsTails ∧ p < 64 ∧ D / 16 = hashLast p s ∧
    D / rate = 2 * p + (if tailOdd s then 1 else 0)

instance (D p s : ℕ) : Decidable (ShakeShapeOk D p s) := by unfold ShakeShapeOk; infer_instance

/-! ## The pads -/

/-- **The words a hash adds to the message's last cell**, the message ending at byte `off` of it:
`0x01` after a counter byte `0`, the same after a counter byte `1`, and SHAKE256's `0x1F`. -/
theorem pads_eq {D off : ℕ} (hD : D % 16 = off) (ho : off = 0 ∨ off = 2 ∨ off = 8 ∨ off = 10) :
    litField (2 ^ (8 * off + 8)) = byteCell D 0 + byteCell (D + 1) 1 ∧
      litField (2 ^ (8 * off) + 2 ^ (8 * off + 8)) = byteCell D 1 + byteCell (D + 1) 1 ∧
      litField (31 * 2 ^ (8 * off)) = byteCell D 0x1F := by
  have h : ∀ off ∈ [0, 2, 8, 10],
      litField (2 ^ (8 * off + 8)) = byteCell off 0 + byteCell (off + 1) 1 ∧
        litField (2 ^ (8 * off) + 2 ^ (8 * off + 8)) = byteCell off 1 + byteCell (off + 1) 1 ∧
        litField (31 * 2 ^ (8 * off)) = byteCell off 0x1F := by decide
  have e0 : ∀ v, byteCell D v = byteCell off v := fun v =>
    byteCell_congr v (by rw [hD]; rcases ho with rfl | rfl | rfl | rfl <;> rfl)
  have e1 : byteCell (D + 1) 1 = byteCell (off + 1) 1 :=
    byteCell_congr 1 (by rcases ho with rfl | rfl | rfl | rfl <;> omega)
  rw [e0, e0, e0, e1]
  exact h off (by simpa using ho)

/-! ## A claim's hashes -/

/-- The last cell of a claim of `n` variables, among its cells. -/
def claimLast (n : ℕ) : ℕ := (11 + 3 * n) / 2

/-- The whole blocks of the tag and a claim of `n` variables. -/
def claimWhole (n : ℕ) : ℕ := (122 + 24 * n) / 136

/-- The whole blocks of a claim of `n` variables. -/
def claimShakeWhole (n : ℕ) : ℕ := (90 + 24 * n) / 136

/-- The byte after a claim of `n` variables, within its last cell. -/
def claimOff (n : ℕ) : ℕ := 10 - 8 * (n % 2)

/-- The tail of the Keccak-256 hashes of a claim of `n` variables. -/
def claimSel (n : ℕ) : ℕ := 2 + claimLast n - 17 * claimWhole n / 2 + 9 * (claimWhole n % 2)

/-- The tail of the SHAKE256 hash of a claim of `n` variables. -/
def claimShakeSel (n : ℕ) : ℕ :=
  claimLast n - 17 * claimShakeWhole n / 2 + 9 * (claimShakeWhole n % 2)

/-- **`pcs_claim_shape(n)`**: `g` to the elements' pairs, `n`'s parity, `g` to the last claim
cell, the block pairs and the tail of the Keccak-256 hashes and of SHAKE256, and what each adds to
the last claim cell. -/
def claimShape (n : ℕ) : List E :=
  [word (2 ^ (n / 2 + 1)) 0, word (n % 2) 0, word (2 ^ claimLast n) 0,
    word (2 ^ (claimWhole n / 2)) 0, word (2 ^ claimSel n) 0,
    word (2 ^ (claimShakeWhole n / 2)) 0, word (2 ^ claimShakeSel n) 0,
    litField (2 ^ (8 * claimOff n + 8)),
    litField (2 ^ (8 * claimOff n) + 2 ^ (8 * claimOff n + 8)),
    litField (31 * 2 ^ (8 * claimOff n))]

/-- The sizes of leanPCS. -/
theorem mem_sizes {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : n ∈ List.range' 16 17 := by
  rw [List.mem_range'_1]; omega

/-- **Every size's claim is hashed as its shape says**: the tag and the claim with a counter byte
in `claimWhole n / 2` pairs and the tail `claimSel n`, over the tag's two cells and the claim's;
the claim by SHAKE256 in `claimShakeWhole n / 2` pairs and the tail `claimShakeSel n`, over the
claim's cells; and the claim ends at byte `claimOff n` of its last cell. -/
theorem claimShape_ok {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    KeccakShapeOk (122 + 24 * n) (claimWhole n / 2) (claimSel n) ∧
      hashLast (claimWhole n / 2) (claimSel n) = claimLast n + 2 ∧
      ShakeShapeOk (90 + 24 * n) (claimShakeWhole n / 2) (claimShakeSel n) ∧
      hashLast (claimShakeWhole n / 2) (claimShakeSel n) = claimLast n ∧
      (122 + 24 * n) % 16 = claimOff n ∧ (90 + 24 * n) % 16 = claimOff n ∧
      (claimOff n = 2 ∨ claimOff n = 10) ∧ claimSel n < 64 ∧ claimShakeSel n < 64 := by
  have h : ∀ n ∈ List.range' 16 17,
      KeccakShapeOk (122 + 24 * n) (claimWhole n / 2) (claimSel n) ∧
      hashLast (claimWhole n / 2) (claimSel n) = claimLast n + 2 ∧
      ShakeShapeOk (90 + 24 * n) (claimShakeWhole n / 2) (claimShakeSel n) ∧
      hashLast (claimShakeWhole n / 2) (claimShakeSel n) = claimLast n ∧
      (122 + 24 * n) % 16 = claimOff n ∧ (90 + 24 * n) % 16 = claimOff n ∧
      (claimOff n = 2 ∨ claimOff n = 10) ∧ claimSel n < 64 ∧ claimShakeSel n < 64 := by
    decide +kernel
  exact h n (mem_sizes h16 h32)

/-- The first three words of a claim's shape: `g` to the elements' pairs, the parity, `g` to the
last claim cell. -/
theorem claimShape_head {n : ℕ} (h32 : n ≤ 32) :
    (claimShape n).take 3 = [gen ^ (n / 2 + 1), word (n % 2) 0, gen ^ ((11 + 3 * n) / 2)] := by
  simp only [claimShape, List.take_succ_cons, List.take_zero, claimLast]
  rw [word_two_pow (by omega), word_two_pow (by omega)]

/-! ## A statement's hash -/

/-- The whole cells of the hashes of a statement of `k` claims. -/
def statementHalf (k : ℕ) : ℕ := 5 * k / 2

/-- The whole blocks of the tag and the hashes of a statement of `k` claims. -/
def statementWhole (k : ℕ) : ℕ := (32 + 40 * k) / 136

/-- The byte after the hashes of a statement of `k` claims, within the cell after their whole
cells. -/
def statementOff (k : ℕ) : ℕ := 8 * (k % 2)

/-- The tail of the hashes of a statement of `k` claims. -/
def statementSel (k : ℕ) : ℕ :=
  2 + statementHalf k - 17 * statementWhole k / 2 + 9 * (statementWhole k % 2)

/-- The word of `g^e`, by its bits (`Pow.gpowM`): the form of a power the kernel reads past
`g^63`. -/
theorem word_gpowM {e : ℕ} (he : e < 2 ^ 20) : word (Pow.gpowM e) 0 = gen ^ e := by
  rw [word_eOfNat, Verifier.eOfNat, Pow.ofBits_gpowM he, gen_pow_eq_ofK]

/-- **`pcs_statement_shape(k)`**: `g` to the whole cells of the hashes, `k`'s parity, `g` to the
last lane, the block pairs and the tail of the two Keccak-256 hashes, and what each adds to the
cell after the whole cells. -/
def statementShape (k : ℕ) : List E :=
  [word (2 ^ statementHalf k) 0, word (k % 2) 0, word (Pow.gpowM (5 * k - 1)) 0,
    word (2 ^ (statementWhole k / 2)) 0, word (2 ^ statementSel k) 0,
    litField (2 ^ (8 * statementOff k + 8)),
    litField (2 ^ (8 * statementOff k) + 2 ^ (8 * statementOff k + 8))]

/-- **Every statement's hashes are hashed as its shape says**: the tag and the `40 k` bytes with a
counter byte in `statementWhole k / 2` pairs and the tail `statementSel k`, over the tag's two
cells, the hashes' whole cells and one more; the hashes end at byte `statementOff k` of that
cell. -/
theorem statementShape_ok {k : ℕ} (h1 : 1 ≤ k) (h16 : k ≤ 16) :
    KeccakShapeOk (32 + 40 * k) (statementWhole k / 2) (statementSel k) ∧
      hashLast (statementWhole k / 2) (statementSel k) = statementHalf k + 2 ∧
      (32 + 40 * k) % 16 = statementOff k ∧ (statementOff k = 0 ∨ statementOff k = 8) ∧
      statementSel k < 64 ∧ statementHalf k < 64 := by
  have h : ∀ k ∈ List.range' 1 16,
      KeccakShapeOk (32 + 40 * k) (statementWhole k / 2) (statementSel k) ∧
      hashLast (statementWhole k / 2) (statementSel k) = statementHalf k + 2 ∧
      (32 + 40 * k) % 16 = statementOff k ∧ (statementOff k = 0 ∨ statementOff k = 8) ∧
      statementSel k < 64 ∧ statementHalf k < 64 := by decide +kernel
  exact h k (by rw [List.mem_range'_1]; omega)

end
end LeanVM.Guest.B1.Pcs
