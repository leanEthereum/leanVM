/-
  LeanVM.Guest.B1.Sig.KNode

  A leanXMSS tree node's address word: the window cell's high limb plus the immediate, divided by
  `x^(r + 1)` (the row's shift).
-/

module

public import LeanVM.Guest.B1.Sig.KDigest
import LeanVM.Parameters.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# A node's address lane

`lx_nodes` (`lean_ethereum.py`) hashes node `r` of window `w` with the window cell
`TREE + y · x^8 · his[w + 1]` (`nodeCell`) and the immediate `x^(r + 1) · c`, `c` the level at bit
`32` plus the node's index bits inside the window, under the shift `7 - r`: the row reads lane 4 as
`(cell's high limb + imm) · x^-(r + 1)` big endian (`keccakInput`). With `his[w + 1] = n` a word of
`K`, that is `n · x^(7 - r) + c` (`node_lane4`): the level, and the node index
`n · 2^(7 - r) + c mod 2^32`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- A window's cell: the type `TREE` at byte 3, and `x^8 · h` in the high limb. -/
def nodeCell (h : E) : E :=
  LeanVM.Guest.word 33554432 0 + LeanVM.Guest.word 0 256 * h

/-- `g^k` is the word `2^k`. -/
theorem g_pow {k : ℕ} (hk : k < 64) : g ^ k = K.ofBits (2 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih (by omega), show g = K.ofBits (2 ^ 1) from rfl,
      ofBits_mul_two_pow (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega)), ← pow_add]

/-- The window cell's high limb, for `h` a word of `K` below `2^56`: `h · x^8`. -/
theorem nodeCell_limb1 {n : ℕ} (hn : n < 2 ^ 56) :
    (nodeCell (LeanVM.Guest.word n 0)).limb 1 = K.ofBits (n * 2 ^ 8) := by
  show K.ofBits 0 + (K.ofBits 0 * K.ofBits 0 + K.ofBits 256 * K.ofBits n +
    K.ofBits 256 * K.ofBits 0 * g) = _
  rw [show K.ofBits 0 = 0 from rfl, zero_mul, mul_zero, zero_mul, zero_add, add_zero, zero_add,
    mul_comm, show (256 : ℕ) = 2 ^ 8 from rfl, ofBits_mul_two_pow (by norm_num) (by omega)]

/-- **A node's address word**: with the window cell over `his[w + 1] = n` and the immediate
`x^(r + 1) · c`, the shift's division leaves `n · x^(7 - r) + c`. -/
theorem node_lane4 {n c r imm : ℕ} (hr : r < 8) (hn : n < 2 ^ 24) (hc : c < 2 ^ (63 - r))
    (himm : imm = c * 2 ^ (r + 1)) :
    ((nodeCell (LeanVM.Guest.word n 0)).limb 1 + K.ofBits imm) * K.inv (g ^ (r + 1)) =
      K.ofBits (n * 2 ^ (7 - r)) + K.ofBits c := by
  have hg : g ^ (r + 1) ≠ 0 := by
    rw [g_pow (by omega), Ne, K.ofBits_eq_zero_iff (Nat.pow_lt_pow_right (by norm_num) (by omega))]
    positivity
  rw [nodeCell_limb1 (by omega), himm, show K.inv (g ^ (r + 1)) = (g ^ (r + 1))⁻¹ from rfl,
    mul_inv_eq_iff_eq_mul₀ hg, g_pow (by omega), add_mul,
    ofBits_mul_two_pow (by omega) (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))),
    ofBits_mul_two_pow (by omega) (by
      calc n * 2 ^ (7 - r) < 2 ^ 24 * 2 ^ (7 - r) := Nat.mul_lt_mul_of_pos_right hn (by positivity)
        _ = 2 ^ (24 + (7 - r)) := by rw [pow_add]
        _ ≤ 2 ^ (64 - (r + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)),
    mul_assoc, ← pow_add, show 7 - r + (r + 1) = 8 by omega]

end
end LeanVM.Guest.B1.Sig
