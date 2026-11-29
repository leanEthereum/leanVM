module

public import X86.Sym.Basic

/-!
# `BitFold::new`'s table, as the Rust builds it

A byte's subset-sum table over the weights of its eight bits (`crates/stable_prover/primitives/src/bit_fold.rs`): entry
`v` is entry `v ^ low` XOR the weight of `low`, `low` the lowest set bit of `v`, so `v ^ low = v & (v - 1)` and `low`'s
trailing zeros are `v`'s. A `u128` entry XORs limb by limb, so each 64-bit limb is the same table over that limb of
the weights (`sums`). The binary's index arithmetic at an entry (`idx_and`, `idx_tz`), decided over the 255 entries.
-/

namespace X86.Pilot.New3Model

open X86 X86.Sym

@[expose] public section

/-- `v.trailing_zeros()`, as `tzcnt` counts it. -/
def tzv (v : Nat) : Nat := (BitVec.ofNat 64 v).ctz.toNat

/-- Entry `v` of a byte's table of one limb, `w b` the limb of bit `b`'s weight: `sums[v] = sums[v & (v - 1)] ^
w[v.trailing_zeros()]`, `sums[0] = 0`. -/
def sums (w : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | v + 1 => sums w ((v + 1) &&& v) ^^^ w (tzv (v + 1))
decreasing_by exact Nat.lt_succ_of_le Nat.and_le_right

theorem sums_zero (w : Nat → BitVec 64) : sums w 0 = 0 := by rw [sums]

theorem sums_succ (w : Nat → BitVec 64) (v : Nat) : sums w (v + 1) = sums w ((v + 1) &&& v) ^^^ w (tzv (v + 1)) := by
  rw [sums]

theorem and_lt (v : Nat) : (v + 1) &&& v < v + 1 := Nat.lt_succ_of_le Nat.and_le_right

/-- The table index the binary reads at entry `u + 1`: `((u + 2^63 - 16 + 16) & (u + 1)) << 4`. -/
theorem idx_and : ∀ u < 255, BinOp.apply .shl .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
    (BinOp.apply .add .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 9223372036854775792)))
    (BinOp.apply .add .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 4) =
    BitVec.ofNat 64 (16 * ((u + 1) &&& u)) := by
  decide +kernel

/-- The weight offset the binary reads at entry `u + 1`: `tzcnt(u + 1) << 4`, a 32-bit shift. -/
theorem idx_tz : ∀ u < 255, BinOp.apply .shl .W32 (UnOp.apply .tzcnt .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 u)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * tzv (u + 1)) ∧ tzv (u + 1) < 8 := by
  decide +kernel

end

end X86.Pilot.New3Model
