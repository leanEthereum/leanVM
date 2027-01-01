module

public import NativeVm.Math.Layout

/-!
# Where a column's log-size comes from

`column_kappas` fills one array from nine values (`srcNat`): column `c`'s log-size is the value of its source `srcOf c`
(`kapF_eq`). Every column of the `KECCAK` table, from `71` on, has the table's height (`kapF_keccak`).
-/

namespace NativeRustcVm.Layout

open LeanVM.Protocol.Verifier
open NativeVm.Math.Layout (kapF)

@[expose] public section

/-- Where column `c`'s log-size comes from: `0` the memory's, `1` the bytecode's, `2`
`q_keccak`'s, `3 + t` table `t`'s height. -/
def srcOf (c : Nat) : Nat :=
  if c < 4 then 0 else if c = 4 then 1 else if c = 5 then 2 else if c < 21 then 3
  else if c < 36 then 4 else if c < 44 then 5 else if c < 57 then 6 else if c < 71 then 7 else 8

/-- A source's value: the memory's and the bytecode's log-sizes, `q_keccak`'s, a table's. -/
def srcNat (lm lb : Nat) (hs : Array Nat) : Nat → Nat
  | 0 => lm
  | 1 => lb
  | 2 => hs.getD 5 0 + 6
  | s => hs.getD (s - 3) 0

theorem kapF_eq (lm lb : Nat) (hs : Array Nat) (c : Nat) :
    kapF lm lb hs c = srcNat lm lb hs (srcOf c) := by
  simp only [kapF, srcOf, show bytecodeFinalCounters = 4 from rfl, show qkeccak = 5 from rfl]
  split_ifs <;> rfl

theorem srcOf_le (c : Nat) : srcOf c ≤ 8 := by
  unfold srcOf
  split_ifs <;> decide

theorem kapF_keccak (lm lb : Nat) (hs : Array Nat) {c : Nat} (hc : 71 ≤ c) :
    kapF lm lb hs c = hs.getD 5 0 := by
  rw [kapF_eq, show srcOf c = 8 by unfold srcOf; split_ifs <;> omega]
  rfl

end

end NativeRustcVm.Layout
