/-
  LeanVM.Guest.B1.Bits.SplitTie

  What `walk_link`'s two reads of the split tables say of two path windows.
-/

module

public import LeanVM.Guest.ExpTables
public import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits

/-!
# The split tables' tie

`splitTab_tie`: one value read in the second split table at a window and in the first at another,
at one bit, puts the bit at `1` in the first window and `0` in the second, the windows equal
above it. Apart from `exponent_tables`' proof (`B1/Bits/Tables.lean`), so that the opening's walk
reads no function's core.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

/-- **Two reads of the split tables into one value** (`walk_link`): the second table's word at
this path's window `nh` is the first table's at the previous path's window `np`, at their bit
`b`. Then the bit is `1` in `nh` and `0` in `np`, and the windows agree above it. -/
theorem splitTab_tie {rd : Reader} {tabs v : E} (hT : SplitTabs rd tabs) {b nh np : ℕ}
    (hb : b < 6) (hnh : nh < 64) (hnp : np < 64)
    (h1 : LoadHolds rd (tabs * gen ^ nh) (splitTab + splitTabLen + 64 * b) v)
    (h2 : LoadHolds rd (tabs * gen ^ np) (splitTab + 64 * b) v) :
    nh / 2 ^ b % 2 = 1 ∧ np / 2 ^ b % 2 = 0 ∧ nh / 2 ^ (b + 1) = np / 2 ^ (b + 1) := by
  rw [loadHolds_mul_gen_pow, Nat.add_comm nh] at h1
  rw [loadHolds_mul_gen_pow, Nat.add_comm np] at h2
  have e : splitHi b nh = splitLo b np :=
    (loadHolds_unique h1 (hT b hb nh hnh).2).symm.trans (loadHolds_unique h2 (hT b hb np hnp).1)
  have hkh : nh / 2 ^ (b + 1) < 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hnh
  have hkp : np / 2 ^ (b + 1) < 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hnp
  unfold splitHi splitLo at e
  by_cases ch : nh / 2 ^ b % 2 = 0
  · rw [ite_pos' ch] at e
    by_cases cp : np / 2 ^ b % 2 = 0
    · rw [ite_pos' cp] at e
      exact absurd (gen_pow_inj (by omega) (by omega) e) (by omega)
    · rw [ite_neg' cp] at e
      exact absurd e (gen_pow_ne_zero 64)
  · rw [ite_neg' ch] at e
    by_cases cp : np / 2 ^ b % 2 = 0
    · rw [ite_pos' cp] at e
      exact ⟨by omega, cp, gen_pow_inj (by omega) (by omega) e⟩
    · rw [ite_neg' cp] at e
      exact absurd e (gen_pow_ne_zero _)

end
end LeanVM.Guest.B1
