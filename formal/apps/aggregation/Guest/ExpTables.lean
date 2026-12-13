/-
  Guest.ExpTables

  The exponent table `exponent_tables` fills (`Functions.ExpTables`), for the guest's shared check
  context (`Glob`) and the function level's meaning of `exponent_tables` (`Functions/Bits/Meaning.lean`).
-/

module

public import Guest.Core
public import Spec.Common.Field
public import Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import Guest.Data.Consts

/-!
# The exponent table

Defined here, apart from the function level's proofs, so that the check context, and with it the kernel-checked
certificates of the compiled functions (the bytecode level), do not import them.

`exponent_tables()` (`lean_ethereum.py`) fills one read-only
`HeapBuf(WIN_TAB_AT + SPLIT_TAB + 2 * SPLIT_TAB_LEN)`, `236 + 2048 + 768` words, indexed by
g-powers, in six sections:

| offsets | words | readers |
| --- | --- | --- |
| `j < 34` | `g^(2^j)` | `log2_ceil_in_the_exponent`, `verify_sub`, `certify_placement` |
| `34 + 16 j + u`, `j < 9`, `u < 16` | `g^(u·16^j)`, the nibble shares | `assert_small_g_power`, `check_opening_terminal` |
| `178 + k`, `k < 34` | `g^(k·196)`, the rank keys | `verify_tables`, `certify_placement` |
| `212 + gi`, `gi < 24` | `E(s)`, block group `gi`'s side `s` | `verify_tables` |
| `236 + n`, `n < 2^11` | `E(n)`, a bit window's pattern | `grind_check`, `query_window` (`WinTabs`, at `q·g^236`) |
| `236 + 2048 + 64 b + n`, then `384` on, `b < 6`, `n < 64` | a path window's shift past its bit `b`, where the bit is `0`, then where it is `1` | `walk_link` (`SplitTabs`, at `q·g^236`) |
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core Common.Parameters

@[expose] public section

/-- `SIZE_BITS`: the squares' section's length. -/
abbrev sizeBits : ℕ := guest_const% SIZE_BITS

/-- `SEL_TAB_NIBBLES = (SIZE_BITS + 3) // 4` (`lean_ethereum.py`). -/
abbrev selTabNibbles : ℕ := 9

/-- `RANK_KEYS_AT = SIZE_BITS + 16 SEL_TAB_NIBBLES` (`lean_ethereum.py`). -/
abbrev rankKeysAt : ℕ := guest_const% RANK_KEYS_AT

/-- `RANK_STRIDE = N_BLOCKS + N_COMMITTED_COLS` (`lean_ethereum.py`). -/
abbrev rankStride : ℕ := guest_const% RANK_STRIDE

/-- `SIDE_TAB_AT = RANK_KEYS_AT + SIZE_BITS` (`lean_ethereum.py`). -/
abbrev sideTabAt : ℕ := guest_const% SIDE_TAB_AT

/-- `SIDE_GROUP_START` (deployed, `Functions.sideGroupStart_eq` checks it against the source): side `s`'s first bus
block group, then `N_BLOCK_GROUPS`. -/
def sideGroupStart : List ℕ := [0, 9, 18, 24]

/-- `N_GKR_SIDES`. -/
abbrev nGkrSides : ℕ := guest_const% N_GKR_SIDES

/-- `N_BLOCK_GROUPS`. -/
abbrev nBlockGroups : ℕ := guest_const% N_BLOCK_GROUPS

/-- **The exponent table at `q`** (`exponent_tables`, `lean_ethereum.py`): the squares
`q[g^j] = g^(2^j)`, `j < 34`; the nibble shares `q[g^(34 + 16j + u)] = g^(u·16^j)`, `j < 9`,
`u < 16`; the rank keys `q[g^(178 + k)] = g^(k·rankStride)`, `k < 34`; and each bus block group's side,
`q[g^(212 + gi)] = E(s)` for the groups `gi` of side `s`. -/
def ExpTables (rd : K → Option E) (q : E) : Prop :=
  (∀ j < sizeBits, LoadHolds rd q j (gen ^ 2 ^ j)) ∧
    (∀ j < selTabNibbles, ∀ u < 16, LoadHolds rd q (sizeBits + 16 * j + u) (gen ^ (u * 16 ^ j))) ∧
    (∀ k < sizeBits, LoadHolds rd q (rankKeysAt + k) (gen ^ (k * rankStride))) ∧
    (∀ s < nGkrSides, ∀ gi, sideGroupStart.getD s 0 ≤ gi → gi < sideGroupStart.getD (s + 1) 0 →
      LoadHolds rd q (sideTabAt + gi) (eOfNat s))

/-- `WIN_TAB_BITS`: the width of a bit window the table covers. -/
abbrev winTabBits : ℕ := guest_const% WIN_TAB_BITS

/-- `WIN_TAB_AT = SIDE_TAB_AT + N_BLOCK_GROUPS`: where the bit-window table starts. -/
abbrev winTabAt : ℕ := guest_const% WIN_TAB_AT

/-- **The bit-window table at `tabs`** (`exponent_tables`' last section, read as `tabs[w]` with
`tabs = g_squares * GEN ** WIN_TAB_AT`): the word at `tabs·g^n` is the integer `n`, for every
`n < 2^11`. `grind_check` and `query_window` take it as a hypothesis on their `tabs`. -/
def WinTabs (rd : K → Option E) (tabs : E) : Prop :=
  ∀ n < 2 ^ winTabBits, LoadHolds rd tabs n (eOfNat n)

/-- The window section of the exponent table at `q`. -/
def ExpWinTab (rd : K → Option E) (q : E) : Prop :=
  ∀ n < 2 ^ winTabBits, LoadHolds rd q (winTabAt + n) (eOfNat n)

/-- `SPLIT_TAB`: where the split tables start, read through `tabs`. -/
abbrev splitTab : ℕ := guest_const% SPLIT_TAB

/-- `SPLIT_TAB_LEN = QW · 2^QW`: a split table's length. -/
abbrev splitTabLen : ℕ := guest_const% SPLIT_TAB_LEN

/-- The first split table's word at bit `b` of the window `n`: `g^(n >> (b + 1))` where the bit
is `0`, else `0`. -/
def splitLo (b n : ℕ) : E := if n / 2 ^ b % 2 = 0 then gen ^ (n / 2 ^ (b + 1)) else 0

/-- The second split table's word at bit `b` of the window `n`: `g^(n >> (b + 1))` where the bit
is `1`, else `g^64`, no window's shift. -/
def splitHi (b n : ℕ) : E := if n / 2 ^ b % 2 = 0 then gen ^ 64 else gen ^ (n / 2 ^ (b + 1))

/-- **The split tables at `tabs`** (`exponent_tables`' last section, read through
`tabs = g_squares * GEN ** WIN_TAB_AT`): for a bit `b < 6` of a path window `n < 64`, the words
at `tabs·g^(splitTab + 64 b + n)` and `splitTabLen` past it are `splitLo b n` and `splitHi b n`.
`walk_link` reads the first at the previous path's window and the second at this path's, into
one value: the two windows agree above bit `b`, which is `0` there and `1` here
(`Functions/Bits/Tables.lean`'s `splitTab_tie`). -/
def SplitTabs (rd : K → Option E) (tabs : E) : Prop :=
  ∀ b < 6, ∀ n < 64, LoadHolds rd tabs (splitTab + 64 * b + n) (splitLo b n) ∧
    LoadHolds rd tabs (splitTab + splitTabLen + 64 * b + n) (splitHi b n)

/-- The split section of the exponent table at `q`. -/
def ExpSplitTab (rd : K → Option E) (q : E) : Prop :=
  ∀ b < 6, ∀ n < 64, LoadHolds rd q (winTabAt + splitTab + 64 * b + n) (splitLo b n) ∧
    LoadHolds rd q (winTabAt + splitTab + splitTabLen + 64 * b + n) (splitHi b n)

end
end LeanVM.Guest.Functions
