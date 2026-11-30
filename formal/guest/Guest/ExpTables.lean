/-
  Guest.ExpTables

  The exponent table `exponent_tables` fills (`Functions.ExpTables`), for the guest's shared check
  context (`Glob`) and the function level's meaning of `exponent_tables` (`Functions/Bits/Meaning.lean`).
-/

module

public import Guest.Core
public import Common.Statement.Field
public import Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import Guest.Data.Consts

/-!
# The exponent table

Defined here, apart from the function level's proofs, so that the check context, and with it the kernel-checked
certificates of the compiled functions (the bytecode level), do not import them.

`exponent_tables()` (`lean_ethereum.py`) fills one read-only `HeapBuf(WIN_TAB_AT + WIN_TAB_LEN)`,
`236 + 2048` words, indexed by g-powers, in five sections:

| offsets | words | readers |
| --- | --- | --- |
| `j < 34` | `g^(2^j)` | `log2_ceil_in_the_exponent`, `verify_sub`, `certify_placement` |
| `34 + 16 j + u`, `j < 9`, `u < 16` | `g^(u·16^j)`, the nibble shares | `assert_small_g_power`, `check_opening_terminal` |
| `178 + k`, `k < 34` | `g^(k·247)`, the rank keys | `verify_tables`, `certify_placement` |
| `212 + gi`, `gi < 24` | `E(s)`, block group `gi`'s side `s` | `verify_tables` |
| `236 + n`, `n < 2^11` | `E(n)`, a bit window's pattern | `grind_check`, `query_window` (`WinTabs`, at `q·g^236`) |
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- `SIZE_BITS`: the squares' section's length. -/
abbrev sizeBits : ℕ := guest_const% SIZE_BITS

/-- `SEL_TAB_NIBBLES = (SIZE_BITS + 3) // 4` (`lean_ethereum.py`). -/
abbrev selTabNibbles : ℕ := 9

/-- `RANK_KEYS_AT = SIZE_BITS + 16 SEL_TAB_NIBBLES` (`lean_ethereum.py`). -/
abbrev rankKeysAt : ℕ := 178

/-- `RANK_STRIDE = N_BLOCKS + N_COMMITTED_COLS = 153 + 94` (`lean_ethereum.py`, deployed). -/
abbrev rankStride : ℕ := 247

/-- `SIDE_TAB_AT = RANK_KEYS_AT + SIZE_BITS` (`lean_ethereum.py`). -/
abbrev sideTabAt : ℕ := 212

/-- `SIDE_GROUP_START` (deployed): side `s`'s first bus block group, then `N_BLOCK_GROUPS = 24`. -/
def sideGroupStart : List ℕ := [0, 9, 18, 24]

/-- `N_GKR_SIDES`. -/
abbrev nGkrSides : ℕ := guest_const% N_GKR_SIDES

/-- `N_BLOCK_GROUPS`. -/
abbrev nBlockGroups : ℕ := guest_const% N_BLOCK_GROUPS

/-- **The exponent table at `q`** (`exponent_tables`, `lean_ethereum.py`): the squares
`q[g^j] = g^(2^j)`, `j < 34`; the nibble shares `q[g^(34 + 16j + u)] = g^(u·16^j)`, `j < 9`,
`u < 16`; the rank keys `q[g^(178 + k)] = g^(k·247)`, `k < 34`; and each bus block group's side,
`q[g^(212 + gi)] = E(s)` for the groups `gi` of side `s`. -/
def ExpTables (rd : Reader) (q : E) : Prop :=
  (∀ j < sizeBits, LoadHolds rd q j (gen ^ 2 ^ j)) ∧
    (∀ j < selTabNibbles, ∀ u < 16, LoadHolds rd q (sizeBits + 16 * j + u) (gen ^ (u * 16 ^ j))) ∧
    (∀ k < sizeBits, LoadHolds rd q (rankKeysAt + k) (gen ^ (k * rankStride))) ∧
    (∀ s < nGkrSides, ∀ gi, sideGroupStart.getD s 0 ≤ gi → gi < sideGroupStart.getD (s + 1) 0 →
      LoadHolds rd q (sideTabAt + gi) (eOfNat s))

/-- `WIN_TAB_BITS`: the width of a bit window the table covers. -/
abbrev winTabBits : ℕ := guest_const% WIN_TAB_BITS

/-- `WIN_TAB_AT = SIDE_TAB_AT + N_BLOCK_GROUPS`: where the bit-window table starts. -/
abbrev winTabAt : ℕ := 236

/-- **The bit-window table at `tabs`** (`exponent_tables`' last section, read as `tabs[w]` with
`tabs = g_squares * GEN ** WIN_TAB_AT`): the word at `tabs·g^n` is the integer `n`, for every
`n < 2^11`. `grind_check` and `query_window` take it as a hypothesis on their `tabs`. -/
def WinTabs (rd : Reader) (tabs : E) : Prop :=
  ∀ n < 2 ^ winTabBits, LoadHolds rd tabs n (eOfNat n)

/-- The window section of the exponent table at `q`. -/
def ExpWinTab (rd : Reader) (q : E) : Prop :=
  ∀ n < 2 ^ winTabBits, LoadHolds rd q (winTabAt + n) (eOfNat n)

end
end LeanVM.Guest.Functions
