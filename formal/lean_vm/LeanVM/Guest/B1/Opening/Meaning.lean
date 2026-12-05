/-
  LeanVM.Guest.B1.Opening.Meaning

  The WHIR queries' meanings: `Interface.lean`.
-/

module

public import LeanVM.Guest.B1.Opening.Interface

/-!
# The WHIR queries' meanings

The meaning of `opening_queries` (with `opening_first` and its inline `opening_query`,
`open_query`, `walk_path` and `walk_link`) is in `B1/Opening/Interface.lean`, and what it gives
with the cap's check in `B1/Opening/Level.lean`. The guest has no `opening_fold`,
`opening_ood_point`, `opening_final_message` or `opening_row_weights`: the WHIR body's rounds are
`B1/Whir/`'s.
-/
