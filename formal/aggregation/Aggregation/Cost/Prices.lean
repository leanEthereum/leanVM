module

public import Snark.Cost.Prices

/-!
# The guest decoder's price

The closed-form price `aggregation` proves of the compiled guest decoder (`Cost/Bounds/Guest/`), a
natural-number formula only. The statement's budget `guestWitnessDecoderBudget`
(`Aggregation/Statement/LeanVmGuest.lean`) is a short upper bound on it, above
`guestDecoderPriceAt` on every valid execution (`decoderPriceWithinBudget`,
`Cost/Bounds/Guest/Budget.lean`).
-/

namespace LeanVM.Node

@[expose] public section

/-! ### The guest decoder's price

A closed-form upper bound that `aggregation` proves on the compiled decoder's price on every valid
execution (`decoderPrice_le_exact`, `Cost/Bounds/Guest/Budget.lean`):
`guestDecoderPriceAt (2^κ) κ ℓ steps`, a price per step of the run, the address tables at the
run's `κ` and `ℓ`, and the witness read at counts at most the memory's size `2^κ`.

Per step, the decoder replays the step (`runnerStepPrice`) and files the state in its table of
function entries (`guestDecoderStateFilingPrice`: the precondition test of each function entered
there, at most two, and its share of one stable sort of at most `2·(steps + 1)` pairs, whose price
grows as `log(steps)`): about `2^20.5` to `2^21` a step (`2^20.55` at `κ = 16` and no step,
`2^20.98` at `κ = 30` and `2^60` steps; `κ` and `ℓ` enter `runnerStepPrice`).

The decoder reads the witness's counts and cursors off the memory, and a valid execution bounds
them: the guest program's own asserts bound the counts (`valid_counts`: at most `16` children, and
below `2^κ` the declared claims and raw signatures of each scheme and the coverage slots in the two
regions together); each child's cursor, the words of the child proof's stream before its opening,
is at most `8192` (`valid_cursor`: the decoded witness explains the input, so the deferring
verifier accepts the child's proof, whose stream has at most `8192` scalars,
`stream_le_of_verifyDeferred`); and the decoder clamps `da_verify`'s row count at `32`
(`LeanDa.maxRows`; `da_verify` asserts it, so the clamp changes nothing on a valid execution) on
every input. At counts at most `M` the witness costs `guestDecoderWitnessPriceAt M`, affine in `M`
at `6414234 ≈ 2^22.61` a count, mostly a raw leanSPHINCS signature (`4609882`: about `1500` words
of its four frames, `verify_sig_lean_sphincs`' and its three `sp_wots`'), then a raw leanXMSS one
(`784328`: `184` words of its `main_loop2` iteration's frame), each child's claims and the regions'
tables; and `guestDecoderFrameLookupCountAt M = 3525073 + 8·M` frame lookups
(`guestDecoderFramePrice`, one binary search, growing as `log(steps)`; a count's eight are the
leanSPHINCS signature's four frames and the search on `main_loop2`'s `56` arguments, which counts
as four). The address tables are `guestDecoderAddressTablesPrice κ ℓ =
(74κ + 121)·2^κ + (74ℓ + 121)·2^ℓ + 42` (at the guest's `ℓ = 19`, `2^31.21` at `κ = 20`,
`2^41.19` at `κ = 30`).

So the bound is `O(steps·log steps)` below `2^61` steps (`O(steps·log² steps)` as `steps` grows,
through the positions' limbs), plus `O(2^κ·(κ + log steps) + ℓ·2^ℓ)`. At the guest's `ℓ = 19` and
`steps = 2^κ` it is `2^43.02` at `κ = 20`, `2^47.01` at `κ = 24`, `2^51.02` at `κ = 28` and
`2^53.03` at `κ = 30`; at `20 ≤ κ ≤ 30` the terms proportional to `2^κ` dominate below about
`2^(κ + 2)` steps, the per-step price beyond. A valid execution of the guest program has at most
`2^ℓ·2^κ ≤ 2^49` steps: the memory is fixed and every instruction reads a cell at `fp·o` for an offset `o` fixed by `pc`,
so at each `pc` at most `2^κ` values of `fp` let a step succeed; the run is determined by
`(pc, fp)`, and a repeated state would loop without halting (argued, not a Lean theorem; `aggregation`
proves fewer than `2^128`, `steps_lt_replayFuel`). The per-step price and the frame lookup's are
`aggregation`'s bounds on the compiled decoder's own work, stated exactly (`entryArrayStatePrice_eq`;
`frameAtAPrice_le`, equal at `16` words), at small maxima only (a memory read at `1271`, its price
at `κ = 32`, above the deployed `κ ≤ 30`; two functions entered at a pc; `16` words a frame). The
witness is priced at the bounds above, not at the run's counts, so on an execution with few
children and claims the budget is several times what the compiled decoder spends (at
`steps = 2^κ`, the bound at counts `2^κ` is about `4.7` times the bound at none for
`20 ≤ κ ≤ 30`); that looseness is an accepted trade-off.

The literals (`8313`, `41252`, `17940`, `23146593`, `4343`, `4373`, `1584`, the `+ 39`, `+ 36`,
and the other constants below) are `aggregation`'s bounds on the compiled decoder's parts
(`topConst_eq_at`, `addressTablesPrice_eq`, `entryArrayStatePrice_eq`, `frameAtAPrice_le`,
`Cost/Bounds/`); a reviewer checks only their size. They are the deployed guest program's (its
tables of preconditions and entries, its frames), not those of any program of `2^ℓ` instructions:
the budget's constants are `LeanVM.Guest.guestProgram`'s, and `GuestKnowledgeSoundness`'s `guest`
is only ever that program. -/

/-- The entry table's key exponent: `2·(steps + 1) < 2^exponent` bounds the number of the table's
keys. -/
def guestDecoderEntryTableKeyExponent (steps : ℕ) : ℕ := Nat.log2 (2 * (steps + 1)) + 1

/-- The limbs of the entry table's positions and weights (below `2^(exponent + 1)`). -/
def guestDecoderEntryTablePositionLimbs (exponent : ℕ) : ℕ :=
  LeanVM.Cost.limbsBelowTwoPow (exponent + 1)

/-- A function's precondition test at a state: `269` memory reads (`1271` each), `99` bounds of
logarithms (`706` each: a scan of the lanes of the generator's powers, no discrete logarithm),
and `24834 + 11` for the rest of the test (its checks over the deployed table of preconditions,
the powers of the generator read off a table, `preTestAt_cost_deployed`, and the call). -/
def guestDecoderPreconditionPrice : ℕ := 269 * 1271 + 99 * 706 + 24834 + 11

/-- Filing one state of the run in the entry table, a sorted array: a lookup of its pc (`8313`),
and for each of the at most two functions entered there the precondition test, the call's key
(`66` reads: at most `56` arguments, `main_loop2`'s, and `10` returns; and `41252` for the rest of the
key and the pair), then its share of the one stable sort and the deduplication of the pairs
(`(4343 + 5·limbs)·exponent + 7·limbs + 4373` a pair). -/
def guestDecoderStateFilingPrice (exponent : ℕ) : ℕ :=
  8313 + (guestDecoderPreconditionPrice + 66 * 1271 + 41252) * 2 + 36 +
    2 * ((4343 + 5 * guestDecoderEntryTablePositionLimbs exponent) * exponent +
      7 * guestDecoderEntryTablePositionLimbs exponent + 4373)

/-- A lookup of a call's frame in the entry table, one binary search (at most `16` words of
arguments and returns), and a word of the frame. -/
def guestDecoderFramePrice (exponent : ℕ) : ℕ :=
  (64 * 16 + 78 + 9 * guestDecoderEntryTablePositionLimbs exponent) * (exponent + 2) +
    27 * 16 + 1271 + 1584

/-- The sorted tables of the addresses of a memory of `2^κ` words and of a program of `2^ℓ`
instructions, built once. -/
def guestDecoderAddressTablesPrice (κ ℓ : ℕ) : ℕ :=
  (74 * κ + 121) * 2 ^ κ + (74 * ℓ + 121) * 2 ^ ℓ + 42

/-- The witness's and the decoding's price, its counts at most `M` (the declared claims and the raw
signatures of each scheme, the coverage slots of the two regions), the frame lookups and the address
tables apart: `16` children, each child's cursor at most `8192` words, the DA matrix of up to `32`
rows, the children's proofs, the tables built once (the discrete logarithm's, the generator's
powers', the readers'). Affine in `M`. -/
def guestDecoderWitnessPriceAt (M : ℕ) : ℕ := 2946849400 + 6414234 * M

/-- How many frame lookups the witness pays for, its counts at most `M`. -/
def guestDecoderFrameLookupCountAt (M : ℕ) : ℕ := 3525073 + 8 * M

/-- **An upper bound on the guest decoder's price, its counts at most `M`** (`M = 2^κ` on a valid
execution): per step the replay and the filing of the state, the tables of preconditions and of
entries, the address tables, the witness and its frame lookups at counts at most `M`. -/
def guestDecoderPriceAt (M κ ℓ steps : ℕ) : ℕ :=
  (LeanVM.Cost.runnerStepPrice κ ℓ + 46 +
      guestDecoderStateFilingPrice (guestDecoderEntryTableKeyExponent steps)) * (steps + 1) +
    17940 + 23146593 + guestDecoderAddressTablesPrice κ ℓ + guestDecoderWitnessPriceAt M +
    guestDecoderFrameLookupCountAt M *
      guestDecoderFramePrice (guestDecoderEntryTableKeyExponent steps) + 39

end

end LeanVM.Node
