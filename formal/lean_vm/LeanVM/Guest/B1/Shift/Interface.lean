/-
  LeanVM.Guest.B1.Shift.Interface

  The shift sumcheck's functions: their meanings, and the statements that a program's functions
  compute them.
-/

module

public import LeanVM.Guest.B1.Fs.TailRoundP
public import LeanVM.Guest.B1.Shift.Products

/-!
# The shift sumcheck: meanings

`verify_shift(fs0, cursor, tau_g, chi, words, rho, weights, tabs)` (`guests/lean_ethereum.py`)
is the statement's `verifyShift` (`Statement/Verifier/Lib.lean`): it squeezes the word challenges,
batches the claims, runs `τ` rounds of `shift_round` through its loop `verify_shift_loop0`, reads
`I` and writes the weights from the products the rounds carried.

A shift round record (`SHIFT_SLOTS = 6` words) is a sumcheck round's (`ROUND_FS = 0`,
`ROUND_CURSOR = 1`, `ROUND_CLAIM = 2`), then the products `eq`, `below`, `next`
(`SHIFT_EQ = 3` to `SHIFT_NEXT = 5`, `shiftStep`), the next record `6` words on.

| function | meaning |
| --- | --- |
| `shift_round` | `MeaningShiftRound`: `opening_tail_round` on the record's round, the next record with the products one round on, the challenge at `rho·xk` |
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- **`shift_round(rd, chi_k, rho, xk, tabs)`**: the record at `rd` holds the token `t`, the
cursor, the claim and the products `(e, b, n)`; `opening_tail_round` on its round returns the next
token, cursor and claim and the challenge `r`, which with the products one round on at `chi_k`
(`shiftStep`) are the next record (`rd·g^6`); `r` is at `rho·xk`. -/
def MeaningShiftRound (rd : Reader) : List E → List E → Prop
  | [rec, chik, rho, xk, tabs], rets =>
      ∃ t cur claim e b n : E, ReadsAt rd rec [t, cur, claim, e, b, n] ∧
        ∃ t' cur' claim' r : E,
          MeaningOpeningTailRound rd [t, cur, claim, tabs] [t', cur', claim', r] ∧
          ReadsAt rd (rec * gen ^ 6) [t', cur', claim', (shiftStep r chik (e, b, n)).1,
            (shiftStep r chik (e, b, n)).2.1, (shiftStep r chik (e, b, n)).2.2] ∧
          LoadHolds rd (rho * xk) 0 r ∧ rets = []
  | _, _ => False

/-- `shift_round`'s function in `P` is its meaning. -/
def shift_round_SpecP (P : Program) : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    P.Rel rd fn_idx% «shift_round» args rets ↔ MeaningShiftRound rd args rets

end
end LeanVM.Guest.B1
