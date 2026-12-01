/-
  Rv64mc.Proof.Whir.StackClaimsOkB

  **What the no-abort campaign needs of a stacked claim's weight**, relative to the opening point's length `n`
  (`WeightOk n a M`, the `StackWeight` at `a` in `M`), and of the vector of stacked claims (`StackClaimsOk`). The
  weight is niche-encoded (`Layouts.StackWeight`): its first word `2^63` names `Eq(point)` (the point's `Vec<E>` at
  `a + 8`, its length at `a + 24`), `2^63 + 1` names `Ring(w)` (the `RingWeight` at `a + 8`, its point's length at
  `a + 24`), any other word `PlacedRing(pl, w)` (the `RingWeight` at `a`, its point's length at `a + 16`; the
  `Placement` at `a + 48`, `variables` first).

  * `Eq`: the point as long as the opening point (`eq_eval`'s equal lengths).
  * `Ring`: the weight's point as long as the opening point (`ring_weight`'s `assert_eq!`).
  * `PlacedRing`: `variables ≤ n` (`eq_above`'s window and the prefix `&x[..variables]`), the weight's point
    `variables` long (`ring_weight`'s `assert_eq!` on the prefix).

  The buffers need nothing more here: `StackWeightEvaluateT.PreT`'s `VecT`s are live (below `NEXT`) and the `Eq`
  point is `OwnSlice` (below `NEXT` or a caller's), so each is `Placed`. The heap one weight's evaluation may use is
  `wBudget n` (`eq_above`'s `64 n + 160` and `ring_weight`'s copy, at most `16 n + 7`), a vector's `claimsBudget`.

  ## Main definitions

  * `WeightOk`, `wBudget`, `StackClaimsOk`, `claimsBudget`

  ## Main results

  * `StackClaimsOk.weight`
-/

import Rv64mc.Core.Holds
import Rv64mc.Gen.Layouts

namespace Rv64mc.Proof.Whir.StackClaimsOkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **The weight at `a` fits an opening point of `n` variables.** -/
def WeightOk (n : Nat) (a : Word) (M : MachineState) : Prop :=
  (M.getMem a = 0x8000000000000000#64 → (M.getMem (a + 24#64)).toNat = n) ∧
    (M.getMem a = 0x8000000000000001#64 → (M.getMem (a + 24#64)).toNat = n) ∧
    (M.getMem a ≠ 0x8000000000000000#64 → M.getMem a ≠ 0x8000000000000001#64 →
      (M.getMem (a + 48#64)).toNat ≤ n ∧ M.getMem (a + 16#64) = M.getMem (a + 48#64))

/-- The heap one weight's evaluation may use at an opening point of `n` variables. -/
def wBudget (n : Nat) : Nat := 80 * n + 167

/-- **Every stacked claim's weight fits the opening point**: the `len` claims (`(StackWeight, E)`, `80` bytes) at
    `ptr`. -/
def StackClaimsOk (n : Nat) (ptr : Word) (len : Nat) (M : MachineState) : Prop :=
  ∀ i < len, WeightOk n (ptr + BitVec.ofNat 64 (Layouts.StackClaim.byteSize * i)) M

/-- The heap the claims' evaluations may use. -/
def claimsBudget (n len : Nat) : Nat := len * wBudget n

/-- One claim's weight from the vector's. -/
theorem StackClaimsOk.weight {n len : Nat} {ptr : Word} {M : MachineState} (h : StackClaimsOk n ptr len M)
    {i : Nat} (hi : i < len) : WeightOk n (ptr + BitVec.ofNat 64 (Layouts.StackClaim.byteSize * i)) M :=
  h i hi

end Rv64mc.Proof.Whir.StackClaimsOkB
