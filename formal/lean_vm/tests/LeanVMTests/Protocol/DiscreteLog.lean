import LeanVM.Protocol.Extraction.Fast.DiscreteLog
import LeanVMTests.Runs

/-!
# Tests: the discrete logarithm, run

`discreteLog` (Pohlig-Hellman over the factors of `2^64 - 1`,
`Protocol/Extraction/Fast/DiscreteLog.lean`; proved: `discreteLog_eq_some_iff`), compiled
(`lake exe test-runs`): the logarithm of `g^n` is `n mod (2^64 - 1)`, at exponents across the range
(small, at the baby-step strides, near the order), every nonzero word has one, and `0` has none.
The decoder's readers over it are `Guest/DiscreteLog.lean`'s.
-/

namespace LeanVMTests.Protocol.DiscreteLog

open LeanVM.Parameters LeanVM.Extraction.Fast

/-- A pseudo-random 64-bit word. -/
def lcg (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Exponents across the range: small ones, the baby-step strides `2^12` and `2^16` and their
neighbours, the giant steps' ends, pseudo-random ones and the order's edge. -/
def exponents : List ℕ :=
  [0, 1, 2, 3, 640, 4095, 4096, 4097, 65535, 65536, 65537, 6700416, 6700417, 2 ^ 32, 2 ^ 34,
    2 ^ 63, 2 ^ 64 - 3, 2 ^ 64 - 2] ++ (List.range 16).map fun i ↦ lcg (i + 1) % (2 ^ 64 - 1)

test_runs runs := [
  ("the logarithm of g^n is n", fun _ ↦
    exponents.all fun n ↦ discreteLog (addressOfIndex n) == some n),
  -- past the order, the exponent modulo it
  ("past the order, n mod (2^64 - 1)", fun _ ↦
    discreteLog (addressOfIndex (2 ^ 64 - 1)) == some 0 &&
      discreteLog (addressOfIndex (2 ^ 64 + 5)) == some 6),
  -- every nonzero word is a power of `g`, and its logarithm an exponent of it
  ("every nonzero word has a logarithm", fun _ ↦ (List.range 32).all fun i ↦
    let x := K.ofBits (lcg (i + 100))
    x == 0 || (discreteLog x).any fun n ↦ addressOfIndex n == x && decide (n < 2 ^ 64 - 1)),
  ("0 has none", fun _ ↦ discreteLog 0 == none)]

end LeanVMTests.Protocol.DiscreteLog
