module

public import LeanVM.Guest.Fast.DiscreteLog
meta import LeanVM.Guest.Fast.DiscreteLog

/-!
# Tests: the decoder's readers over the discrete logarithm, run

The decoder's readers over `discreteLog` (`Guest/Fast/DiscreteLog.lean`), evaluated; the logarithm
itself is `Protocol/DiscreteLog.lean`'s, compiled:

* `cursorLenWith discreteLog p (p · gen^n)` is `n` for `n ≤ 2^32` and `0` past it, as
  `VerifySub.cursorLen`'s scan gives (`cursorLenWith_eq`);
* `gLogWith discreteLog`, B1's exponent of a power of `g` below `2^34` (`gLogWith_eq`).
-/

namespace LeanVMTests.Guest.DiscreteLog

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Extraction.Fast LeanVM.Guest.Fast
open LeanVM.Guest.Located

@[expose] public section

/-- A pseudo-random 64-bit word. -/
def lcg (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A pseudo-random nonzero word of `E`, its limbs nonzero or not as `s` falls. -/
def word (s : ℕ) : E :=
  E.ofLimbs (K.ofBits (if s % 3 = 0 then 0 else lcg s)) (K.ofBits (if s % 3 = 1 then 0 else lcg (s + 1)))

/-- The checks, the baby-step tables built once (`discreteLog` is `discreteLogWith` in
`discreteLogTables`), each named. -/
def checks : List (String × Bool) :=
  let T := discreteLogTables
  let dl := discreteLogWith T
  [("cursor", (List.range 8).all fun s ↦
      [0, 1, 7, 1000, 2 ^ 20, 2 ^ 32].all fun n ↦
        cursorLenWith dl (word s) (word s * gen ^ n) == n),
    ("cursor off", (List.range 4).all fun s ↦
      cursorLenWith dl (word s) (word s * gen ^ (2 ^ 32 + 1)) == 0 &&
        cursorLenWith dl (word s) (word (s + 1)) == 0 && cursorLenWith dl 0 (word s) == 0),
    ("gLog", ([0, 1, 5, 2 ^ 33, 2 ^ 34 - 1].all fun n ↦ gLogWith dl (ofK (addressOfIndex n))
        == n) &&
      gLogWith dl (ofK (addressOfIndex (2 ^ 34))) == 0 && gLogWith dl 0 == 0)]

/-- info: [] -/
#guard_msgs in
#eval (checks.filter fun c ↦ !c.2).map (·.1)

end
end LeanVMTests.Guest.DiscreteLog
