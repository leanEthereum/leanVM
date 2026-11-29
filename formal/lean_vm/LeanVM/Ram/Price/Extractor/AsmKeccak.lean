module

public import LeanVM.Ram.Price.Extractor.AsmKit

/-!
# Price models: Keccak-f

The models (`AsmKit.lean`) of Keccak-f as the run computes it (`AS/Fast/Keccak.lean`): a lane
(`Keccak.lane`, an array's entry), a rotation (`rot`), θ, ρπ, χι, a round, the `24` rounds.
Every function here runs on a fixed shape, so each model is a constant: `keccakFM`, about
`2^23.1`. Its largest part is ρπ's rotation read from the list `keccakRho` (`rho.getD i 0`, a
walk of up to `25` cells per lane), `2^22.7`: an array would leave about `2^21.2`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-- `Keccak.lane a i`: the call, the entry. -/
def laneM : ℕ := call 2 + get + body

/-- `rot x n`: the test, two conversions, the shifts (`3` and `2` words), the difference, the
`or`. -/
def rotM : ℕ := call 2 + case + 10 * word + body

/-- `thetaD`: the five column sums, then each lane with two of them. -/
def thetaM : ℕ :=
  call 1 + ofFn 5 (5 * laneM + 8 * word) + letIn +
    ofFn 25 (laneM + 2 * (get + 2 * word) + rotM + 2 * word) + body

/-- `keccakPiInv j`: eight primitives. -/
def piInvM : ℕ := call 1 + 8 * word + body

/-- `rhoPiD rho t`: per lane, its source, the source lane, its rotation read from the list `rho`,
the rotation. -/
def rhoPiM : ℕ := call 2 + ofFn 25 (piInvM + letIn + laneM + nth 24 + rotM) + body

/-- `chiIotaD b rc`: per lane, three lanes, their indices, `not`, `and`, two `xor`s, the test of
lane `0`. -/
def chiIotaM : ℕ := call 2 + ofFn 25 (3 * laneM + 14 * word + case) + body

/-- `keccakRoundD`. -/
def roundM : ℕ := call 3 + thetaM + call 2 + rhoPiM + call 2 + chiIotaM + body

/-- `keccakFD rho rcs a`, `n` round constants left. -/
def keccakFDM : ℕ → ℕ
  | 0 => opt + body
  | n + 1 => keccakFDM n + (opt + call 3 + roundM + call 3 + body)

/-- Keccak-f: the `24` rounds. -/
def keccakFM : ℕ := keccakFDM 24

theorem keccakFDM_eq (n : ℕ) : keccakFDM n = n * (opt + call 3 + roundM + call 3 + body) +
    (opt + body) :=
  rec_eq (fun _ ↦ rfl) _

/-- The models at `A = 3`: Keccak-f about `2^23.1`, its ρπ `2^22.7`. -/
theorem keccak_eq : laneM = 133 ∧ rotM = 319 ∧ roundM = 377039 ∧ keccakFM = 9053622 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext
