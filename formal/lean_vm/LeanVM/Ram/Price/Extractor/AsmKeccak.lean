module

public import LeanVM.Ram.Price.Extractor.AsmKit

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-!
# Price models: Keccak-f

The models (`AsmKit.lean`) of Keccak-f as the run computes it (`AS/Fast/Keccak.lean`): a lane
(`State.getD`, an array's entry), a rotation (`rot`), θ, ρπ, χι, a round, the `24` rounds.
Every function here runs on a fixed shape, so each model is a constant (`keccak_eq`). ρπ reads
each lane's source and rotation from two arrays (`piTable`, `rhoTable`), two entries a lane.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-- `State.getD a i`: the call, the entry. -/
def laneM : ℕ := call 2 + get + body

/-- `rot x n`: the test, two conversions, the shifts (`3` and `2` words), the difference, the
`or`. -/
def rotM : ℕ := call 2 + case + 10 * word + body

/-- `thetaD`: the five column sums, then each lane with two of them. -/
def thetaM : ℕ :=
  call 1 + ofFn 5 (5 * laneM + 8 * word) + letIn +
    ofFn 25 (laneM + 2 * (get + 2 * word) + rotM + 2 * word) + body

/-- `rhoPiD pi rho t`: per lane, its source and its rotation read from the arrays, the source
lane, the rotation. -/
def rhoPiM : ℕ := call 3 + ofFn 25 (2 * get + laneM + rotM) + body

/-- `chiIotaD b rc`: per lane, three lanes, their indices, `not`, `and`, two `xor`s, the test of
lane `0`. -/
def chiIotaM : ℕ := call 2 + ofFn 25 (3 * laneM + 14 * word + case) + body

/-- `keccakRoundD`. -/
def roundM : ℕ := call 4 + thetaM + call 3 + rhoPiM + call 2 + chiIotaM + body

/-- `keccakFD pi rho rcs a`, `n` round constants left. -/
def keccakFDM : ℕ → ℕ
  | 0 => opt + body
  | n + 1 => keccakFDM n + (opt + call 4 + roundM + call 4 + body)

/-- Keccak-f: the `24` rounds. -/
def keccakFM : ℕ := keccakFDM 24

/-- The models at `A = 3`. -/
theorem keccak_eq : laneM = 133 ∧ rotM = 319 ∧ roundM = 93475 ∧ keccakFM = 2248662 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext
