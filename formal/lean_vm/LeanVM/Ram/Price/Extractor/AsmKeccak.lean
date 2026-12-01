module

public import LeanVM.Ram.Price.Extractor.AsmKit

/-!
# Price models: Keccak-f

The models' price of EthLib's Keccak-f as the run compiles it (`keccakFC`), proved in
`LinkKeccakF.lean`, and a lane read from an array (`laneM`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-- An array's lane: the call, the entry. -/
def laneM : ℕ := call 2 + get + body

/-- Eight rounds of Keccak-f, the price `LinkKeccakF.lean` proves. -/
def keccakRoundsM : ℕ := 218068

/-- The rounds' end (no round left). -/
def keccakRoundsEndM : ℕ := 178

/-- Keccak-f, compiled from EthLib: three blocks of eight rounds, the end, the wrapper's call.
It evaluates to `654452`, the bound of `keccakFC_price_le`. -/
def keccakFM : ℕ := 3 * keccakRoundsM + keccakRoundsEndM + call 2 + body

end

end LeanVM.Ram.Price.Ext
