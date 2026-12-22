module

public import Spec.Prover.KeccakLayer
import ProverAsm.Heavy
public meta import Spec.Keccak

/-!
# The Rust's Keccak tables are the statement's

The witness build reads `keccak256`'s tables (`crates/keccak256/src/lib.rs`, through
`primitives::hash`): `RC` (ι, `witness::block`'s round constants), `RHO` and `PI` (ρ and π, in
`positions::linear`). The model uses the statement's `keccakRC`, `keccakRho` and `keccakPi`; here they
are the Rust's, written as the Rust writes them (`PI` by its `const` loop).
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters

@[expose] public section

/-- `RC` (`lib.rs:51`). -/
def rustRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `RHO` (`lib.rs:79`). -/
def rustRHO : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- `PI` (`lib.rs:84`): lane `i = x + 5y` goes to `y + 5·((2x + 3y) mod 5)`. -/
def rustPI : List Nat := (List.range 25).map fun i ↦ i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

theorem rustRC_eq : rustRC = keccakRC := by heavy_decide

theorem rustRHO_eq : rustRHO = keccakRho := by heavy_decide

theorem rustPI_eq : ∀ i < 25, rustPI.getD i 0 = keccakPi i := by heavy_decide

end

end ProverAsm.Model.KeccakGkr.Witness
