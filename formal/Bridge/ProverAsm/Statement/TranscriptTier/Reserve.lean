module

public import Bridge.ProverAsm.Statement.RawVec

/-!
# The growth of a `Vec<u8>`

`ProverState`'s methods grow the proof's `Vec<u8>` through `fiat_shamir_prover`'s copy of
`RawVecInner::reserve::do_reserve_and_handle` (`reserveSym`), called as `do_reserve_and_handle(&mut
vec.buf, len, additional)` (RDI, RSI, RDX) when fewer than `additional` bytes are free. Its contract
`ReserveSpec` is `ReserveSpecFor` (`RawVec.lean`) for bytes: elements of size `1` and alignment `1`,
which this copy has in its code. The transcript's contracts take it as a callee's contract.
-/

@[expose] public section

namespace ProverAsm.Statement.TranscriptTier

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec

/-- **The contract of `do_reserve_and_handle`** on a `Vec<u8>`. -/
def ReserveSpec [Host] (rt : Runtime) (S : Nat) : Prop := ReserveSpecFor reserveSym 1 1 false rt S

end ProverAsm.Statement.TranscriptTier

end
