module

public import ProverAsm.Commit.X64.Twiddle
public import ProverAsm.Commit.X64.TwiddleSlow
public import ProverAsm.Heavy

/-!
# `AdditiveNttF64::twiddle` meets its contract (x86-64)

**`twiddle_correct`**: rustc's `twiddle(&self, layer, block)`, placed anywhere in the program, meets
`TwiddleSpec`'s contract: below `2^24` by `twiddle_fast`, from `2^24` on by `twiddle_slow`.
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle
open ProverAsm.Statement.Commit.X64

public section

/-- **`twiddle` meets its contract.** -/
theorem twiddle_correct [Host] {k : Nat} (hp : Placed code k) : TwiddleSpec := fun dim layer block m hpre => by
  by_cases h24 : block < 2 ^ 24
  · exact Twiddle.twiddle_fast hp h24 m hpre
  · exact TwiddleSlow.twiddle_slow hp (by omega) m hpre

end

#guard_axioms twiddle_correct

end ProverAsm.Commit.X64
