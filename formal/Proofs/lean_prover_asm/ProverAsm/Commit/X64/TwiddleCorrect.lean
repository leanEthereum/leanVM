module

public import ProverAsm.Commit.X64.Twiddle
public import ProverAsm.Commit.X64.TwiddleSlow

/-!
# `AdditiveNttF64::twiddle` meets its contract (x86-64)

**`twiddle_correct`**: rustc's `twiddle(&self, layer, block)`, placed anywhere in the program, meets
`TwiddleSpec`'s contract given its constant pools (`TablesAt m twiddleStack twiddleTables`, which
`prover-fv/a` states in `TwiddlePre`): below `2^24` by `twiddle_fast`, from `2^24` on by
`twiddle_slow`.
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle
open ProverAsm.Statement.Commit.X64

public section

/-- **`twiddle` meets its contract.** -/
theorem twiddle_correct [Host] {k : Nat} (hp : Placed code k) (dim layer block : Nat) :
    Spec (Kraken.label! twiddleLabel)
      (fun m => TwiddlePre dim layer block m ∧ TablesAt m twiddleStack twiddleTables)
      (TwiddlePost dim layer block) := by
  intro m ⟨hpre, htab⟩
  by_cases h24 : block < 2 ^ 24
  · exact Twiddle.twiddle_fast hp h24 m hpre
  · exact TwiddleSlow.twiddle_slow hp (by omega) m ⟨hpre, htab⟩

end

end ProverAsm.Commit.X64
