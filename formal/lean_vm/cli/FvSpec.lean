import LeanVM.FvEntry.Prove
import LeanVM.Guest.Bytecode
import LeanVM.Prover.Fast.Prover
import LeanVM.Prover.Fast.Guest

/-!
# `fv-spec`: the specification of the x86 binary's entry point, compiled

`lake exe fv-spec GUEST INPUT OUTPUT` is `fv_entry GUEST INPUT OUTPUT` (`crates/fv_entry/src/main.rs`)
with `leanvm_fv_prove` replaced by its specification, `LeanVM.FvEntry.fvProve` (`LeanVM/FvEntry/`), on
the same output buffer (`OUT_CAP`, `2^26` bytes): it writes the same bytes to `OUTPUT`, or prints
`fv_entry: error CODE` and exits with `1`. The guest is the deployed one (`guestProgram`, run as the
equal `guestArray`); `GUEST` is read and ignored, and must be the canonical guest's encoding for the
two to agree. `scripts/fv-diff.py` runs both on the same inputs and compares their outputs.

The specification's definitions are compiled here with `E`'s word-level product
(`fast_copy_modules`, as `leanvm-prove` compiles the prover), and `guestProve` as `guestProve.fast`.
-/

open LeanVM.Prover.Fast

fast_copy_modules LeanVM.FvEntry

/-! The copies the run needs exist: the build fails here otherwise. -/
example : @LeanVM.FvEntry.fvProveWith = @LeanVM.FvEntry.fvProveWith.fast :=
  LeanVM.FvEntry.fvProveWith.fast_eq
example : @LeanVM.FvEntry.Batch.bytecodeSums = @LeanVM.FvEntry.Batch.bytecodeSums.fast :=
  LeanVM.FvEntry.Batch.bytecodeSums.fast_eq
example : @LeanVM.FvEntry.Batch.aggregateDeferredClaims =
    @LeanVM.FvEntry.Batch.aggregateDeferredClaims.fast :=
  LeanVM.FvEntry.Batch.aggregateDeferredClaims.fast_eq

namespace FvSpec

/-- The run's program is the deployed guest's: `fvProveWith guestArray` is `fvProve`. -/
theorem fvProveWith_guestArray :
    LeanVM.FvEntry.fvProveWith LeanVM.Guest.guestArray = LeanVM.FvEntry.fvProve := by
  funext input outCap
  rw [LeanVM.FvEntry.fvProve, LeanVM.Guest.guestArray_eq]

/-- `OUT_CAP` (`crates/fv_entry/src/main.rs`): the binary's output buffer. -/
def outCap : ℕ := 2 ^ 26

def main (args : List String) : IO UInt32 := do
  let [guest, input, output] := args | do
    IO.eprintln "usage: fv-spec GUEST INPUT OUTPUT"; return 1
  let _ ← IO.FS.readBinFile guest
  let input ← IO.FS.readBinFile input
  match LeanVM.FvEntry.fvProveWith LeanVM.Guest.guestArray input.toList outCap with
  | .ok bytes =>
    IO.FS.writeBinFile output (ByteArray.mk bytes.toArray)
    return 0
  | .error e =>
    IO.eprintln s!"fv_entry: error {e.code}"
    return 1

end FvSpec

def main (args : List String) : IO UInt32 := FvSpec.main args
