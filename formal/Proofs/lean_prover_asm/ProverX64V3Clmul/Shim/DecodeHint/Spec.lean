module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Arm4
public import ProverX64V3Clmul.Shim.DecodeHint.Names.Arm6
public import ProverX64V3Clmul.Shim.DecodeHint.Names.Arm7
public import ProverX64V3Clmul.Shim.DecodeHint.Names.Arm15
import ProverAsm.Heavy

/-!
# `decode_hint` meets its contract

`decode_hint_spec_of` with every kind's arm: those that call out, `AllocArm` (`vec_with::<u32>`,
`free`) and the name arms (`string_of`, `free`), under their callees' contracts.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start (VwU32Spec)
open ProverX64V3Clmul.Shim.StartK (DecodeHintSpec StringOfSpec)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

public section

variable [Host] {rt : Runtime} {S : Nat} {k Sf Ss Sv : Nat}

/-- **`decode_hint`'s contract**, given `free`'s, `string_of`'s and `vec_with::<u32>`'s, each
callee's stack within `decode_hint`'s less its frame. -/
theorem decode_hint_spec (hp : Placed code k) (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf)
    (hSf : Sf + frameSize ≤ S) (hstr : StringOfSpec rt Ss) (hSs : Ss + frameSize ≤ S)
    (hvw : VwU32Spec rt Sv) (hSv : Sv + frameSize ≤ S) : DecodeHintSpec rt S :=
  decode_hint_spec_of hp hS fun _ _ _ _ hpre ↦
    arms_final hp hpre hS hfree (by omega) (arm4_final hp hpre hS hfree hSf hvw hSv)
      (fun _ _ hK hA ↦ arm6_final hp hpre hS hfree (by omega) hstr hSs hK hA)
      (fun _ _ hK hA ↦ arm7_final hp hpre hS hfree (by omega) hstr hSs hK hA)
      (fun _ _ hK hA ↦ arm15_final hp hpre hS hfree (by omega) hstr hSs hK hA)

#guard_axioms decode_hint_spec

end

end ProverX64V3Clmul.Shim.DecodeHint
