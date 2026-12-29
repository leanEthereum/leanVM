module

public import ProverX64V3Clmul.Shim.DecodeHint.Spec
public import ProverX64V3Clmul.Shim.Start.Callees.StringOf
public import ProverAsm.Runtime.X64.GrowOneCopies

/-!
# `decode_hint` from the C library's contracts

`string_of_libc` and `decode_hint_libc`: the contracts of `string_of` and `decode_hint` from the placed code of these functions and of the functions they call, and from
the contracts of `malloc`, `realloc`, `free` and `memcpy` at one stack size `S0`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {S0 S : Nat} {kb ks kg kv kd : Nat}

/-- **`string_of`'s contract** from `malloc`'s and `memcpy`'s: 128 bytes of stack more than they take. -/
theorem string_of_libc (hb : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code kb)
    (hs : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.code ks) (hmal : MallocSpec rt S0)
    (hcpy : MemcpySpec S0) (hS : S0 + 128 ≤ S) : StringOfSpec rt S :=
  Start.StringOf.stringOf_spec hs (ProverAsm.Runtime.X64.FinishGrowB7.fgB7_spec hb hmal (Nat.le_refl (S0 + 48)))
    hcpy (by omega) (by omega)

/-- **`decode_hint`'s contract** from the C library's: 240 bytes of stack more than they take. -/
theorem decode_hint_libc (hb : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code kb)
    (hs : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.code ks)
    (hg : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code kg)
    (hv : Placed ProverX64V3Clmul.Prove.VecWithU32.code kv)
    (hd : Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.code kd) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hfree : FreeSpec rt S0) (hcpy : MemcpySpec S0) (hS : S0 + 240 ≤ S) :
    DecodeHintSpec rt S :=
  DecodeHint.decode_hint_spec (Sf := S0) (Ss := S0 + 128) (Sv := S0 + 128) hd
    (by show 112 ≤ S; omega) hfree (by show S0 + 112 ≤ S; omega)
    (string_of_libc hb hs hmal hcpy (Nat.le_refl _)) (by show S0 + 128 + 112 ≤ S; omega)
    (Callees.VecWith.u32_spec hv
      (ProverAsm.Runtime.X64.GrowOneCopies.fg_specAl_pin (S := S0 + 80) hg hmal hre (Nat.le_refl _)) (by omega))
    (by show S0 + 128 + 112 ≤ S; omega)

end

#guard_axioms string_of_libc
#guard_axioms decode_hint_libc

end ProverX64V3Clmul.Shim.StartK
