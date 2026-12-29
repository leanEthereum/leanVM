module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Spec
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.SortsCode

/-!
# `driftsort_main`'s contract from the code of its sort

`driftsort_code_to`: `driftsort_main` (`driftsort_to`) with `drift::sort`'s contract in lazy mode from its
code and its callees' (`sorts_code_spec`, `Sc + 17888` bytes of stack): the six functions placed,
`memcpy`'s contract with `Sc ≥ 1280` bytes, `malloc`'s and `free`'s with `Sm`; `Sc + 22048` bytes of
stack, and `Sm + 4160`. The only stop of these functions is that of a failed `malloc`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

variable {Stp : MachineState → Prop}

section
variable [Host] {rt : Runtime}

/-- **`driftsort_main` meets `DriftsortS`, from the code**: the six functions placed, given `memcpy`'s,
`malloc`'s and `free`'s contracts. -/
theorem driftsort_code_to {k kq kd k3 k4 km Sc Sm S : Nat} (hst : ∀ st, AllocStop st → Stp st)
    (hp : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code k)
    (hq : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code kq)
    (hd : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code kd)
    (h3 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k3)
    (h4 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k4)
    (hm : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code km)
    (hcpy : MemcpySpec Sc) (hSc : 1280 ≤ Sc) (hmal : MallocSpec rt Sm) (hfree : FreeSpec rt Sm)
    (hSm : Sm + 4160 ≤ S) (hS : Sc + 22048 ≤ S) : DriftsortS Stp rt S :=
  driftsort_to hst hp hmal hfree hSm
    ((sorts_code_spec hq hd h3 h4 hm hcpy hSc).2.2 (S - 4160) (by omega)) (by omega)

/-- **`driftsort_main` meets `DriftsortSpec`, from the code**: for a slice that is not empty and whose end does not
reach `2 ^ 64`, the run ends at its return or at a stop of the program (`AtStop`). It has no bound of `2 ^ 63` bytes on
the slice, unlike `driftsort_code_to`, which ends only at a failed allocation when `Stp` is `AllocStop`. -/
theorem driftsort_code_spec {k kq kd k3 k4 km Sc Sm S : Nat}
    (hp : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code k)
    (hq : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code kq)
    (hd : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code kd)
    (h3 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k3)
    (h4 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k4)
    (hm : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code km)
    (hcpy : MemcpySpec Sc) (hSc : 1280 ≤ Sc) (hmal : MallocSpec rt Sm) (hfree : FreeSpec rt Sm)
    (hSm : Sm + 4160 ≤ S) (hS : Sc + 22048 ≤ S) : DriftsortSpec rt S := by
  intro σ0 sizes xs sp c m0 hpre
  rw [entry_label hp]
  exact driftsort_run (Stp := AtStop) (fun _ h => h.atStop) hp hmal hfree hSm
    ((sorts_code_spec hq hd h3 h4 hm hcpy hSc).2.2 (S - 4160) (by omega)) (by omega) (hpre := hpre)
    (.inr fun _ h => h)

end

end

#guard_axioms driftsort_code_to
#guard_axioms driftsort_code_spec

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain
