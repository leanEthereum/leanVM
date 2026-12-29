module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Run
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Spec
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3.Spec
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Spec
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Spec

/-!
# The sorts' contracts from their code

`sort_steps`: the code proofs give `SortStepsS`: `quicksort`'s step (`Quicksort.qs_step`, from
`median3_rec`'s, `sort4_stable`'s and `bidirectional_merge`'s contracts) and `drift::sort`'s in both
modes (`DriftSort.drift_spec`). `sorts_code_spec`: with `memcpy`'s contract, the contracts of
`quicksort` and `drift::sort` (`sorts_spec`), for the five functions placed in the binary.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

variable {Stp : MachineState → Prop}

section
variable [Host] {rt : Runtime}

/-- **The sorts' steps from their code**, the five functions placed. -/
theorem sort_steps {kq kd k3 k4 km : Nat}
    (hq : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code kq)
    (hd : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code kd)
    (h3 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k3)
    (h4 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k4)
    (hm : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code km) : SortStepsS Stp rt where
  qs := Quicksort.qs_step hq (fun _ hS => Median3.median3_to h3 hS) (fun _ hS => Sort4.sort4_to h4 hS)
    (fun _ hS => Merge.merge_to hm hS)
  eager := fun Sq hSq hqs hcpy => DriftSort.drift_spec hd (by omega) hSq hqs (fun h => absurd h (by decide)) hcpy
  lazy := fun Sq hSq hqs hcpy => DriftSort.drift_spec hd (by omega) hSq (DriftSort.QuicksortSpec.le hqs 32)
    (fun _ => hqs) hcpy

/-- **`quicksort`'s and `drift::sort`'s contracts from their code**, given `memcpy`'s with
`Sc ≥ 1280` bytes of stack: `quicksort` for limits at most `L` with `Sc + 944 + 128 L` bytes of stack,
eager `drift::sort` with `Sc + 816`, lazy `drift::sort` with `Sc + 17888`. -/
theorem sorts_code_spec {kq kd k3 k4 km Sc : Nat}
    (hq : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code kq)
    (hd : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code kd)
    (h3 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k3)
    (h4 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k4)
    (hm : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code km) (hcpy : MemcpySpec Sc)
    (hSc : 1280 ≤ Sc) :
    (∀ L S, Sc + 944 + 128 * L ≤ S → QuicksortS Stp rt S L) ∧ (∀ S, Sc + 816 ≤ S → DriftSortS Stp rt S true) ∧
      ∀ S, Sc + 17888 ≤ S → DriftSortS Stp rt S false :=
  sorts_spec (sort_steps hq hd h3 h4 hm) hcpy hSc

end

end

#guard_axioms sort_steps
#guard_axioms sorts_code_spec

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
