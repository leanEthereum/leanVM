module

public import ProverAsm.Bus.X64.Sort.QsP.Code
public import ProverAsm.Bus.X64.Sort.QsL.Loop
public import ProverAsm.Heavy

/-!
# `quicksort<(usize, Placement)>`'s contract

`quicksort_specS`: placed at `k`, its label there, it meets `QuicksortSpec` for limits at most `L` with
`B + 96 (L + 1)` bytes of stack, given its small sort's, `heapsort`'s and `median3_rec`'s contracts with `B`, a run
ending at its return or where theirs may (`Stp`). `quicksort_spec` is the contract with a stop entry.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure05

set_option Elab.async false

@[expose] public section

/-- **`quicksort<(usize, Placement)>`'s contract**, for limits at most `L` with `B + 96 (L + 1)` bytes of stack, a run
ending at its return or where its callees' may. -/
theorem quicksort_specS [Host] {Stp : MachineState → Prop} {rt : Runtime} {k : Nat} (hp : Placed code k)
    (hl : Kraken.label! quicksortLabel = Host.addrOf k) {B : Nat}
    (hss : ∀ S, B ≤ S → UnstableS Stp smallSortLabel rt S TripleAt 24 0 32 Le)
    (hheap : ∀ S n1, B ≤ S → UnstableS Stp heapsortLabel rt S TripleAt 24 1 n1 Le)
    (hm3 : ∀ S, B ≤ S → Median3S Stp median3Label rt S TripleAt 24) (L S : Nat) (hS : B + 96 * (L + 1) ≤ S) :
    QuicksortS Stp quicksortLabel rt S TripleAt 24 Le L :=
  QsL.spec (E := EP) CP sP_ok hp hl hss hheap hm3 L S hS

/-- **`quicksort<(usize, Placement)>`'s contract**, for limits at most `L` with `B + 96 (L + 1)` bytes of stack. -/
theorem quicksort_spec [Host] {rt : Runtime} {k : Nat} (hp : Placed code k)
    (hl : Kraken.label! quicksortLabel = Host.addrOf k) {B : Nat}
    (hss : ∀ S, B ≤ S → UnstableSpec smallSortLabel rt S TripleAt 24 0 32 Le)
    (hheap : ∀ S n1, B ≤ S → UnstableSpec heapsortLabel rt S TripleAt 24 1 n1 Le)
    (hm3 : ∀ S, B ≤ S → Median3Spec median3Label rt S TripleAt 24) (L S : Nat) (hS : B + 96 * (L + 1) ≤ S) :
    QuicksortSpec quicksortLabel rt S TripleAt 24 Le L :=
  quicksort_specS (Stp := AtStop) hp hl hss hheap hm3 L S hS

#guard_axioms quicksort_spec

end

end ProverAsm.Bus.X64.Sort.QsP
