module

public import ProverAsm.Bus.X64.Sort.IpnP.Spec
public import ProverAsm.Bus.X64.Sort.QsP.Spec
public import ProverAsm.Bus.X64.Sort.SmallP.Spec
public import ProverAsm.Bus.X64.Sort.HeapK.P
public import ProverAsm.Bus.X64.Sort.Median3K.P
public import ProverAsm.Contract.Sort.Hole

/-!
# `ipnsort<(usize, Placement)>`'s contract from the placed code, without a stop

The five functions placed on the host (`SortPlaced`), and `13696` bytes of stack: `1408` for `median3_rec`, the
deepest callee, and `96` for each of the `quicksort`'s `128` limits. Then `ipnsort` returns, with the slice sorted, from
every state that `SortPre` admits (`ipnsort_nostop`), and it leaves the runtime's hole alone (`ipnsort_hole_nostop`).

No stop entry is reached. The one that the code calls is `panic_on_ord_violation`, at the end of
`small_sort_general`'s merge: the keys are compared as numbers, a total preorder, so the two merges meet
(`SmallP.od_step`). The `quicksort`'s `ud2` is no stop entry but a fault: it is refuted by the partition's count, less
than the elements'.
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort

set_option Elab.async false

@[expose] public section

/-- `ipnsort<(usize, Placement)>` and the four functions it reaches, placed on the host. -/
structure SortPlaced [Host] : Prop where
  ipn : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure1Closure0.code k
  quick : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure1Closure05.code k
  small : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure1Closure03.code k
  heap : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure1Closure04.code k
  median : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure1Closure02.code k

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **The `quicksort`'s contract without a stop**, for limits at most `L` with `1408 + 96 (L + 1)` bytes of stack. -/
theorem quicksort_nostop (hp : SortPlaced) {L : Nat} (hS : 1408 + 96 * (L + 1) ≤ S) :
    QuicksortS NoStop quicksortLabel rt S TripleAt 24 QsP.Le L := by
  obtain ⟨_, hq⟩ := hp.quick
  obtain ⟨_, hs⟩ := hp.small
  obtain ⟨_, hh⟩ := hp.heap
  obtain ⟨_, hm⟩ := hp.median
  exact QsP.quicksort_specS hq (hq.label (j := 0) rfl) (B := 1408)
    (fun S hS => SmallP.small_sort_nostop hs (by omega)) (fun S n1 hS => HeapK.P.heapsort_nostop hh (by omega))
    (fun S hS σ xs v => .of_spec (Median3K.median3_spec_nostop Median3K.P.C tripleAt_local tripleAt_mapped hm
      (hm.label (j := 0) rfl) hS σ xs v)) L S hS

/-- `ipnsort`'s contract, a run ending at its return only. -/
theorem ipnsort_closedS (hp : SortPlaced) (hS : 13696 ≤ S) : IpnsortS NoStop rt S := by
  obtain ⟨_, hi⟩ := hp.ipn
  exact ipnsort_specS hi (quicksort_nostop hp (by omega))

/-- **`ipnsort<(usize, Placement)>` meets its contract**, from the placed code. -/
theorem ipnsort_closed (hp : SortPlaced) (hS : 13696 ≤ S) : IpnsortSpec rt S :=
  fun σ xs => (ipnsort_closedS hp hS σ xs).any

/-- **`ipnsort<(usize, Placement)>` returns, the slice sorted**: its contract without a stop. -/
theorem ipnsort_nostop (hp : SortPlaced) (hS : 13696 ≤ S) (σ : RtState) (xs : List (Nat × Nat × Nat)) :
    Spec (Kraken.label! ipnsortLabel) (SortPre rt S σ TripleAt 24 21 xs)
      (SortPost rt S σ TripleAt 24 (List.Pairwise fun x y ↦ x.2.2 ≤ y.2.2) xs) :=
  (ipnsort_closedS hp hS σ xs).spec

/-- **`ipnsort<(usize, Placement)>` returns, the slice sorted and the hole left alone**: its contract with the hole,
without a stop. -/
theorem ipnsort_hole_nostop (hp : SortPlaced) (hS : 13696 ≤ S) (σ : RtState) (xs : List (Nat × Nat × Nat)) :
    Spec (Kraken.label! ipnsortLabel) (SortPre rt S σ TripleAt 24 21 xs) (fun m m' =>
      SortPost rt S σ TripleAt 24 (List.Pairwise fun x y ↦ x.2.2 ≤ y.2.2) xs m m' ∧ HoleKept m m') :=
  (ipnsort_holeS (fun _ => ipnsort_closedS hp hS) rt σ xs).spec

/-- **The contract with the hole**, from the placed code. -/
theorem ipnsort_hole_closed (hp : SortPlaced) (hS : 13696 ≤ S) : IpnsortHoleSpec rt S :=
  ipnsort_hole (fun _ => ipnsort_closed hp hS) rt

end

end

#guard_axioms ipnsort_closed

#guard_axioms ipnsort_nostop

#guard_axioms ipnsort_hole_nostop

#guard_axioms ipnsort_hole_closed

end ProverAsm.Bus.X64.Sort.IpnP
