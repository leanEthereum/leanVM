module

public import X86.Pilot.DropLoop2Program
public import X86.Pilot.DropCallSeqCopies
public import X86.Pilot.DropCallLoopSpec
public import X86.Pilot.DropCallLoopCopies
public import X86.Pilot.DropCallLoopCallee

/-!
# Drop glues calling drop glue in the program

`DropCallSeq`'s and `DropCallLoop`'s contracts at their functions' addresses in the program, libc's `free` assumed;
each callee's contract the one proved at its address.
-/

namespace X86.Pilot

open X86.Pilot.DropCall X86.Pilot.DropCallSeq

@[expose] public section

theorem pairs_off : DropLoop.offOk DropLoop.pairs = true := by decide

/-- The callees of `Vec<[Vec<_>; 2]>`'s drop glue: `<Vec<[Vec<_>; 2]> as Drop>::drop`. -/
def vecPairsC [AllocModel] : Nat → Callee := fun _ => loopCallee DropLoop.pairs pairs_off

/-- The drop glue of `Vec<[Vec<[[u8; 32]; 2]>; 2]>`: the elements' two vectors each, then the buffer, freed: its
contract at its address in the program, libc's `free` assumed. -/
theorem dropCall_vecPairs [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_6.offset) (DropCallSeq.Pre vecPairs vecPairsC)
      (DropCallSeq.Post vecPairs vecPairsC) := by
  refine DropCallSeq.spec (X86.Code.F.Ptr_drop_glue_6.placed h) vecPairs_ok hfree fun v hv l as hs => ?_
  obtain rfl | rfl : v = 0 ∨ v = 1 := by simp only [vecPairs, List.length_cons, List.length_nil] at hv; omega
  · have h0 : stepAt vecPairs 0 = .call X86.Code.F.Drop.sym [(.rdi, .load 0 8 8), (.rsi, .load 0 16 8)] := rfl
    rw [h0] at hs
    cases hs
    refine ⟨loop_spec _ _ (Spec.at_entry (X86.Code.F.Drop.placed h) X86.Code.F.Drop.entry_at
      (dropLoop_pairs h hfree)), Nat.le_refl _, fun r hr => hr⟩
  · exact absurd hs (by simp [stepAt, vecPairs])

theorem merkle_off : DropLoop.offOk DropLoop.merkle = true := by decide

/-- The callees of `<Vec<Vec<MerklePath>> as Drop>::drop`: `<Vec<MerklePath> as Drop>::drop`. -/
def merklesC [AllocModel] : Nat → Callee := fun _ => loopCallee DropLoop.merkle merkle_off

/-- `<Vec<Vec<MerklePath>> as Drop>::drop`: each element's paths' vectors, then its buffer, freed: its contract at its
address in the program, libc's `free` assumed. -/
theorem dropCall_merkles [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Drop_8.offset) (DropCallLoop.Pre DropCallLoop.merkles merklesC)
      (DropCallLoop.Post DropCallLoop.merkles merklesC) := by
  refine DropCallLoop.spec (X86.Code.F.Drop_8.placed h) DropCallLoop.merkles_ok hfree fun v hv l as hs => ?_
  obtain rfl | rfl : v = 0 ∨ v = 1 := by
    simp only [DropCallLoop.merkles, List.length_cons, List.length_nil] at hv; omega
  · have h0 : DropCallLoop.stepAt DropCallLoop.merkles 0 =
        .call X86.Code.F.Drop_7.sym [(.rdi, .load 2 8 8), (.rsi, .load 2 16 8)] := rfl
    rw [h0] at hs
    cases hs
    refine ⟨loop_spec _ _ (Spec.at_entry (X86.Code.F.Drop_7.placed h) X86.Code.F.Drop_7.entry_at
      (dropLoop_merkle h hfree)), Nat.le_refl _, fun r hr => hr⟩
  · exact absurd hs (by simp [DropCallLoop.stepAt, DropCallLoop.merkles])

theorem merkles_off : DropCallLoop.offOk DropCallLoop.merkles = true := by decide
theorem merkles_ao : DropCallLoop.argsOff DropCallLoop.merkles = true := by decide

theorem merkles_hC [AllocModel] : ∀ v < DropCallLoop.merkles.steps.length, ∀ l as,
    DropCallLoop.stepAt DropCallLoop.merkles v = .call l as →
      (merklesC v).K ≤ AllocModel.stack + DropCallLoop.merkles.D ∧ ∀ r ∈ (merklesC v).args, r ∈ as.map Prod.fst := by
  intro v hv l as hs
  obtain rfl | rfl : v = 0 ∨ v = 1 := by
    simp only [DropCallLoop.merkles, List.length_cons, List.length_nil] at hv; omega
  · have h0 : DropCallLoop.stepAt DropCallLoop.merkles 0 =
        .call X86.Code.F.Drop_7.sym [(.rdi, .load 2 8 8), (.rsi, .load 2 16 8)] := rfl
    rw [h0] at hs
    cases hs
    exact ⟨Nat.le_refl _, fun r hr => hr⟩
  · exact absurd hs (by simp [DropCallLoop.stepAt, DropCallLoop.merkles])

/-- The callees of `AggregateProof`'s drop glue: `<Vec<Vec<MerklePath>> as Drop>::drop`. -/
def aggProofC [AllocModel] : Nat → Callee :=
  fun _ => DropCallLoop.loopCallee2 DropCallLoop.merkles merklesC merkles_off merkles_ao merkles_hC

/-- The drop glue of `aggregation::proof::AggregateProof`: two vectors, then a `Vec<Vec<MerklePath>>`'s paths'
vectors, its elements' buffers and its buffer, freed: its contract at its address in the program, libc's `free`
assumed. -/
theorem dropCall_aggProof [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_9.offset) (DropCallSeq.Pre aggProof aggProofC)
      (DropCallSeq.Post aggProof aggProofC) := by
  refine DropCallSeq.spec (X86.Code.F.Ptr_drop_glue_9.placed h) aggProof_ok hfree fun v hv l as hs => ?_
  have hv' : v < 4 := hv
  obtain rfl | rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  · exact absurd hs (by simp [stepAt, aggProof])
  · exact absurd hs (by simp [stepAt, aggProof])
  · have h0 : stepAt aggProof 2 = .call X86.Code.F.Drop_8.sym [(.rdi, .load 0 56 8), (.rsi, .load 0 64 8)] := rfl
    rw [h0] at hs
    cases hs
    refine ⟨DropCallLoop.loop_spec2 _ _ _ (Spec.at_entry (X86.Code.F.Drop_8.placed h) X86.Code.F.Drop_8.entry_at
      (dropCall_merkles h hfree)), ?_, fun r hr => hr⟩
    show AllocModel.stack + 32 + 24 + 8 ≤ AllocModel.stack + 64
    omega
  · exact absurd hs (by simp [stepAt, aggProof])

end

end X86.Pilot
