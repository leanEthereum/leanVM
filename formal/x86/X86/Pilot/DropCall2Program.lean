module

public import X86.Pilot.DropCallProgram
public import X86.Pilot.DropCoordSpec
public import X86.Pilot.DropCall2Copies
public import X86.Pilot.DropCall2Callee
public import X86.Pilot.DropGPowSpec

/-!
# Drop glues over `Coord`, `Block` and `Layout` in the program

The drop glue of `Vec<Coord>` (recursive, at every depth `N`), `<Vec<Block> as Drop>::drop` (`DropCallLoop`, the
coordinates' drop glue its callee) and the drop glue of `cpu::layout::Layout` (`DropCallSeq`, three of those slice
drops its callees) at their addresses in the program, libc's `free` assumed. The depth bounds the stack. Then
`<Vec<(AggregateClaims, AggregateProof)> as Drop>::drop` (`DropCallLoop`, the claims' `DropVec2` drop glue and the
proof's `DropCallSeq` drop glue its callees), and the drop glue of `GPow` (three vectors and an optional box).
-/

namespace X86.Pilot

open X86.Pilot.DropCall

@[expose] public section

/-- The drop glue of `Vec<leaf::Coord>`: each `Sum` element's vector (recursively, `N` levels), then the buffer,
freed: its contract at its address in the program, libc's `free` assumed. -/
theorem dropCall_coord [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) (N : Nat) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_14.offset) (DropCoord.Pre N) (DropCoord.Post N) :=
  DropCoord.spec (X86.Code.F.Ptr_drop_glue_14.placed h) hfree N

/-- The callees of `<Vec<Block> as Drop>::drop` at depth `N`: the drop glue of `Vec<Coord>`. -/
def blocksC [AllocModel] (N : Nat) : Nat → Callee := fun _ => DropCoord.coordC N

/-- The callee stack of `<Vec<Block> as Drop>::drop` at depth `N`. -/
def blocksD (N : Nat) : Nat := 48 * N + 48

theorem blocks_hC [AllocModel] (N : Nat) : ∀ v < (DropCallLoop.blocks6 (blocksD N)).steps.length, ∀ l as,
    DropCallLoop.stepAt (DropCallLoop.blocks6 (blocksD N)) v = .call l as →
      (blocksC N v).K ≤ AllocModel.stack + (DropCallLoop.blocks6 (blocksD N)).D ∧
        ∀ r ∈ (blocksC N v).args, r ∈ as.map Prod.fst := by
  intro v hv l as hs
  obtain rfl | rfl : v = 0 ∨ v = 1 := by
    simp only [DropCallLoop.blocks6, List.length_cons, List.length_nil] at hv; omega
  · have h0 : DropCallLoop.stepAt (DropCallLoop.blocks6 (blocksD N)) 0 =
        .call X86.Code.F.Ptr_drop_glue_14.sym [(.rdi, .ptr 2 16)] := rfl
    rw [h0] at hs
    cases hs
    refine ⟨?_, fun r hr => hr⟩
    show AllocModel.stack + 48 * N + 48 ≤ AllocModel.stack + (48 * N + 48)
    omega
  · exact absurd hs (by simp [DropCallLoop.stepAt, DropCallLoop.blocks6])

/-- `<Vec<leaf::Block> as Drop>::drop`: each element's coordinates (the drop glue of `Vec<Coord>` at depth `N`), then
its padding's buffer, freed: its contract at its address in the program, libc's `free` assumed. -/
theorem dropCall_blocks [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) (N : Nat) :
    Spec (Host.addrOf X86.Code.F.Drop_6.offset) (DropCallLoop.Pre (DropCallLoop.blocks6 (blocksD N)) (blocksC N))
      (DropCallLoop.Post (DropCallLoop.blocks6 (blocksD N)) (blocksC N)) := by
  refine DropCallLoop.spec (X86.Code.F.Drop_6.placed h) (DropCallLoop.blocks6_ok _) hfree fun v hv l as hs => ?_
  obtain ⟨hK, ha⟩ := blocks_hC N v hv l as hs
  refine ⟨?_, hK, ha⟩
  obtain rfl | rfl : v = 0 ∨ v = 1 := by
    simp only [DropCallLoop.blocks6, List.length_cons, List.length_nil] at hv; omega
  · have h0 : DropCallLoop.stepAt (DropCallLoop.blocks6 (blocksD N)) 0 =
        .call X86.Code.F.Ptr_drop_glue_14.sym [(.rdi, .ptr 2 16)] := rfl
    rw [h0] at hs
    cases hs
    exact Spec.at_entry (X86.Code.F.Ptr_drop_glue_14.placed h) X86.Code.F.Ptr_drop_glue_14.entry_at
      (dropCall_coord h hfree N)
  · exact absurd hs (by simp [DropCallLoop.stepAt, DropCallLoop.blocks6])

theorem blocks6_off (D : Nat) : DropCallLoop.offOk (DropCallLoop.blocks6 D) = true := rfl
theorem blocks6_ao (D : Nat) : DropCallLoop.argsOff (DropCallLoop.blocks6 D) = true := rfl

/-- The callee stack of the drop glue of `Layout` at depth `N`. -/
def layoutD (N : Nat) : Nat := 48 * N + 80

/-- The callees of the drop glue of `Layout` at depth `N`: `<Vec<Block> as Drop>::drop`. -/
def layoutC [AllocModel] (N : Nat) : Nat → Callee :=
  fun _ => DropCallLoop.loopCallee2 (DropCallLoop.blocks6 (blocksD N)) (blocksC N) (blocks6_off _) (blocks6_ao _)
    (blocks_hC N)

theorem layout_call {N v : Nat} {l : Label} {as : List (Reg64 × Sym)}
    (hv : v < (DropCallSeq.layout (layoutD N)).steps.length)
    (hs : DropCallSeq.stepAt (DropCallSeq.layout (layoutD N)) v = .call l as) :
    l = X86.Code.F.Drop_6.sym ∧ as.map Prod.fst = [.rdi, .rsi] := by
  have hv' : v < 7 := hv
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
  all_goals first
    | (cases hs; exact ⟨rfl, rfl⟩)
    | exact absurd hs (by simp [DropCallSeq.stepAt, DropCallSeq.layout])

/-- The drop glue of `cpu::layout::Layout`: `push`, `pull` and `count` (each its blocks' coordinates and padding, then
its buffer), then `placements`' buffer, freed: its contract at its address in the program, libc's `free` assumed. -/
theorem dropCall_layout [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) (N : Nat) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_13.offset)
      (DropCallSeq.Pre (DropCallSeq.layout (layoutD N)) (layoutC N))
      (DropCallSeq.Post (DropCallSeq.layout (layoutD N)) (layoutC N)) := by
  refine DropCallSeq.spec (X86.Code.F.Ptr_drop_glue_13.placed h) (DropCallSeq.layout_ok _) hfree
    fun v hv l as hs => ?_
  obtain ⟨rfl, ha⟩ := layout_call hv hs
  refine ⟨DropCallLoop.loop_spec2 _ _ _ (Spec.at_entry (X86.Code.F.Drop_6.placed h) X86.Code.F.Drop_6.entry_at
    (dropCall_blocks h hfree N)), ?_, fun r hr => by rw [ha]; exact hr⟩
  show AllocModel.stack + (48 * N + 48) + 24 + 8 ≤ AllocModel.stack + (48 * N + 80)
  omega

theorem aggProof_off : DropCallSeq.offOk DropCallSeq.aggProof = true := by decide
theorem aggProof_ao : DropCallSeq.argsOff DropCallSeq.aggProof = true := by decide

theorem aggProof_hC [AllocModel] : ∀ v < DropCallSeq.aggProof.steps.length, ∀ l as,
    DropCallSeq.stepAt DropCallSeq.aggProof v = .call l as →
      (aggProofC v).K ≤ AllocModel.stack + DropCallSeq.aggProof.D ∧ ∀ r ∈ (aggProofC v).args, r ∈ as.map Prod.fst := by
  intro v hv l as hs
  have hv' : v < 4 := hv
  obtain rfl | rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  · exact absurd hs (by simp [DropCallSeq.stepAt, DropCallSeq.aggProof])
  · exact absurd hs (by simp [DropCallSeq.stepAt, DropCallSeq.aggProof])
  · have h0 : DropCallSeq.stepAt DropCallSeq.aggProof 2 =
        .call X86.Code.F.Drop_8.sym [(.rdi, .load 0 56 8), (.rsi, .load 0 64 8)] := rfl
    rw [h0] at hs
    cases hs
    refine ⟨?_, fun r hr => hr⟩
    show AllocModel.stack + 32 + 24 + 8 ≤ AllocModel.stack + 64
    omega
  · exact absurd hs (by simp [DropCallSeq.stepAt, DropCallSeq.aggProof])

/-- The callees of `<Vec<(AggregateClaims, AggregateProof)> as Drop>::drop`: the drop glues of `AggregateClaims` and
`AggregateProof`. -/
def pairsC [AllocModel] : Nat → Callee
  | 0 => DropVec2.vec2C
  | _ => DropCallSeq.seqCallee2 DropCallSeq.aggProof aggProofC aggProof_off aggProof_ao aggProof_hC

theorem pairs_step {v : Nat} {l : Label} {as : List (Reg64 × Sym)} (hv : v < DropCallLoop.pairs3.steps.length)
    (hs : DropCallLoop.stepAt DropCallLoop.pairs3 v = .call l as) :
    (v = 0 ∧ l = X86.Code.F.Ptr_drop_glue_8.sym ∧ as = [(.rdi, .ptr 2 0)]) ∨
      (v = 1 ∧ l = X86.Code.F.Ptr_drop_glue_9.sym ∧ as = [(.rdi, .ptr 2 88)]) := by
  obtain rfl | rfl : v = 0 ∨ v = 1 := by
    simp only [DropCallLoop.pairs3, List.length_cons, List.length_nil] at hv; omega
  · cases hs; exact .inl ⟨rfl, rfl, rfl⟩
  · cases hs; exact .inr ⟨rfl, rfl, rfl⟩

/-- `<Vec<(AggregateClaims, AggregateProof)> as Drop>::drop`: each element's claims (two vectors) and proof (two
vectors, a `Vec<Vec<MerklePath>>`), freed: its contract at its address in the program, libc's `free` assumed. -/
theorem dropCall_pairs [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Drop_3.offset) (DropCallLoop.Pre DropCallLoop.pairs3 pairsC)
      (DropCallLoop.Post DropCallLoop.pairs3 pairsC) := by
  refine DropCallLoop.spec (X86.Code.F.Drop_3.placed h) DropCallLoop.pairs3_ok hfree fun v hv l as hs => ?_
  rcases pairs_step hv hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨DropVec2.vec2_spec (Spec.at_entry (X86.Code.F.Ptr_drop_glue_8.placed h)
      X86.Code.F.Ptr_drop_glue_8.entry_at (DropVec2.spec (X86.Code.F.Ptr_drop_glue_8.placed h) DropVec2.a8
        DropVec2.b8 hfree)), ?_, fun r hr => hr⟩
    show AllocModel.stack + 16 ≤ AllocModel.stack + 96
    omega
  · refine ⟨DropCallSeq.seq_spec2 aggProof_off aggProof_ao aggProof_hC (Spec.at_entry
      (X86.Code.F.Ptr_drop_glue_9.placed h) X86.Code.F.Ptr_drop_glue_9.entry_at (dropCall_aggProof h hfree)), ?_,
      fun r hr => hr⟩
    show AllocModel.stack + 64 + 24 + 8 ≤ AllocModel.stack + 96
    omega

/-- The drop glue of `cpu::hints::GPow`: three vectors, then a nonnull box's vector and the box, freed: its contract
at its address in the program, libc's `free` assumed. -/
theorem drop_gpow [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_16.offset) DropGPow.Pre DropGPow.Post :=
  DropGPow.spec (X86.Code.F.Ptr_drop_glue_16.placed h) hfree

end

end X86.Pilot
