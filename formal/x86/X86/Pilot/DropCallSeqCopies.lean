module

public import X86.Pilot.DropCallSeq
public import X86.Pilot.DropLoopCopies
public import X86.Code.F.Ptr_drop_glue_20632ff3
public meta import X86.Code.F.Ptr_drop_glue_20632ff3
public import X86.Code.F.Ptr_drop_glue_f200d807
public meta import X86.Code.F.Ptr_drop_glue_f200d807
public import X86.Code.F.Drop_aac5f578
public meta import X86.Code.F.Drop_aac5f578
public meta import X86.Code.F.Drop_10d7844f
public meta import X86.Sym

/-!
# Drop glues calling drop glue, checked

`DropCallSeq`'s shapes and boundaries: the drop glue of `Vec<[Vec<[[u8; 32]; 2]>; 2]>`, which calls
`<Vec<[Vec<_>; 2]> as Drop>::drop` on the elements, then frees the buffer by a tail jump; the drop glue of
`AggregateProof`: two vectors, then a `Vec<Vec<MerklePath>>` (`<Vec<Vec<MerklePath>> as Drop>::drop`, then its
buffer by a tail jump).
-/

namespace X86.Pilot.DropCallSeq

open X86.Sym

@[expose] public section

/-- `Vec<[Vec<_>; 2]>`: the elements' drop (`DropLoop.pairs`), then the buffer. -/
def vecPairs : Shape :=
  ⟨24, 24, [(.r14, 24), (.rbx, 16)], 48,
    [.call X86.Code.F.Drop_10d7844f.sym [(.rdi, .load 0 8 8), (.rsi, .load 0 16 8)], .vec 0 8]⟩

def vecPairsB : List Bnd := [(4, 0, [(.rdi, .ptr 0 0)]), (9, 1, [(.r14, .ptr 0 0), (.rbx, .load 0 8 8)])]

theorem vecPairs_ok :
    allOk vecPairs X86.Code.F.Ptr_drop_glue_20632ff3.code X86.Code.F.Ptr_drop_glue_20632ff3.jumps vecPairsB = true := by
  decide +kernel

/-- `AggregateProof`: two vectors, then a `Vec<Vec<MerklePath>>`'s elements' drop and its buffer. -/
def aggProof : Shape :=
  ⟨72, 24, [(.r14, 24), (.rbx, 16)], 64,
    [.vec 0 8, .vec 24 32, .call X86.Code.F.Drop_aac5f578.sym [(.rdi, .load 0 56 8), (.rsi, .load 0 64 8)], .vec 48 56]⟩

def aggProofB : List Bnd :=
  [(4, 0, [(.rdi, .ptr 0 0)]), (9, 1, [(.rbx, .ptr 0 0)]), (14, 2, [(.rbx, .ptr 0 0)]),
    (19, 3, [(.rbx, .ptr 0 0), (.r14, .load 0 56 8)])]

theorem aggProof_ok :
    allOk aggProof X86.Code.F.Ptr_drop_glue_f200d807.code X86.Code.F.Ptr_drop_glue_f200d807.jumps aggProofB = true := by
  decide +kernel

end

end X86.Pilot.DropCallSeq
