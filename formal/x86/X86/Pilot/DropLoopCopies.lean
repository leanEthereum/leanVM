module

public import X86.Pilot.DropLoop
public import X86.Code.F.Drop_a05cf5a5
public import X86.Code.F.Drop_10d7844f
public import X86.Code.F.Ptr_drop_glue_62066940
public import X86.Code.F.Ptr_drop_glue_97d6080b
public meta import X86.Code.F.Drop_a05cf5a5
public meta import X86.Code.F.Drop_10d7844f
public meta import X86.Code.F.Ptr_drop_glue_62066940
public meta import X86.Code.F.Ptr_drop_glue_97d6080b
public meta import X86.Sym

/-!
# The drop glues of vectors of structs, checked

`DropLoop`'s shapes and boundaries for `<Vec<MerklePath> as Drop>::drop`, `<Vec<[Vec<[[u8; 32]; 2]>; 2]> as
Drop>::drop`, the drop glues of `Vec<DeferredBytecodeClaim>` and of `whir::ProverData`.
-/

namespace X86.Pilot.DropLoop

open X86.Sym

@[expose] public section

/-- `len - index`, a counter decremented. -/
def downA : Aff := ⟨0, 0, 1, -1, 0⟩
/-- The index, a counter incremented. -/
def upA : Aff := ⟨0, 0, 0, 1, 0⟩
/-- An element's address plus `o`. -/
def elemA (esz o : Nat) : Aff := ⟨0, 1, 0, BitVec.ofNat 64 esz, BitVec.ofNat 64 o⟩

/-- `Vec<MerklePath>`'s elements: 56 bytes, two vectors. -/
def merkle : Shape := ⟨0, 24, [(.r14, 24), (.rbx, 16)], [], 56, [(0, 8), (24, 32)], none⟩

def merkleB : List Bnd :=
  let R := [(.r14, elemA 56 32), (.rbx, downA)]
  [⟨9, .loop, 0, R⟩, ⟨14, .loop, 1, R⟩, ⟨19, .loop, 2, R⟩, ⟨23, .post, 0, []⟩]

theorem merkle_ok : allOk merkle X86.Code.F.Drop_a05cf5a5.code X86.Code.F.Drop_a05cf5a5.jumps merkleB = true := by
  decide +kernel

/-- `Vec<[Vec<_>; 2]>`'s elements: 48 bytes, two vectors, a loop of two turns. -/
def pairs : Shape :=
  ⟨0, 40, [(.r15, 40), (.r14, 32), (.r13, 24), (.r12, 16), (.rbx, 8)], [], 48, [(0, 8), (24, 32)], none⟩

def pairsB : List Bnd :=
  let R := [(.r12, elemA 48 0), (.r14, ptrA), (.r15, upA), (.rbx, lenA)]
  [⟨17, .loop, 0, (.rax, .cst 0) :: (.r13, .cst 0) :: R⟩, ⟨24, .loop, 1, (.r13, .cst 0) :: R⟩,
    ⟨17, .loop, 1, (.rax, .cst 1) :: (.r13, .cst 1) :: R⟩, ⟨24, .loop, 2, (.r13, .cst 1) :: R⟩, ⟨32, .post, 0, []⟩]

theorem pairs_ok : allOk pairs X86.Code.F.Drop_10d7844f.code X86.Code.F.Drop_10d7844f.jumps pairsB = true := by
  decide +kernel

/-- `Vec<DeferredBytecodeClaim>`: 40-byte elements, one vector each; the outer buffer by a tail jump. -/
def claims : Shape := ⟨24, 40, [(.r15, 40), (.r14, 32), (.r12, 24), (.rbx, 16)], [], 40, [(0, 8)], some (0, 8, 16)⟩

def claimsB : List Bnd :=
  let R := [(.r12, elemA 40 8), (.r14, selfA), (.rbx, ptrA), (.r15, downA)]
  [⟨6, .pre, 0, [(.rdi, selfA)]⟩, ⟨12, .loop, 0, R⟩, ⟨17, .loop, 1, R⟩, ⟨21, .post, 0, [(.r14, selfA), (.rbx, ptrA)]⟩]

theorem claims_ok :
    allOk claims X86.Code.F.Ptr_drop_glue_62066940.code X86.Code.F.Ptr_drop_glue_62066940.jumps claimsB = true := by
  decide +kernel

/-- `whir::ProverData`: a vector, then a `Vec<Vec<_>>` (24-byte elements). -/
def proverData : Shape :=
  ⟨48, 40, [(.r15, 40), (.r14, 32), (.r12, 24), (.rbx, 16)], [(0, 8)], 24, [(0, 8)], some (24, 32, 40)⟩

def proverDataB : List Bnd :=
  let R := [(.r12, elemA 24 8), (.rbx, selfA), (.r14, ptrA), (.r15, downA)]
  [⟨6, .pre, 0, [(.rdi, selfA)]⟩, ⟨11, .pre, 1, [(.rbx, selfA)]⟩, ⟨17, .loop, 0, R⟩, ⟨22, .loop, 1, R⟩,
    ⟨26, .post, 0, [(.rbx, selfA), (.r14, ptrA)]⟩]

theorem proverData_ok :
    allOk proverData X86.Code.F.Ptr_drop_glue_97d6080b.code X86.Code.F.Ptr_drop_glue_97d6080b.jumps proverDataB = true := by
  decide +kernel

end

end X86.Pilot.DropLoop
