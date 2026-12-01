module

public import X86.Pilot.GrowNNProgram
public import X86.Std.VecPush

/-!
# Std demo: `Vec::grow_one` in the program, as the vector's contract

Two copies' program theorems (`GrowNN.growOne`, 24-byte items; `GrowNN.growOne_2`, 48-byte items) read through
`growOne_vec`: no re-proof, the caller states its vector and its stack range (`GrowSite`) and gets `Grown`.
-/

namespace X86.RustStd

open X86 X86.Pilot

@[expose] public section

/-- `Vec<T>::grow_one` for 24-byte `T` (three words). -/
theorem growOne_vec24 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {v W : BitVec 64}
    {N : Nat} : Spec (Host.addrOf X86.Code.F.Grow_one_62a63721.offset) (GrowSite 8 24 v W N) (Grown 8 24 3 v) :=
  growOne_vec (GrowNN.growOne h hlibc) (by decide) rfl (by decide)

/-- `Vec<T>::grow_one` for 48-byte `T` (six words). -/
theorem growOne_vec48 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {v W : BitVec 64}
    {N : Nat} : Spec (Host.addrOf X86.Code.F.Grow_one_8ca521be.offset) (GrowSite 8 48 v W N) (Grown 8 48 6 v) :=
  growOne_vec (GrowNN.growOne_2 h hlibc) (by decide) rfl (by decide)

end

end X86.RustStd
