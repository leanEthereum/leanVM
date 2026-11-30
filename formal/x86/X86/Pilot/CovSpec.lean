module

public import X86.Pilot.CovOne
public import X86.Pilot.CovTwoExit

/-!
# `coverage::sorted_firsts`: the contract

`spec`: `Pre` to `Post`, by `n`: `CovZero.zeroPath` at `0`, `CovOne.onePath` at `1`, `CovPass.twoToExit` and
`CovPass.twoExit` from `2`.
-/

namespace X86.Pilot.Cov

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code)

@[expose] public section

/-- **`sorted_firsts(claims)`** meets its contract, given `__rust_alloc`, `vec![0usize; n]` and `free`. -/
theorem spec [XHost] [AllocModel] {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label CovEntry.raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hfe : Spec (Labels.label feL) FromElemUsize.Pre FromElemUsize.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) Pre Post := fun m0 hpre =>
  match h : nOf m0 with
  | 0 => CovZero.zeroPath hp hpre h hfe
  | 1 => CovOne.onePath hp hpre h hra hfe hfree
  | _ + 2 => X86.Eventually.bind (CovPass.twoToExit hp hpre (by omega) hra hfe hfree) fun _ ⟨_, hX⟩ =>
    CovPass.twoExit hp hpre hX

end

end X86.Pilot.Cov
