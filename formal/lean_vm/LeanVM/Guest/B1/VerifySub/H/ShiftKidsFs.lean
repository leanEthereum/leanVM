/-
  LeanVM.Guest.B1.VerifySub.H.ShiftKidsFs

  `verify_shift` on every honest child at the deployed frame sizes (`vshKidExact_fs`).
-/

module

public import LeanVM.Guest.B1.VerifySub.H.ShiftKids
public import LeanVM.Guest.Count.VsWordsOs

/-!
# `verify_shift` on every honest child, deployed

`vshKidExact_fs`: `VshKidExact` at `B2C.fs` and `Count.vsWordsOs`, whose `Bsh` is the `3069`
words of `verify_shift_completeAtBE`.
-/

namespace LeanVM.Guest.B1.VerifySub

@[expose] public section

/-- **`verify_shift` on every honest child within `Count.vsWordsOs.Bsh` words at `B2C.fs`, exact at
every node.** -/
theorem vshKidExact_fs : VshKidExact LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 LeanVM.Guest.Count.vsWordsOs :=
  vshKidExact_of _ (verify_shift_completeAtBE 16)

end
end LeanVM.Guest.B1.VerifySub
