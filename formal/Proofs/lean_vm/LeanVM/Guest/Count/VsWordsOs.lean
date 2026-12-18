/-
  LeanVM.Guest.Count.VsWordsOs

  `verify_sub`'s callees' words with `open_stacked`'s at the deployed frame sizes
  (`VsWordsOs Deployed.fs`): `vsWords`, `open_stacked`'s arms' callees from the words certificates
  (`Count/VsOsAll`) and `level_queries`' closed bound (`Count/VsOsLq`).
-/

module

public import LeanVM.Guest.Count.VsWords
public import LeanVM.Guest.Count.VsOsAll
public import LeanVM.Guest.Count.VsOsLq
public import LeanVM.Guest.B1.VerifySub.BoundsB

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section


/-- Every deployed frame is below `2^32`. -/
theorem fs_lt (f : FnId) : Deployed.fs f < 2 ^ 32 :=
  lt_of_lt_of_le (Deployed.fs_lt f) (by norm_num)

/-- **`verify_sub`'s callees' words with `open_stacked`'s, at `Deployed.fs`.** -/
noncomputable def vsWordsOs : B1.VerifySub.VsWordsOs Deployed.fs where
  toVsWords := vsWords
  Bnd := wSBos
  hleaf := osLeafBounds
  hlq := osLqBounds
  hfs := fs_lt
  htl := Deployed.fs_tailKey_le

end
end LeanVM.Guest.Count
