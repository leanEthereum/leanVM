/-
  Guest.Count.VsWordsOs

  `verify_sub`'s callees' words with `open_stacked`'s at the deployed frame sizes
  (`VsWordsOs BytecodeLevel.fs`): `vsWords`, `open_stacked`'s arms' callees from the words certificates
  (`Count/VsOsAll`) and `level_queries`' closed bound (`Count/VsOsLq`).
-/

module

public import Guest.Count.VsWords
public import Guest.Count.VsOsAll
public import Guest.Count.VsOsLq
public import Guest.Functions.VerifySub.BoundsB

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section


/-- Every deployed frame is below `2^32`. -/
theorem fs_lt (f : FnId) : BytecodeLevel.fs f < 2 ^ 32 :=
  lt_of_lt_of_le (BytecodeLevel.fs_lt f) (by norm_num)

/-- **`verify_sub`'s callees' words with `open_stacked`'s, at `BytecodeLevel.fs`.** -/
noncomputable def vsWordsOs : Functions.VerifySub.VsWordsOs BytecodeLevel.fs where
  toVsWords := vsWords
  Bnd := wSBos
  hleaf := osLeafBounds
  hlq := osLqBounds
  hfs := fs_lt
  htl := BytecodeLevel.fs_tailKey_le

end
end LeanVM.Guest.Count
