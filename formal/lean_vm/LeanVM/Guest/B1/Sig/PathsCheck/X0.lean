/-
  LeanVM.Guest.B1.Sig.PathsCheck.X0

  LeanXMSS's walk, randomizer and nodes: the table of paths checked.
-/

module

public import LeanVM.Guest.B1.Sig.SlotPathsK
public import LeanVM.Guest.Fast.DecoderPcsAt

namespace LeanVM.Guest.B1.Sig

public section

theorem xHead_checked : (xHeadK Fast.xmssPathsAParts && xSibsK Fast.xmssPathsAParts 0 32) = true := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig
