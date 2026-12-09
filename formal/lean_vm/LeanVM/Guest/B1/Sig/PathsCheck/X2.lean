/-
  LeanVM.Guest.B1.Sig.PathsCheck.X2

  LeanXMSS's second half of the chains: the table of paths checked.
-/

module

public import LeanVM.Guest.B1.Sig.SlotPathsK
public import LeanVM.Guest.Fast.DecoderPcsAt

namespace LeanVM.Guest.B1.Sig

public section

theorem xChains1_checked : xChainsK Fast.xmssPathsAParts 36 36 = true := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig
