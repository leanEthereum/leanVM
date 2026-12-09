/-
  LeanVM.Guest.B1.Sig.PathsCheck.S2

  LeanSPHINCS's first half of a layer's chains: the table of paths checked.
-/

module

public import LeanVM.Guest.B1.Sig.SlotPathsK
public import LeanVM.Guest.Fast.DecoderPcsAt

namespace LeanVM.Guest.B1.Sig

public section

theorem spChains0_checked : spChainsK Fast.sphincsPathsAParts 0 36 = true := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig
