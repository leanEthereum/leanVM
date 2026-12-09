/-
  LeanVM.Guest.B1.Sig.PathsCheck.S1

  LeanSPHINCS's second half of the FORS trees, top siblings and a layer's nodes: the table of paths checked.
-/

module

public import LeanVM.Guest.B1.Sig.SlotPathsK
public import LeanVM.Guest.Fast.DecoderPcsAt

namespace LeanVM.Guest.B1.Sig

public section

theorem spRest_checked : (spForsK Fast.sphincsPathsAParts (0 + spTrees / 2) (spTrees - spTrees / 2) && spRestK Fast.sphincsPathsAParts) = true := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig
