/-
  LeanVM.Guest.B1.Sig.PathsCheck.S0

  LeanSPHINCS's walks and first half of the FORS trees: the table of paths checked.
-/

module

public import LeanVM.Guest.B1.Sig.SlotPathsK
public import LeanVM.Guest.Fast.DecoderPcsAt

namespace LeanVM.Guest.B1.Sig

public section

theorem spHead_checked : (spHeadK && spForsK Fast.sphincsPathsAParts 0 (spTrees / 2)) = true := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig
