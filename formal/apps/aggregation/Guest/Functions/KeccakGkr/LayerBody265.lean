/-
  Guest.Functions.KeccakGkr.LayerBody265

  `keccak_layer__L0`'s body is the template `layerT 0`, by kernel evaluation.
-/

module

public import Guest.Functions.KeccakGkr.LayerT
import Guest.KernelLit

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Guest.Core LeanVM.Guest.Functions

@[expose] public section

open LeanVM.Guest.KernelLit in
kernel_rfl layer_body265 : (fn% «keccak_layer__L0»).body = layerT 0

end
end LeanVM.Guest.Functions.VerifySub
