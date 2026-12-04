/-
  Guest.Functions.KeccakGkr.LayerBody264

  `keccak_layer__L1`'s body is the template `layerT 1`, by kernel evaluation.
-/

module

public import Guest.Functions.KeccakGkr.LayerT
import Guest.KernelLit

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Guest.Core LeanVM.Guest.Functions

@[expose] public section

open LeanVM.Guest.KernelLit in
kernel_rfl layer_body264 : (fn% «keccak_layer__L1»).body = layerT 1

end
end LeanVM.Guest.Functions.VerifySub
