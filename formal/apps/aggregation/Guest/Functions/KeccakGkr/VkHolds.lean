/-
  Guest.Functions.KeccakGkr.VkHolds

  `verify_keccak`'s core IR computes its meaning on a memory image.
-/

module

public import Guest.Functions.KeccakGkr.VkHoldsOf
public import Guest.Functions.KeccakGkr.Interface
import Guest.Functions.KeccakGkr.LayerHolds

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

/-- **`verify_keccak`**: its core IR computes its meaning on a memory image. -/
theorem verify_keccak_holds {κ : ℕ} (hκ : κ ≤ 32) (hκ' : winTabBits ≤ κ) (L : MemoryImage κ)
    {rd : Reader} (hrd : rd = L.read) : verify_keccak_Spec rd :=
  verify_keccak_holds_of rd (keccak_layer_holds hκ hκ' L hrd)

end
end LeanVM.Guest.Functions.VerifySub
