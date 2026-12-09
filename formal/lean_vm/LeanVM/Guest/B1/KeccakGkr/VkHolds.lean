/-
  LeanVM.Guest.B1.KeccakGkr.VkHolds

  `verify_keccak`'s core IR computes its meaning on a memory image.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkHoldsOf
public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.KeccakGkr.LayerHolds

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1

@[expose] public section

/-- **`verify_keccak`**: its core IR computes its meaning on a memory image. -/
theorem verify_keccak_holds {κ : ℕ} (hκ : κ ≤ 32) (hκ' : winTabBits ≤ κ) (L : MemoryImage κ)
    {rd : Reader} (hrd : rd.read = L.read) : verify_keccak_Spec rd :=
  verify_keccak_holds_of rd (keccak_layer_holds hκ hκ' L hrd)

end
end LeanVM.Guest.B1.VerifySub
