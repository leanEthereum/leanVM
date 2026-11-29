module

public import Aggregation.Guest.Fast.Xmss
public import Aggregation.Guest.Fast.Sphincs
public import Aggregation.Guest.Fast.Whir
public import Aggregation.Guest.Fast.Da
public import Aggregation.Guest.B1.Main.Interface
public import Aggregation.Guest.B1.Main.Aggregate
import Aggregation.Guest.ValRef
import Aggregation.Guest.Data.ValNames.«main»

/-!
# `main`'s witness, its frames numbered

`decWitV σ rd V piOf` (`B1/Main/SoundV.lean`) assembles `main`'s witness (`decWit`) from its
callees' witnesses, each read off the frame the frame map `V` gives the call by the callee's index.
`decWitN σ rd Vn cl` (here, importing no soundness proof, so the compiled chain does not rebuild
with them) assembles it from the restated readers (`xmssSigOfN`, `sphincsSigOfN` (its
three `sp_wots` frames by the frame map too), `dvWitN`, `vsPiOfN`, `aggHints`), every frame by its
function's index, `cl` the
cursor's length; `decWitN_eq` (`Fast/Decode.lean`): at `Vn k = V (canonIndex k)` and `cl = cursorLen` it is
`decWitV σ rd V vsPiOf`, the deployed decoder's witness. `ReaderTabs`, `readerTabs`: the tables
of the readers off arrays, built once.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Node

@[expose] public section

/-- **`main`'s witness** (`decWitV`), its frames numbered. -/
noncomputable def decWitN (σ : Val) (rd : Reader) (Vn : NFrames) (cl : E → E → ℕ) : NodeWitness :=
  decWit σ rd (fun args ↦ xmssSigOfN (Vn (fn_idx% main_loop2) args []))
    (fun p ↦ sphincsSigOfN (Vn (fn_idx% verify_sig_lean_sphincs) [p, σ (.n (val% «main» "byte_bits"))] []) Vn)
    (fun args rets ↦ dvWitN (Vn (fn_idx% da_verify) args rets) Vn)
    (fun args ↦ vsPiOfN rd (Vn (fn_idx% verify_sub) args []) Vn cl)
    (fun args ↦ aggHints rd (Vn (fn_idx% aggregate_claims) args []))

/-- **The readers' tables, as arrays**, built once per decoding and passed to the readers off
arrays (`xmssSigOfA`, `sphincsSigOfA`, `vsPiOfA`). -/
structure ReaderTabs where
  xmss : XmssTabs
  sphincs : SpTabs
  whir : WhirTabs

/-- **The readers' tables**, built from the literals. -/
def readerTabs : ReaderTabs := ⟨xmssTabs, spTabs, whirTabs⟩

end
end LeanVM.Guest.Fast
