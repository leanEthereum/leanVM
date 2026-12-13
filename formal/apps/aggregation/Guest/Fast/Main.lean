module

public import Guest.Fast.XmssTables
public import Guest.Fast.SphincsTables
public import Guest.Fast.Whir
public import Guest.Fast.Da
public import Guest.Functions.Main.Decoders
public import Guest.Functions.Main.Aggregate
import Guest.ValRef
import Guest.Data.ValNames.«main»

/-!
# `main`'s witness, its frames numbered

`decWitV σ rd V piOf` (`Functions/Main/SoundV.lean`) assembles `main`'s witness (`decWit`) from its
callees' witnesses, each read off the frame the frame map `V` gives the call by the callee's
index. `decWitN bytecode σ rd Vn cl` (here, importing no soundness proof, so the compiled chain
does not rebuild with them) assembles it from the restated readers (`xCsA`, `xmssSigOfA` off a
`main_loop2` call's frame, `spCsA`, `spSigOfA` off a `main_loop3` call's frame and its `sp_layer`
calls' frames, `dvWitN`, `kidBytesN`, `aggHints`), every frame by its function's index, `cl` the
cursor's length. A child's proof is the bytes of what its `verify_sub` frame read (`kidBytesN`:
`DecodeR.decoderBytes` of `vsPiOfN`'s scalars and openings). `decWitN_eq` (`Fast/Decode.lean`): at
`Vn k = V (canonIndex k)` and `cl = cursorLen` it is `decWitV σ rd V (vsBytesOf bytecode)`, the
deployed decoder's.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Node LeanVM.Parameters Common.Parameters LeanVM.Guest.Core LeanVM.Guest.Functions LeanVM.Guest.Functions.Main
  LeanVM.Node Common.Parameters

@[expose] public section

/-- **A child's proof** (`vsBytesOf`), its frames numbered: the bytes of what `verify_sub` read. -/
def kidBytesN (bytecode : List K) (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) :
    Iop.Proof :=
  DecodeR.decoderBytes bytecode (vsPiOfN rd σ Vn cl).scalars (vsPiOfN rd σ Vn cl).openings

/-- **`main`'s witness** (`decWitV`), its frames numbered: a raw leanXMSS check's cells and
signature off its `main_loop2` frame through the tables (`xCsA`, `xmssSigOfA`); a raw leanSPHINCS
check's off its `main_loop3` frame and its `sp_layer` calls' frames (`spCsA`, `spSigOfA`). -/
noncomputable def decWitN (bytecode : List K) (σ : Val) (rd : Reader) (Vn : NFrames)
    (cl : E → E → ℕ) : NodeWitness :=
  decWit σ rd
    (fun args ↦ (xCsA xmssTabs (Vn (fn_idx% main_loop2) args []),
      xmssSigOfA xmssTabs (Vn (fn_idx% main_loop2) args [])))
    (fun args ↦
      let τ := Vn (fn_idx% main_loop3) args []
      (spCsA spTabs τ, spSigOfA spTabs τ
        (fun l ↦ Vn (fn_idx% sp_layer) (spLayerArgsA spTabs τ l) (spLayerRetsA spTabs τ l))))
    (fun args rets ↦ dvWitN (Vn (fn_idx% da_verify) args rets) Vn)
    (fun args ↦ kidBytesN bytecode rd (Vn (fn_idx% verify_sub) args []) Vn cl)
    (fun args ↦ aggHints rd (Vn (fn_idx% aggregate_claims) args []))

end
end LeanVM.Guest.Fast
