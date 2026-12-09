module

public import LeanVM.Guest.Fast.XmssTables
public import LeanVM.Guest.Fast.SphincsTables
public import LeanVM.Guest.Fast.Whir
public import LeanVM.Guest.Fast.Da
public import LeanVM.Guest.B1.Main.Decoders
public import LeanVM.Guest.B1.Main.Aggregate
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»

/-!
# `main`'s witness, its frames numbered

`decWitV xvals wSOf σ rd V piOf` (`B1/Main/SoundV.lean`) assembles `main`'s witness (`decWit`)
from its callees' witnesses, each read off the frame the frame map `V` gives the call by the
callee's index. `decWitN bytecode xv sv σ rd Vn cl` (here, importing no soundness proof, so the
compiled chain does not rebuild with them) assembles it from the restated readers (`xCsA`,
`xmssSigOfA` at the hinted values `xv` gives a `main_loop2` call, `spCsA`, `sphincsSigOfA` at those
`sv` gives a `main_loop3` call, `dvWitN`, `kidBytesN`, `aggHints`), every frame by its function's
index, `cl` the cursor's length; `xvN`, `svN`: the hinted values off the rows at the numbered
frames' pointers. A child's proof is the bytes of what its `verify_sub` frame read
(`kidBytesN`: `DecodeR.decoderBytes` of `vsPiOfN`'s scalars and openings). `decWitN_eq`
(`Fast/Decode.lean`): at `xv = xvals rd V`, `sv = svals rd V`, `Vn k = V (canonIndex k)` and
`cl = cursorLen` it is `decWitV xvals svals σ rd V (vsBytesOf bytecode)`, the deployed decoder's.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Node

@[expose] public section

/-- **A child's proof** (`vsBytesOf`), its frames numbered: the bytes of what `verify_sub` read. -/
def kidBytesN (bytecode : List K) (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) :
    Protocol.Compile.Proof :=
  DecodeR.decoderBytes bytecode (vsPiOfN rd σ Vn cl).scalars (vsPiOfN rd σ Vn cl).openings

/-- **leanXMSS's hinted values at a `main_loop2` call** on `args` (`End.xvalsOf`), its frames
`Vn` and their pointers `fpn` numbered: the rows `R` at the call's frame (`xValsA`). -/
def xvN (pcs : Array ℕ) (R : KeccakRows) (fpn : ℕ → List E → List E → K) (Vn : NFrames) :
    List E → Sig.XSlot → List UInt8 :=
  fun args ↦ xValsA xmssTabs pcs R (fpn (fn_idx% main_loop2) args []) (Vn (fn_idx% main_loop2) args [])

/-- **leanSPHINCS's hinted values at a `main_loop3` call** on `args` (`End.svalsOf`), its frames
`Vn` and their pointers `fpn` numbered: the rows `R` at its frame and at its `sp_layer` calls'
(`spValsA`). -/
def svN (pcs : Array ℕ) (R : KeccakRows) (fpn : ℕ → List E → List E → K) (Vn : NFrames) :
    List E → Sig.SpSlot → List UInt8 :=
  fun args ↦
    let σ := Vn (fn_idx% main_loop3) args []
    spValsA spTabs pcs R (fpn (fn_idx% main_loop3) args [])
      (fun l ↦ fpn (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l)) σ
      (fun l ↦ Vn (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l))

/-- **`main`'s witness** (`decWitV`), its frames numbered: a raw leanXMSS check's cells and
signature off its `main_loop2` frame through the tables (`xCsA`, `xmssSigOfA`), at the hinted
values `xv` gives its arguments; a raw leanSPHINCS check's off its `main_loop3` frame (`spCsA`,
`sphincsSigOfA`), at those `sv` gives. -/
noncomputable def decWitN (bytecode : List K) (xv : List E → Sig.XSlot → List UInt8)
    (sv : List E → Sig.SpSlot → List UInt8) (σ : Val) (rd : Reader) (Vn : NFrames)
    (cl : E → E → ℕ) : NodeWitness :=
  decWit σ rd
    (fun args ↦ (xCsA xmssTabs (Vn (fn_idx% main_loop2) args []),
      xmssSigOfA xmssTabs (Vn (fn_idx% main_loop2) args []) (xv args)))
    (fun args ↦ (spCsA spTabs (Vn (fn_idx% main_loop3) args []),
      sphincsSigOfA spTabs (Vn (fn_idx% main_loop3) args []) (sv args)))
    (fun args rets ↦ dvWitN (Vn (fn_idx% da_verify) args rets) Vn)
    (fun args ↦ kidBytesN bytecode rd (Vn (fn_idx% verify_sub) args []) Vn cl)
    (fun args ↦ aggHints rd (Vn (fn_idx% aggregate_claims) args []))

end
end LeanVM.Guest.Fast
