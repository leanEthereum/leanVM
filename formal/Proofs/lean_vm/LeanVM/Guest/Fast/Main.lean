module

public import LeanVM.Guest.Fast.XmssTables
public import LeanVM.Guest.Fast.SphincsTables
public import LeanVM.Guest.Fast.Whir
public import LeanVM.Guest.Fast.Da
public import LeanVM.Guest.B1.Main.Decoders
public import LeanVM.Guest.B1.Main.Aggregate
public import LeanVM.Guest.B1.LeanPcs.Witness
public import LeanVM.Guest.B1.LeanPcs.MergeInterface
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»

/-!
# `main`'s witness, its frames numbered

`decWitV σ rd V piOf` (`B1/Main/SoundV.lean`) assembles `main`'s witness (`decWit`) from its
callees' witnesses, each read off the frame the frame map `V` gives the call by the callee's
index. `decWitN bytecode σ rd Vn cl` (here, importing no soundness proof, so the compiled chain
does not rebuild with them) assembles it from the restated readers (`xmssClaimA`, `xmssSigOfA` off a
`main_loop3` call's frame, the five cells at `spSignerA` and `spSigOfA` off a `main_loop4` call's
frame and its `sp_layer` calls' frames, a raw leanPCS statement's claims and opening proofs off
its `verify_lean_pcs_statement` call's frame (`B1.LeanPcs.leanPcsWitOf`), a merge's claim hashes off its
`merge_lean_pcs_statements` call's frame (`B1.LeanPcs.mergeHashesOf`), `dvWitN`, `kidBytesN`,
`aggHints`), every frame by its function's index, `cl` the
cursor's length. A child's proof is the bytes of what its `verify_sub` frame read (`kidBytesN`:
`DecodeR.decoderBytes` of `vsPiOfN`'s scalars and openings). `decWitN_eq` (`Fast/Decode.lean`): at
`Vn k = V (canonIndex k)` and `cl = cursorLen` it is `decWitV σ rd V (vsBytesOf bytecode)`, the
deployed decoder's.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Node

@[expose] public section

/-- **A child's proof** (`vsBytesOf`), its frames numbered: the bytes of what `verify_sub` read. -/
def kidBytesN (bytecode : List K) (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) :
    Protocol.Compile.Proof :=
  DecodeR.decoderBytes bytecode (vsPiOfN rd σ Vn cl).scalars (vsPiOfN rd σ Vn cl).openings

/-- **`main`'s witness** (`decWitV`), its frames numbered: a raw leanXMSS check's cells and
signature off its `main_loop3` frame through the tables (`xmssClaimA`, `xmssSigOfA`); a raw
leanSPHINCS check's claim the five cells at its `main_loop4` frame's claim pointer (`spSignerA`),
its signature off that frame and its `sp_layer` calls' (`spSigOfA`); a raw leanPCS statement's
claims and opening proofs off its `verify_lean_pcs_statement` call's frame
(`LeanPcs.leanPcsWitOf`); a merge's claim hashes off its `merge_lean_pcs_statements` call's frame
(`LeanPcs.mergeHashesOf`). -/
noncomputable def decWitN (bytecode : List K) (σ : Val) (rd : Reader) (Vn : NFrames)
    (cl : E → E → ℕ) : NodeWitness :=
  decWit σ rd
    (fun args ↦
      let F := Vn (fn_idx% main_loop3) args []
      (xmssClaimA xmssTabs F, xmssSigOfA xmssTabs F))
    (fun args ↦
      let τ := Vn (fn_idx% main_loop4) args []
      (LeanSphincsClaim.ofCells (readCells rd (spSignerA spTabs τ) 5), spSigOfA spTabs τ
        (fun l ↦ Vn (fn_idx% sp_layer) (spLayerArgsA spTabs τ l) (spLayerRetsA spTabs τ l))))
    (fun args ↦ LeanPcs.leanPcsWitOf rd (Vn (fn_idx% «verify_lean_pcs_statement») args []) Vn)
    (fun args ↦ LeanPcs.mergeHashesOf rd (Vn (fn_idx% «merge_lean_pcs_statements») args []))
    (fun args rets ↦ dvWitN (Vn (fn_idx% da_verify) args rets) Vn)
    (fun args ↦ kidBytesN bytecode rd (Vn (fn_idx% verify_sub) args []) Vn cl)
    (fun args ↦ aggHints rd (Vn (fn_idx% aggregate_claims) args []))

end
end LeanVM.Guest.Fast
