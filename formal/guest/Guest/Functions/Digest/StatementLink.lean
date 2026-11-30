/-
  Guest.Functions.Digest.StatementLink

  `statement_digest`'s compiled function is linked to its reference function.
-/

module

public import Guest.Functions.Digest.StatementRef
-- Read by the check; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.P27.Core
meta import Guest.Ref.Elab
meta import Guest.Functions.Digest.StatementRef

/-!
# `statement_digest`, linked

`sd_linked` is one kernel evaluation of the link check (`Guest.Ref.Link`) of
`statement_digest` against `sdRef`, given the map `sdMap`, which this module computes when it is
elaborated (`sd_map%`, the inference `infer`'s walk). Unverified: a wrong entry can only make the
check fail.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for SdName

/-- `sd_map%`: the map of `statement_digest`'s core function and `sdRef`, as a literal. -/
syntax (name := sdMapStx) "sd_map%" : term

open Lean Elab Term in
def elabSdMap : TermElab := fun _ _ => do
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn ``Fn.«statement_digest».core) sdRef)

end

attribute [local term_elab sdMapStx] elabSdMap

@[expose] public section

/-- `statement_digest`'s map, computed at elaboration. -/
noncomputable def sdMap : Map SdName := sd_map%

/-- **`statement_digest`'s core function is linked to `sdRef`.** -/
theorem sd_linked : sdMap.check Fn.«statement_digest».core sdRef = true := by decide +kernel

end
end LeanVM.Guest.Functions.Digest
