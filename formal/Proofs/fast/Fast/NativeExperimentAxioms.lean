module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

namespace Fast.NativeExperiment

open Lean Elab Command

public meta section

private def isNativeDecision (name : Name) : Bool :=
  match name with
  | .str (.str (.str _ "_native") "native_decide") suffix =>
    match suffix.splitOn "_" with
    | "ax" :: i :: rest => (i :: rest).all fun n => n.toNat?.isSome
    | _ => false
  | _ => false

/-- Keep the existing message pins for all assumptions other than Lean's native decision axioms.
The external footprint checker also checks the types of those private declarations. -/
elab "#print_experiment_axioms " decl:ident : command => do
  let names ← liftCoreM <| realizeGlobalConstWithInfos decl
  for name in names do
    let axioms := (← collectAxioms name).filter (!isNativeDecision ·)
    if axioms.isEmpty then
      logInfo m!"'{name}' does not depend on any axioms"
    else
      logInfo m!"'{name}' depends on axioms: {axioms.qsort Name.lt |>.map MessageData.ofConstName |>.toList}"

end

end Fast.NativeExperiment
