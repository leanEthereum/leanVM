module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

namespace Elf.NativeExperiment

open Lean Elab Command

public meta section

private def isNativeDecision (name : Name) : Bool :=
  match name with
  | .str (.str (.str _ "_native") "native_decide") suffix =>
    match suffix.splitOn "_" with
    | "ax" :: i :: rest => (i :: rest).all fun n => n.toNat?.isSome
    | _ => false
  | _ => false

/-- Check the draft's axiom footprint. Imported private axioms are visible by name only. -/
elab "#guard_native_experiment_axioms " decl:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  for ax in ← collectAxioms name do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax || isNativeDecision ax do
      throwErrorAt decl "{name} depends on an unexpected assumption: {ax}"

end

end Elf.NativeExperiment
