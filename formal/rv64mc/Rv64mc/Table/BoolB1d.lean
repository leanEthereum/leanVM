/-
  Rv64mc.Table.BoolB1d

  `MainSpecB`'s second contracts of wave 8's track B1d (the bytecode) at the image (`liftProg Gen.fns`), each over
  every `env` with environment facts that do not read the heap's end, with its `within` corollary (`HoldsT.within`),
  what a caller's heap accounting reads:

  * `isValidEncodingB`, `isValidEncodingW`: `is_valid_encoding_of_a_leanisa_program` with no abort under its total
    precondition; it does not allocate (budget `0`).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Bytecode.IsValidEncodingB
import Rv64mc.Gen.Link.Verifier.Bytecode

namespace Rv64mc.Table.BoolB1d

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bytecode

variable (env : Env)

theorem isValidEncodingB :
    IsValidEncodingB.specB env (liftProg fns) Idx.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram
      Needs.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram :=
  IsValidEncodingB.total env _ _ _ Verifier.Bytecode.IsValidEncodingOfALeanisaProgram.tmpl_eq
    Verifier.Bytecode.IsValidEncodingOfALeanisaProgram.wf (needP := Needs.Core.Panicking.PanicBoundsCheck)
    (by decide) (Table.RuntimeT.panicBoundsCheck env)

theorem isValidEncodingW (ws : List Word) :
    HoldsT env (liftProg fns) Idx.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram
      Needs.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram (IsValidEncodingT.PreT env ws)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => IsValidEncodingT.PreT e ws) (B := fun _ _ => 0) (isValidEncodingB env ws)
    (fun hE => isValidEncodingB (env.lowerHeap hE) ws) fun _ _ _ _ _ ⟨⟨_, _, _, _, h, _⟩, _⟩ _ =>
      IsValidEncodingB.preB_lower h

end Rv64mc.Table.BoolB1d

/-- info: 'Rv64mc.Table.BoolB1d.isValidEncodingB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d.isValidEncodingB

/-- info: 'Rv64mc.Table.BoolB1d.isValidEncodingW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d.isValidEncodingW
