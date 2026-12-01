/-
  Rv64mc.Spec.Layout.BuildLayoutR

  `build_layout`'s contract with its result's slot in the caller's frame (`specR`). `Post` states the bytecode's
  blocks after the call (`BuiltLayoutAt`'s bytecode, `Walk.BytecodeAt`, in the heap), and the slot's writes at the
  end (steps 485 to 499) are kept apart from them only from the bytecode's header (`Apart`); `Pre` asks the slot
  `Owned`, which admits it over the blocks. A slot in the caller's frame is apart from the heap. The one site
  (`walk` step 79) passes `sp + 0x2c0`.

  ## Main definitions

  * `PreR`, `specR`
-/

import Rv64mc.Spec.Layout.BuildLayout

namespace Rv64mc.Spec.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript

def PreR (env : Env) (bc : Model.BytecodeRust) (rows : List (BitVec 64)) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  Pre env bc rows regs m ∧ InFrame (regs .x2) (regs .x10) Layouts.Layout.byteSize

/-- **`build_layout`'s contract, its slot in the caller's frame.** -/
def specR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc rows, Holds env p i need (PreR env bc rows) (Post env bc rows) Out

end Rv64mc.Spec.Layout.BuildLayout
