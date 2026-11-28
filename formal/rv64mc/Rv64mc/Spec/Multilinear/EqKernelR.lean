/-
  Rv64mc.Spec.Multilinear.EqKernelR

  `eq_kernel`'s contract with its result's slot in the caller's frame (`specR`). The template builds its result in
  place: `vec![ONE; 1 << n]` is `from_elem` with `a0` the slot (steps 16, 21), which writes the 24-byte header there
  (read back at step 22), and the point is read only afterwards (steps 43, 44, through the saved `a1`). The first
  `Pre` asks the slot `Owned` (below `NEXT`, or at or above the stack pointer) and the point `Live`, which admits a
  slot over the point's buffer: then the first element is overwritten before it is read and `Post` fails. The slot
  in the caller's frame (`InFrame`) is apart from the point, which is in the heap; all eleven sites pass a slot of
  the caller's frame (`verify_bus_balance` 324, `Bytecode::evaluate` 27 and 32, `keccak::open` 78 and 85,
  `verify_keccak` 113, 167 and 237, `verify_layer` 55, 251 and 256) and a point in the heap.

  ## Main definitions

  * `PreR`, `specR`
-/

import Rv64mc.Spec.Multilinear.EqKernel

namespace Rv64mc.Spec.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

def PreR (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Pre env pt regs m ∧ Spec.Transcript.InFrame (regs .x2) (regs .x10) Layouts.Vec.byteSize

/-- **`eq_kernel`'s contract, its slot in the caller's frame.** -/
def specR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, Holds env p i need (PreR env pt) (Post env pt) (Whir.SretOut Layouts.Vec.byteSize)

end Rv64mc.Spec.Multilinear.EqKernel
