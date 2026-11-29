/-
  Aggregation.Guest.Fast.Assemble

  The guest's assembly (`assembleArray`) compiled with `gpowFast`. Speed only:
  `Aggregation.Guest.Bytecode` imports it privately, so that `guestArray` is computed with it, and no
  proof reads it.
-/

module

public import Aggregation.Guest.Code
public import Isa.Parameters.GPow

/-!
# The guest's assembly, compiled with fast powers of `g`

`OffsetInstruction.toLeanIsaInstruction` (`Isa.Statement.LeanIsa`) gives every frame offset as
`addressOfIndex o = g ^ o`, compiled with bit-vector products (`Isa.Parameters.GPow`), and
executables that import `Aggregation.Guest.Bytecode` compute `guestArray`, all `2^19` instructions,
when they start. `toLeanIsaInstructionFast` and `assembleArrayFast` are the definitions restated
with `gpowFast`, each compiling the original by `@[csimp]` where this module is visible.
-/

@[expose] public section

namespace LeanVM.Guest.Fast.Assemble

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Fast

/-- `OffsetInstruction.toLeanIsaInstruction`, its powers of `g` by `gpowFast`. -/
def toLeanIsaInstructionFast : OffsetInstruction → LeanIsaInstruction
  | .xor a b c => .xor (gpowFast a) (gpowFast b) (gpowFast c)
  | .mul a b c => .mulNative (gpowFast a) (gpowFast b) (gpowFast c)
  | .set o k0 k1 => .setConstant (gpowFast o) (OffsetInstruction.immediateWord k0 k1)
  | .deref o1 o2 o3 mode => .deref (gpowFast o1) (gpowFast o2) (gpowFast o3) mode
  | .jump oc od of => .jump (gpowFast oc) (gpowFast od) (gpowFast of)
  | .keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd outCells =>
      .keccak ![gpowFast m0, gpowFast m1, gpowFast m2, gpowFast m3]
          (gpowFast tail) (gpowFast b8) (gpowFast cap) (gpowFast out)
        inOdd outOdd outCells

/-- `OffsetInstruction.toLeanIsaInstruction` compiles as `toLeanIsaInstructionFast`. -/
@[csimp] theorem toLeanIsaInstruction_eq :
    @OffsetInstruction.toLeanIsaInstruction = @toLeanIsaInstructionFast := by
  funext i
  cases i <;> simp only [OffsetInstruction.toLeanIsaInstruction, toLeanIsaInstructionFast,
    gpowFast_eq]

/-- `assembleArray`, compiled where `toLeanIsaInstruction_eq` is visible. -/
def assembleArrayFast (fns : List CompiledFunction) (logSize : ℕ) (h : logSize ≤ maxLogBytecode) :
    LeanIsaProgram :=
  let code : Array LeanIsaInstruction := Array.ofFn fun i : Fin (2 ^ logSize) ↦ (instructionAtPc fns
      i).toLeanIsaInstruction
  ⟨logSize, h, fun i ↦ code[i.val]'(by simp [code])⟩

/-- `assembleArray` compiles as `assembleArrayFast`. -/
@[csimp] theorem assembleArray_eq_fast : @assembleArray = @assembleArrayFast := rfl

end LeanVM.Guest.Fast.Assemble
