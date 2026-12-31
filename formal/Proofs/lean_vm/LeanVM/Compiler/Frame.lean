/-
  LeanVM.Compiler.Frame

  The layout of a compiled function's frame.
-/

module

/-!
# A frame's layout

A frame is `[retpc, retfp, selffp, args, rets, locals]`: the return pc, the caller's frame pointer, the frame's own
frame pointer, then the arguments, the return cells and the locals. The compiler, its checks and the proofs about the
guest's frames name the cells through this module, which imports nothing.
-/

namespace LeanVM.Compiler

@[expose] public section

/-- A frame cell, as its offset from the frame pointer. -/
abbrev Cell := Nat

/-- The cell of a frame that holds the frame's own frame pointer (`selffp`), after the return pc and the caller's
frame pointer in cells `0` and `1`. A `JUMP` that stays in the frame reloads the frame pointer from it. -/
def selfFp : Cell := 2

/-- The first argument cell of a frame. -/
def argBase : Nat := 3

end
end LeanVM.Compiler
