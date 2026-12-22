/-
  LeanVM.Guest.Compiled.Cpl.Static

  The values of a function's frame runs, and the values a path of its body returns.
-/

module

public import LeanVM.Compiler.Piece
public import LeanVM.Compiler.Sound.Assembled
public import LeanVM.Compiler.Complete.Spec
public import LeanVM.Guest.Memory.LiftPure
public import LeanVM.Core.Memory.Fresh
public import LeanVM.Core.Memory.Alloc

/-!
# The values of frame runs and of returns

`runVals` lists the values of the frame runs among atoms. The values a path of a body returns are those of one of its
`return`s (`walk_ret`).
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- The values of the frame runs among the atoms. -/
def runVals : List Atom → List V
  | [] => []
  | .frameAddr _ rs :: as => rs ++ runVals as
  | _ :: as => runVals as

theorem mem_runVals : ∀ {as : List Atom} {p : V} {rs : List V} {v : V}, Atom.frameAddr p rs ∈ as →
    v ∈ rs → v ∈ runVals as
  | [], _, _, _, h, _ => absurd h List.not_mem_nil
  | a :: as, p, rs, v, h, hv => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [runVals, hv]
    · have := mem_runVals h hv
      cases a <;> simp [runVals, this]

end
end LeanVM.Guest.Compiled.Cpl
