/-
  LeanVM.Guest.Compiled.Cpl.RunVals

  The values of the frame runs among a body's atoms.
-/

module

public import LeanVM.Core

/-!
# The values of frame runs

`runVals` lists the values of the frame runs (`frameAddr`) among atoms.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Core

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
