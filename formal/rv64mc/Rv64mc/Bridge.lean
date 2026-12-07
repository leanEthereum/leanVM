/-
  Rv64mc.Bridge

  What an accepting run shows of its input (`Verdict`: the words decode to a proof the verifier accepts), and
  machine-checked's lifted functions in a loaded image's code (`codeAt_of_loaded`), when they are the image's
  (`FnsIn`, which `Final/ImageChecks.lean` decides).

  ## Main definitions

  * `Verdict`, `FnsIn`

  ## Main results

  * `codeAt_of_loaded`
-/

import Rv64mc.StepMeet
import MachineChecked.RiscV.Lift.Contract

namespace Rv64mc

open RiscvZkvm.Rv64 MachineChecked.RiscV MachineChecked.RiscV.Lift MachineChecked.RiscV.Sym LeanVM.Parameters
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- What an accepting run must show of the input `words`: they decode to a proof the verifier accepts. -/
def Verdict (words : List Word) : Prop :=
  ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
    verify bytecode publicInput proof = true

/-- machine-checked's functions `fns` are the image's: each instruction at its address in the image's code. -/
def FnsIn (img : Image) (fns : List Fn) : Prop :=
  ∀ f ∈ fns, ∀ i (h : i < f.prog.length), img.codeAt (f.base + BitVec.ofNat 64 (4 * i)) = some f.prog[i]

/-- A loaded image holds machine-checked's functions, when they are its own. -/
theorem codeAt_of_loaded {img : Image} {fns : List Fn} {words : List Word} {s : MachineState} (hfns : FnsIn img fns)
    (hl : Loaded img words s) : ∀ f ∈ fns, CodeAt f.base (f.prog.map some) s := by
  intro f hf i hi
  rw [hl.2.1]
  simp only [List.length_map] at hi
  rw [hfns f hf i hi]
  simp [hi]

end Rv64mc
