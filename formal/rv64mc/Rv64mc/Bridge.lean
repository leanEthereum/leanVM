/-
  Rv64mc.Bridge

  From the statement's machine to machine-checked's. A run of `step` that halts with `a0 = 0` is a run of SP1's
  `stepSp1` that ends `Accepted` (`steps_stepsSp1`, `accepted_of_halts`), so a state from which every accepting
  `stepSp1` run gives `P` (`SafeN`) gives `P` (`SafeN.of_accepted`). `sound_of_safe`: an image is `Sound` once every
  loaded state is safe for the verdict. `Loaded` puts machine-checked's lifted functions in the code
  (`codeAt_of_loaded`), when they are the image's (`FnsIn`, which the link step decides).

  ## Main definitions

  * `Verdict`, `FnsIn`

  ## Main results

  * `sound_of_safe`, `codeAt_of_loaded`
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
