module

public import X86.Auto.HintSpec
public import X86.Pilot.ImageFacts

/-!
# `isa::bytes::Reader::hint` in the program

`Hint_ff2c07b7`: `Auto.Hint.specPure` at its address (the arms that read nothing more: every tag but 4, 6, 7, 15), and
the jump table `Auto.Hint.Pre.jt` asks for from the loaded image (`hintTables`).
-/

namespace X86.Pilot.ImageFacts

open X86 X86.Code X86.Auto.Hint

@[expose] public section

variable [XHostV] {m : MachineData}

/-- **`hint`'s jump table**: its sixteen labels, in order. -/
theorem hintTables (h : ImageLoaded m) :
    ∀ t < 16, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) =
      (Labels.label (X86.Auto.JumpHintDemo.tgts.getD t "")).toBitVec := by
  intro t ht
  have hd := Loaded.dirsAt h (l := X86.Auto.JumpHintDemo.jtL)
    (ds := .label X86.Auto.JumpHintDemo.jtL :: X86.Auto.JumpHintDemo.tgts.map fun l => .word 8 (.label l))
    (by decide +kernel)
  have := DirsAt.words (ls := X86.Auto.JumpHintDemo.tgts) hd t (by simpa [X86.Auto.JumpHintDemo.tgts] using ht)
  have e : X86.Auto.JumpHintDemo.tgts.getD t "" =
      X86.Auto.JumpHintDemo.tgts[t]'(by simpa [X86.Auto.JumpHintDemo.tgts] using ht) := by
    simp [List.getD_eq_getElem?_getD, X86.Auto.JumpHintDemo.tgts, ht]
  rw [e]
  exact this

end

end X86.Pilot.ImageFacts

namespace X86.Pilot

@[expose] public section

/-- `isa::bytes::Reader::hint` for the records whose tag reads nothing more: `RecOk` of the model's hint, or `None`. -/
theorem autoHintPure [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hint_ff2c07b7.offset) (fun m => X86.Auto.Hint.Pre m ∧ X86.Auto.Hint.Pure m)
      X86.Auto.Hint.Post :=
  X86.Auto.Hint.specPure (X86.Code.F.Hint_ff2c07b7.placed h)

end

end X86.Pilot
