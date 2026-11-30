module

public import X86.Cfg.EndStatement

/-!
# The program's labels below `2^32`, from the end statement's arguments

`X86.End.Args.labelsLow` puts every label of the program below `2^32`: `label_lt32` for a label the program holds at an
index, `label_lt32_of_placed` for the head label of a placed block (a function's symbol, a pool task's entry).
-/

namespace X86.End

@[expose] public section

variable [Host] [AllocModel] {T : Target} {S : Nat} {m : MachineData}

/-- **A label of the program is below `2^32`.** -/
theorem Args.label_lt32 (h : Args T S m) {l : Label} {k : Nat} (hk : Host.prog[k]? = some (.label l)) :
    (Labels.label l).toBitVec.toNat < 2 ^ 32 :=
  h.labelsLow l k hk

/-- **The head label of a placed block is below `2^32`.** -/
theorem Args.label_lt32_of_placed (h : Args T S m) {F : List Directive} {k : Nat} {l : Label} (hp : Placed F k)
    (h0 : F[0]? = some (.label l)) : (Labels.label l).toBitVec.toNat < 2 ^ 32 :=
  h.label_lt32 (k := k + 0) (hp.1.getElem? h0)

end

end X86.End
