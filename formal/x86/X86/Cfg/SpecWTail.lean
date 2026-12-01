module

public import X86.Cfg.SpecWKit
public import X86.Sym.Jump

/-!
# A tail jump, every step's writes confined

`label_okW`, `jmp_okW`: a label and a direct jump write nothing. `SpecW.of_tail`: a function that is a tail jump has
its target's confined contract.
-/

namespace X86.Sym

@[expose] public section

variable [XHostV]

/-- **A label falls through**, writing nothing. -/
theorem label_okW {k : Nat} {l : Label} {p : Program} (hdp : ((.label l : Directive) :: p).IsInfixAt Host.prog k)
    (m : MachineData) {W : BitVec 64 → Prop} :
    Eventually (wstep W) (fun st => st = ⟨m, Host.addrOf (k + 1)⟩) ⟨m, Host.addrOf k⟩ := by
  refine .done _ (congrArg _ ?_)
  rw [Host.addrOf_succ hdp.cons.1]
  show Host.addrOf k = Host.addrOf k + Int64.ofNat 0
  simp

/-- **A direct jump goes to its label**, writing nothing. -/
theorem jmp_okW {k : Nat} {l : Label} {p : Program} (hdp : (jmpD l :: p).IsInfixAt Host.prog k) (m : MachineData)
    {W : BitVec 64 → Prop} :
    Eventually (wstep W) (fun st => st = ⟨m, Labels.label l⟩) ⟨m, Host.addrOf k⟩ := by
  refine eventually_of_interpW rfl hdp (nil_stores fun _ _ _ ↦ rfl) ?_ fun st h => by subst h; exact fun _ _ => rfl
  show (@Operation.interp _ ⟨.W64⟩ .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)))
    ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m _ _).All _
  unfold Operation.interp
  show (Effects.done ⟨m, Int64.ofBitVec (Host.addrOf (k + 1) + (Labels.label l - Host.addrOf (k + 1))).toBitVec⟩).All _
  rw [Int64.add_comm, Int64.sub_add_cancel, Int64.ofBitVec_toBitVec]
  rfl

/-- **A tail jump has its target's confined contract.** -/
theorem SpecW.of_tail {k : Nat} {s l : Label} {p : Program}
    (hdp : ((.label s : Directive) :: jmpD l :: p).IsInfixAt Host.prog k) {P : MachineData → Prop}
    {W : MachineData → BitVec 64 → Prop} {Q : MachineData → MachineData → Prop} (h : SpecW (Labels.label l) P W Q) :
    SpecW (Host.addrOf k) P W Q :=
  fun m hpre => Eventually.bindW (label_okW hdp m) fun st hst => by
    subst hst
    exact Eventually.bindW (jmp_okW hdp.cons.2 m) fun st hst => by
      subst hst
      exact h m hpre

end

end X86.Sym
