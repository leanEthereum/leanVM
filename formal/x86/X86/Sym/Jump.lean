module

public import X86.Sym.Sound

/-!
# A label and a direct jump, from Kraken's semantics

`label_ok`: a label falls through, the machine state as it was. `jmp_ok`: `jmp l` goes to `l`, the machine state as it
was. A function that is a tail jump (`keccak256::keccak_f` to `lanes::permute`) has its target's contract
(`Spec.of_tail`, `Spec.of_tail_placed` for two placed functions).
-/

namespace X86.Sym

@[expose] public section

variable [XHostV]

/-- **A label falls through.** -/
theorem label_ok {k : Nat} {l : Label} {p : Program} (hdp : ((.label l : Directive) :: p).IsInfixAt Host.prog k)
    (m : MachineData) :
    Eventually (stepX) (fun st => st = ⟨m, Host.addrOf (k + 1)⟩) ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  exact rfl

/-- `jmp l`, relative. -/
def jmpD (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction))))

/-- **A direct jump goes to its label.** -/
theorem jmp_ok {k : Nat} {l : Label} {p : Program} (hdp : (jmpD l :: p).IsInfixAt Host.prog k) (m : MachineData) :
    Eventually (stepX) (fun st => st = ⟨m, Labels.label l⟩) ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  show (@Operation.interp _ ⟨.W64⟩ .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)))
    ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m _ _).All _
  unfold Operation.interp
  show (Effects.done ⟨m, Int64.ofBitVec (Host.addrOf (k + 1) + (Labels.label l - Host.addrOf (k + 1))).toBitVec⟩).All _
  rw [Int64.add_comm, Int64.sub_add_cancel, Int64.ofBitVec_toBitVec]
  rfl

/-- **A tail jump has its target's contract.** -/
theorem Spec.of_tail {k : Nat} {s l : Label} {p : Program}
    (hdp : ((.label s : Directive) :: jmpD l :: p).IsInfixAt Host.prog k) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec (Labels.label l) P Q) : Spec (Host.addrOf k) P Q :=
  fun m hpre => Eventually.bind (label_ok hdp m) fun st hst => by
    subst hst
    exact Eventually.bind (jmp_ok hdp.cons.2 m) fun st hst => by
      subst hst
      exact h m hpre

/-- **A placed tail jump has its placed target's contract.** -/
theorem Spec.of_tail_placed {F G : List Directive} {k k' : Nat} {s l : Label} (hF : F = [.label s, jmpD l])
    (hp : Placed F k) (hq : Placed G k') (he : G[0]? = some (.label l)) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec (Host.addrOf k') P Q) : Spec (Host.addrOf k) P Q := by
  have hk := hp.1
  rw [hF] at hk
  refine Spec.of_tail hk ?_
  rw [hq.label he, Nat.add_zero]
  exact h

end

end X86.Sym
