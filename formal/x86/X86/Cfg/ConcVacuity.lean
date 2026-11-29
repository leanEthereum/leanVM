module

public import X86.Cfg.EndStatement
public import X86.Code.Placed

/-!
# The libc and pool hypotheses cannot hold in Kraken's semantics

In `X86.Code.prog` an external function (`malloc`, `free`, ..., and `stable_parallel::dispatch`) is a trap: its label,
then the two bytes of `ud2` as data, where Kraken's step faults (`unimplemented`). So a contract `Spec (label l) P Q`
at such a label holds only if every state of `P` already has its return address at the trap (`not_spec_of_trap`):
`X86.End.Libc` is false as soon as one state satisfies `MallocPre` with another return address (`libc_vacuous`), and
then `X86.End.EndStatement` holds for every target, whatever the program computes (`endStatement_vacuous`).

This is why the multithreaded semantics (`X86.Conc.cstep`) makes the C library and the kernel an oracle step of the
machine instead of hypotheses about the program's code; the single-thread statement needs the same change. No code
Kraken runs could satisfy `MallocPost` anyway: an allocation makes unmapped bytes data memory, which no instruction
does.
-/

namespace X86.Conc

open X86.Alloc

@[expose] public section

variable [Host]

/-- At a trap, the label then nonempty data, Kraken's step faults. -/
theorem trap_stuck {l : Label} {bs : ByteArray} {k : Nat} (hp : Placed [.label l, .byteArray bs] k)
    (hbs : bs.isEmpty = false) (m : MachineData) (P : MachineState → Prop) :
    ¬ step1 Host.exe ⟨m, Labels.label l⟩ P := by
  have hl : Labels.label l = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  obtain ⟨h0, h1⟩ := hp.1.cons
  have h1 := h1.cons.1
  have hsucc : Host.addrOf (k + 1) = Host.addrOf k := by
    rw [Host.addrOf_succ h0]
    exact Int64.add_zero _
  have hc : Host.exe.program[k + 1]? = some
      { directive := .byteArray bs, size := Host.layout.size (.byteArray bs) (k + 1) : Kraken.Sized Directive } := by
    rw [Host.exe_getElem?, h1]
    rfl
  have hpos : 0 < bs.size := by
    cases bs with
    | mk data => cases data with
      | mk xs => cases xs with
        | nil => exact absurd hbs (by decide)
        | cons _ _ => exact Nat.succ_pos _
  obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hc hpos
  have hmem : ∀ c ∈ pre, c ∈ Host.exe.program := fun c hc =>
    Kraken.Executable.mem_of_mem_directivesAtAddress (hat ▸ List.mem_append_left _ hc)
  intro hstep
  rw [hl, Nat.add_zero, ← hsucc] at hstep
  unfold step1 Executable.step at hstep
  change (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf (k + 1))) m (Host.addrOf (k + 1)) _).All P
    at hstep
  rw [hat] at hstep
  clear hat
  induction pre with
  | nil => simp [Directives.interp, Directive.interp, hbs, Effects.All] at hstep
  | cons c pre ih =>
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem c List.mem_cons_self)
    obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? j ▸ hj)
    have hz0 : Host.layout.size d' j = 0 := hpre _ List.mem_cons_self
    simp only [hz0, List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero,
      inert_of_size_zero hz0] at hstep
    exact ih (fun c' hc' => hpre c' (List.mem_cons_of_mem _ hc')) (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
      hstep

/-- **A contract at a trap** holds only for states whose return address is the trap. -/
theorem not_spec_of_trap {l : Label} {bs : ByteArray} {k : Nat} (hp : Placed [.label l, .byteArray bs] k)
    (hbs : bs.isEmpty = false) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec (Labels.label l) P Q) (m : MachineData) (hm : P m) (hr : retOf m ≠ Labels.label l) : False := by
  cases h m hm with
  | done _ hpost => exact hr hpost.1.symm
  | step _ mid hstep _ => exact trap_stuck hp hbs m mid hstep

/-- `malloc`'s trap in the program. -/
theorem malloc_placed (h : Host.prog = X86.Code.prog) : Placed X86.Code.trap2 X86.Code.p310Offset :=
  Placed.of_labelsAt (by rw [h]; exact X86.Code.labels_ok) (by rw [h]; exact X86.Code.p310_in)

variable [AllocModel]

/-- **`X86.End.Libc` is false** in the program as soon as one state satisfies `malloc`'s precondition with a return
address other than `malloc`'s trap. -/
theorem libc_vacuous (h : Host.prog = X86.Code.prog) (m : MachineData) (hm : MallocPre m)
    (hr : retOf m ≠ Labels.label "malloc") : ¬ X86.End.Libc := fun hl ↦
  not_spec_of_trap (l := "malloc") (bs := ByteArray.mk #[15, 11]) (malloc_placed h) rfl hl.malloc m hm hr

/-- **The end statement as stated holds for every target**, the assumptions being unsatisfiable. -/
theorem endStatement_vacuous (h : Host.prog = X86.Code.prog) (m : MachineData) (hm : MallocPre m)
    (hr : retOf m ≠ Labels.label "malloc") (T : X86.End.Target) (entry : Int64) : X86.End.EndStatement T entry :=
  fun _ hA ↦ absurd hA.libc (libc_vacuous h m hm hr)

end

end X86.Conc
