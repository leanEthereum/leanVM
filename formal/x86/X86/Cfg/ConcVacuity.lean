module

public import X86.Cfg.EndStatement
public import X86.Code.Placed

/-!
# The libc and pool hypotheses cannot hold at a trap the host gives no contract

In `X86.Code.prog` an external function (`malloc`, `free`, ..., and `stable_parallel::dispatch`) is a trap: its label,
then the two bytes of `ud2` as data, where Kraken's step faults (`unimplemented`, `trap_stuck`). Where the host gives
the trap no external contract (`XHost.ext`), the machine has no step there, so a contract `Spec (label l) P Q` holds
only if every state of `P` already has its return address at the trap (`not_spec_of_trap`): a `malloc` hypothesis is
false as soon as one state satisfies `MallocPre` with another return address (`malloc_vacuous`), which made the end
statement, when its assumptions were such hypotheses, hold for every target whatever the program computes.

This is why the machine (`stepX`), like the multithreaded semantics (`X86.Conc.cstep`), makes the C library an
external step at its traps instead of hypotheses about the program's code: no code Kraken runs could satisfy
`MallocPost`, an allocation making unmapped bytes data memory, which no instruction does.
-/

namespace X86.Conc

open X86.Alloc

@[expose] public section

section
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

/-- `malloc`'s trap in the program. -/
theorem malloc_placed (h : Host.prog = X86.Code.prog) : Placed X86.Code.trap2 X86.Code.p310Offset :=
  Placed.of_labelsAt (by rw [h]; exact X86.Code.labels_ok) (by rw [h]; exact X86.Code.p310_in)

end

variable [XHost]

/-- **A contract at a trap with no external contract** holds only for states whose return address is the trap. -/
theorem not_spec_of_trap {l : Label} {bs : ByteArray} {k : Nat} (hp : Placed [.label l, .byteArray bs] k)
    (hbs : bs.isEmpty = false) (hx : XHost.ext (Labels.label l) = none) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop}
    (h : Spec (Labels.label l) P Q) (m : MachineData) (hm : P m) (hr : retOf m ≠ Labels.label l) : False := by
  cases h m hm with
  | done _ hpost => exact hr hpost.1.symm
  | step _ mid hstep _ =>
    unfold stepX at hstep
    dsimp only at hstep
    rw [hx] at hstep
    exact trap_stuck hp hbs m mid hstep

variable [AllocModel]

/-- **A `malloc` hypothesis is false** in the program, with no external contract at `malloc`, as soon as one state
satisfies `malloc`'s precondition with a return address other than `malloc`'s trap. -/
theorem malloc_vacuous (h : Host.prog = X86.Code.prog) (hx : XHost.ext (Labels.label "malloc") = none)
    (m : MachineData) (hm : MallocPre m) (hr : retOf m ≠ Labels.label "malloc") :
    ¬ Spec (Labels.label "malloc") MallocPre MallocPost := fun hs ↦
  not_spec_of_trap (l := "malloc") (bs := ByteArray.mk #[15, 11]) (malloc_placed h) rfl hx hs m hm hr

end

end X86.Conc
