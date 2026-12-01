module

public import X86.Cfg.TsoKrakenRed2
public import X86.Code

/-!
# The program's stores (`ProgStoresOk`)

`progStoresOk_bin`: every instruction of the ingested program meets `instrStoresOk` (its string instructions at a
64-bit address size, no `mov` from memory to memory), checked once over the program by the kernel.
-/

namespace X86.Pilot.PoolEnd

open X86 X86.Conc

@[expose] public section

/-- A directive's check: an instruction's `instrStoresOk`. -/
def dirStoresOk : Directive → Bool
  | .instr i => instrStoresOk i
  | _ => true

theorem prog_storesOk : X86.Code.prog.all dirStoresOk = true := by decide +kernel

/-- **The ingested program's stores.** -/
theorem progStoresOk_bin [Host] (h : Host.prog = X86.Code.prog) : ProgStoresOk := fun i hi ↦ by
  rw [h] at hi
  exact List.all_eq_true.mp prog_storesOk _ hi

end

end X86.Pilot.PoolEnd
