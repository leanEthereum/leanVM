module

public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.FromElemRg

/-!
# `from_elem` keeping the registry's invariant, in the program

`vec![F128::ZERO; n]` (`From_elem_2`) by `FromElemF128.specRg`: `NC35Body.FeLv` and `Alloc.RegInv` kept.
-/

namespace X86.Pilot

@[expose] public section

/-- `NC35Body.FeLv`, and `RegInv` kept. -/
def FeRg [AllocModel] (m m' : MachineData) : Prop :=
  NC35Body.FeLv m m' ∧ (Alloc.RegInv m.dmem → Alloc.RegInv m'.dmem)

/-- `<F128 as SpecFromElem>::from_elem` at its label: `fromElemF128Lv` with `RegInv` kept. -/
theorem fromElemF128Rg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Labels.label NC35BodyWalks.feL) FromElemF128.Pre FeRg :=
  Spec.at_entry (X86.Code.F.From_elem_7ea7f35c.placed h) X86.Code.F.From_elem_7ea7f35c.entry_at
    (FromElemF128.specRg (X86.Code.F.From_elem_7ea7f35c.placed h)
      (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
        (rustAllocNN h hlibc))
      (Spec.at_entry (X86.Code.F.Spec_extend_with_c4986e68.placed h) X86.Code.F.Spec_extend_with_c4986e68.entry_at
        (specExtendWithLv h hlibc)))

end

end X86.Pilot
