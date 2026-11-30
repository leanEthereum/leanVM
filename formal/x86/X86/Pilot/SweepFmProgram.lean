module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.FmAddTermOk
public import X86.Code.F.Add
public import X86.Code.F.Field_g_pow
public import X86.Code.Placed

/-!
# Sweep Fm in the program

`leaf::Formula::add` (`Add`, recursive) by `FmAdd.spec`: its callees `g_pow` (`fieldGPow`), `try_map` (`reduceMap`)
and `RawVec::grow_one` (`GrowNN.growOne_11`) discharged, libc's allocator succeeding; `Const`'s run (`FmAdd.constOk`)
and the term arms (`FmAdd.termOk`) proved; the push, `Sum`'s entry and its turn (`FmAdd.PushOk`, `SumOk`, `TurnOk`,
the interface's remaining steps) hypotheses.
-/

namespace X86.Pilot

@[expose] public section

/-- `Formula::add`'s callees' contracts in the program. -/
theorem formulaAddCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) : FmAdd.Calls where
  gp := Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h)
  tm := Spec.at_entry (X86.Code.F.Try_map_2.placed h) X86.Code.F.Try_map_2.entry_at (reduceMap h)
  gro := Spec.at_entry (X86.Code.F.Grow_one_11.placed h) X86.Code.F.Grow_one_11.entry_at (GrowNN.growOne_11 h hlibc)

/-- `stable_lean_vm_core::leaf::Formula::add`, recursive: its contract at its address in the program, its callees'
contracts discharged, libc's allocator succeeding; given the interface's push, `Sum` entry and turn steps. -/
theorem formulaAdd [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hpu : FmAdd.PushOk X86.Code.F.Add.offset) (hsu : FmAdd.SumOk X86.Code.F.Add.offset)
    (htu : FmAdd.TurnOk X86.Code.F.Add.offset) :
    Spec (Host.addrOf X86.Code.F.Add.offset) FmAdd.Pre FmAdd.Post :=
  FmAdd.spec (X86.Code.F.Add.placed h) (formulaAddCalls h hlibc) ⟨FmAdd.constOk, FmAdd.termOk, hpu, hsu, htu⟩

end

end X86.Pilot
