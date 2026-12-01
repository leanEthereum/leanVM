module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.FmAddTermOk
public import X86.Pilot.FmAddTurn2
public import X86.Pilot.FmNewExit
public import X86.Pilot.FmNewEntry
public import X86.Pilot.FmNewTurn
public import X86.Code.F.New_180f7a81
public import X86.Code.F.Add_cbd8d89a
public import X86.Code.F.Field_g_pow_4c6df8db
public import X86.Code.Placed

/-!
# Sweep Fm in the program

`leaf::Formula::add` (`Add`, recursive) by `FmAdd.spec`: its callees `g_pow` (`fieldGPow`), `try_map` (`reduceMap`)
and `RawVec::grow_one` (`GrowNN.growOne_11`) discharged, libc's allocator succeeding. `formulaAdd` takes the push,
`Sum`'s entry and its turn as hypotheses; `formulaAdd'` discharges them (`FmAdd.pushStep`, `sumStep`, `turnStep`).

`leaf::Formula::new` (`New`) by `FmNew.spec`: its callees `__rust_alloc` (`GrowNN.rustAlloc`) and `Formula::add`
(`formulaAdd'`) discharged, the exit (`FmNew.exitStep`) proved; `formulaNew` takes the entry and the loop's turn
(`FmNew.EntryOk`, `TurnN`) as hypotheses, `formulaNew'` discharges them (`FmNew.entryStep`, `turnStep`).
-/

namespace X86.Pilot

@[expose] public section

/-- `Formula::add`'s callees' contracts in the program. -/
theorem formulaAddCalls [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) : FmAdd.Calls where
  gp := Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h)
  tm := Spec.at_entry (X86.Code.F.Try_map_d5110cf3.placed h) X86.Code.F.Try_map_d5110cf3.entry_at (reduceMap h)
  gro := Spec.at_entry (X86.Code.F.Grow_one_313e1134.placed h) X86.Code.F.Grow_one_313e1134.entry_at (GrowNN.growOne_11 h hlibc)

/-- `stable_lean_vm_core::leaf::Formula::add`, recursive: its contract at its address in the program, its callees'
contracts discharged, libc's allocator succeeding; given the interface's push, `Sum` entry and turn steps. -/
theorem formulaAdd [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hpu : FmAdd.PushOk X86.Code.F.Add_cbd8d89a.offset) (hsu : FmAdd.SumOk X86.Code.F.Add_cbd8d89a.offset)
    (htu : FmAdd.TurnOk X86.Code.F.Add_cbd8d89a.offset) :
    Spec (Host.addrOf X86.Code.F.Add_cbd8d89a.offset) FmAdd.Pre FmAdd.Post :=
  FmAdd.spec (X86.Code.F.Add_cbd8d89a.placed h) (formulaAddCalls h hlibc) ⟨FmAdd.constOk, FmAdd.termOk, hpu, hsu, htu⟩

/-- **`stable_lean_vm_core::leaf::Formula::add`**, recursive: its contract at its address in the program, from libc's
allocator succeeding alone. -/
theorem formulaAdd' [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_cbd8d89a.offset) FmAdd.Pre FmAdd.Post :=
  formulaAdd h hlibc FmAdd.pushStep FmAdd.sumStep FmAdd.turnStep

/-- `Formula::new`'s callees' contracts in the program. -/
theorem formulaNewCalls [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) : FmNew.Calls where
  alloc := Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
    (GrowNN.rustAlloc h hlibc)
  add := Spec.at_entry (X86.Code.F.Add_cbd8d89a.placed h) X86.Code.F.Add_cbd8d89a.entry_at (formulaAdd' h hlibc)

/-- `stable_lean_vm_core::leaf::Formula::new`, for the block `b` and `K` bytes of stack: its contract at its address in
the program, its callees' contracts discharged, libc's allocator succeeding; given the entry and the loop's turn. -/
theorem formulaNew [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (K : Nat)
    (b : LeafBalanceModel.Blk) (he : FmNew.EntryOk K b X86.Code.F.New_180f7a81.offset)
    (ht : FmNew.TurnN K b X86.Code.F.New_180f7a81.offset) :
    Spec (Host.addrOf X86.Code.F.New_180f7a81.offset) (FmNew.Pre K b) (FmNew.Post K b) :=
  FmNew.spec K b (X86.Code.F.New_180f7a81.placed h) (formulaNewCalls h hlibc) ⟨he, ht, FmNew.exitStep⟩

/-- **`stable_lean_vm_core::leaf::Formula::new`**, for the block `b` and `K` bytes of stack: its contract at its address
in the program, from libc's allocator succeeding alone. -/
theorem formulaNew' [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (K : Nat)
    (b : LeafBalanceModel.Blk) :
    Spec (Host.addrOf X86.Code.F.New_180f7a81.offset) (FmNew.Pre K b) (FmNew.Post K b) :=
  formulaNew h hlibc K b FmNew.entryStep FmNew.turnStep

end

end X86.Pilot
