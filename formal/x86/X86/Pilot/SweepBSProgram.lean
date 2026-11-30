module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepKProgram
public import X86.Pilot.SweepHPProgram
public import X86.Pilot.BSScanSteps
public import X86.Pilot.BSZero
public import X86.Code.F.Deferred_bytecode_sums
public import X86.Code.F.New_call_15
public import X86.Code.Placed

/-!
# Sweep BS in the program

`deferred::bytecode_sums::<StableProver>` (`Deferred_bytecode_sums`) by `BS.spec_of_steps`: its proved callees
(`eq_table_serial`, `from_iter`, `__rust_alloc`, `from_elem`, both `reserve`s, `try_map`) discharged by their program
theorems, libc's allocator succeeding; the entry, the point's scan and the zero point's branch proved (`BS.entry`,
`BS.scan`, `BS.read`, `BS.zeroOk`). Left as hypotheses: `dispatch`'s contract for allocating families (the pool),
`New_call_15`'s contract with the registry's effect (`BS.TaskPost`: its proof keeps `RegKept` at every step, its
stated `Post` does not export it), and the nonzero point's branch (`BS.NonzeroOk`).
-/

namespace X86.Pilot

open X86.Pilot.BS

@[expose] public section

/-- The callees' contracts in the program, given `dispatch`'s and the task's with the registry's effect. -/
theorem bsCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchAlloc.ADispatchSpec D)
    (htask : Spec (Host.addrOf X86.Code.F.New_call_15.offset) NC15Model.Pre BS.TaskPost) : BS.Calls D where
  eq := Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial.placed h)
    X86.Code.F.Multilinear_eq_table_serial.entry_at (eqTableSerial h hlibc)
  fi := Spec.at_entry (X86.Code.F.From_iter_4.placed h) X86.Code.F.From_iter_4.entry_at (fromIter4 h hlibc)
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  dsp := hd
  task := Spec.at_entry (X86.Code.F.New_call_15.placed h) X86.Code.F.New_call_15.entry_at htask
  fe := Spec.at_entry (X86.Code.F.From_elem.placed h) X86.Code.F.From_elem.entry_at (fromElemZ h hlibc)
  rs2 := Spec.at_entry (X86.Code.F.Reserve_2.placed h) X86.Code.F.Reserve_2.entry_at (GrowNN.reserve_2 h hlibc)
  rs3 := Spec.at_entry (X86.Code.F.Reserve_3.placed h) X86.Code.F.Reserve_3.entry_at (GrowNN.reserve_3 h hlibc)
  tm := Spec.at_entry (X86.Code.F.Try_map_2.placed h) X86.Code.F.Try_map_2.entry_at (reduceMap h)
  mal := hlibc.mallocOk
  fr := hlibc.free

/-- **`aggregation::deferred::bytecode_sums::<StableProver>`**: its contract at its address in the program, its proved
callees discharged, libc's allocator succeeding; given `dispatch`'s contract, `New_call_15`'s with the registry's
effect, and the nonzero point's branch. -/
theorem bytecodeSums [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchAlloc.ADispatchSpec D)
    (htask : Spec (Host.addrOf X86.Code.F.New_call_15.offset) NC15Model.Pre BS.TaskPost)
    (hn : BS.NonzeroOk X86.Code.F.Deferred_bytecode_sums.offset D) :
    Spec (Host.addrOf X86.Code.F.Deferred_bytecode_sums.offset) (BS.Pre D) (BS.Post D) :=
  BS.spec_of_steps (X86.Code.F.Deferred_bytecode_sums.placed h) (bsCalls h hlibc hd htask)
    ⟨fun hp _ hpre => BS.entry hp hpre, fun hp _ hpre _ st h => BS.scan hp hpre st h,
      fun hp _ hpre _ st h => BS.read hp hpre st h, BS.zeroOk, hn⟩

end

end X86.Pilot
