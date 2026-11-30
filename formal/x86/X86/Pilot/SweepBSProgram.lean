module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepKProgram
public import X86.Pilot.SweepHPProgram
public import X86.Pilot.SweepFProgram
public import X86.Cfg.Rec
public import X86.Pilot.BSScanSteps
public import X86.Pilot.BSZero
public import X86.Pilot.BSNzRest
public import X86.Pilot.BSNzRest2
public import X86.Pilot.BSNzRest3
public import X86.Pilot.BSNzRest4
public import X86.Pilot.BSNzAll
public import X86.Pilot.SdTail
public import X86.Code.F.Deferred_bytecode_sums
public import X86.Code.F.New_call_15
public import X86.Code.Placed

/-!
# Sweep BS in the program

`deferred::bytecode_sums::<StableProver>` (`Deferred_bytecode_sums`) by `BS.spec_of_steps`: its proved callees
(`eq_table_serial`, `from_iter`, `__rust_alloc`, `from_elem`, both `reserve`s, `try_map`) discharged by their program
theorems, the pool task `New_call_15` by `combineRowsTask` (its `Post` keeps the registry's entries), libc's allocator
succeeding; every step proved (`BS.entry`, `BS.scan`, `BS.read`, `BS.zeroOk`, `BS.nonzeroOk'`). `bytecodeSums'` is
the contract given `dispatch`'s contract for allocating families (the pool) and `Sd.TopOk`; the earlier theorems take
the steps then left as hypotheses.
-/

namespace X86.Pilot

open X86.Pilot.BS

@[expose] public section

/-- `New_call_15`'s contract with the registry's effect. -/
theorem bsTask [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_15.offset) NC15Model.Pre BS.TaskPost :=
  (combineRowsTask h hlibc).post fun _ _ _ hq => ⟨hq, hq.2.2.1⟩

/-- The callees' contracts in the program, given `dispatch`'s. -/
theorem bsCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchAlloc.ADispatchSpec D) : BS.Calls D where
  eq := Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial.placed h)
    X86.Code.F.Multilinear_eq_table_serial.entry_at (eqTableSerial h hlibc)
  fi := Spec.at_entry (X86.Code.F.From_iter_4.placed h) X86.Code.F.From_iter_4.entry_at (fromIter4 h hlibc)
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  dsp := hd
  task := Spec.at_entry (X86.Code.F.New_call_15.placed h) X86.Code.F.New_call_15.entry_at (bsTask h hlibc)
  fe := Spec.at_entry (X86.Code.F.From_elem.placed h) X86.Code.F.From_elem.entry_at (fromElemZ h hlibc)
  rs2 := Spec.at_entry (X86.Code.F.Reserve_2.placed h) X86.Code.F.Reserve_2.entry_at (GrowNN.reserve_2 h hlibc)
  rs3 := Spec.at_entry (X86.Code.F.Reserve_3.placed h) X86.Code.F.Reserve_3.entry_at (GrowNN.reserve_3 h hlibc)
  tm := Spec.at_entry (X86.Code.F.Try_map_2.placed h) X86.Code.F.Try_map_2.entry_at (reduceMap h)
  mal := hlibc.mallocOk
  fr := hlibc.free

/-- **`aggregation::deferred::bytecode_sums::<StableProver>`**: its contract at its address in the program, its proved
callees discharged, libc's allocator succeeding; given `dispatch`'s contract and the nonzero point's branch. -/
theorem bytecodeSums [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchAlloc.ADispatchSpec D) (hn : BS.NonzeroOk X86.Code.F.Deferred_bytecode_sums.offset D) :
    Spec (Host.addrOf X86.Code.F.Deferred_bytecode_sums.offset) (BS.Pre D) (BS.Post D) :=
  BS.spec_of_steps (X86.Code.F.Deferred_bytecode_sums.placed h) (bsCalls h hlibc hd)
    ⟨fun hp _ hpre => BS.entry hp hpre, fun hp _ hpre _ st h => BS.scan hp hpre st h,
      fun hp _ hpre _ st h => BS.read hp hpre st h, BS.zeroOk, hn⟩

/-- **`bytecode_sums`**, the nonzero point's branch by its steps (`BS.nonzeroOk_of`), given `dispatch`'s contract and
the steps not yet proved. -/
theorem bytecodeSumsNz [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchAlloc.ADispatchSpec D) (hs : BS.NzRest X86.Code.F.Deferred_bytecode_sums.offset D) :
    Spec (Host.addrOf X86.Code.F.Deferred_bytecode_sums.offset) (BS.Pre D) (BS.Post D) :=
  bytecodeSums h hlibc hd hs.nonzeroOk

/-- **`bytecode_sums`**, the nonzero point's branch by its steps, `eq_table_serial`, `from_iter`, the eq block's `free`,
the division and `__rust_alloc` of the blocks' slots proved (`BS.nz22`, `BS.nz38`, `BS.nz50`, `BS.nz54`, `BS.nz68`);
given `dispatch`'s contract and `BS.NzRest2` (the steps from `dispatch` on, and `BS.EndBelow` for `from_iter`). -/
theorem bytecodeSumsNz2 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchAlloc.ADispatchSpec D) (hs : BS.NzRest2 X86.Code.F.Deferred_bytecode_sums.offset D) :
    Spec (Host.addrOf X86.Code.F.Deferred_bytecode_sums.offset) (BS.Pre D) (BS.Post D) :=
  bytecodeSums h hlibc hd hs.nonzeroOk

/-- **`bytecode_sums`**, every step of the nonzero branch proved but `dispatch` of the blocks (`BS.Nz88`) and the XOR
loop's turn (`BS.Nz123`): given `dispatch`'s contract, `BS.NzRest4` and no live block ending at the top of the address
space (`Sd.TopOk`, as `statementDigest` takes it). -/
theorem bytecodeSumsNz4 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk)
    {D : Nat} (hd : DispatchAlloc.ADispatchSpec D) (hs : BS.NzRest4 X86.Code.F.Deferred_bytecode_sums.offset D) :
    Spec (Host.addrOf X86.Code.F.Deferred_bytecode_sums.offset) (BS.Pre D) (BS.Post D) :=
  bytecodeSums h hlibc hd (hs.nonzeroOk htop)

/-- **`bytecode_sums`**, as `bytecodeSumsNz2` with the blocks loop's entry proved (`BS.nz110`): given `dispatch`'s
contract and `BS.NzRest3`. -/
theorem bytecodeSumsNz3 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchAlloc.ADispatchSpec D) (hs : BS.NzRest3 X86.Code.F.Deferred_bytecode_sums.offset D) :
    Spec (Host.addrOf X86.Code.F.Deferred_bytecode_sums.offset) (BS.Pre D) (BS.Post D) :=
  bytecodeSums h hlibc hd hs.nonzeroOk

/-- **`aggregation::deferred::bytecode_sums::<StableProver>`**, every step proved: its contract at its address in the
program, given `dispatch`'s contract for allocating families and no live block ending at the top of the address space
(`Sd.TopOk`). -/
theorem bytecodeSums' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk)
    {D : Nat} (hd : DispatchAlloc.ADispatchSpec D) :
    Spec (Host.addrOf X86.Code.F.Deferred_bytecode_sums.offset) (BS.Pre D) (BS.Post D) :=
  bytecodeSums h hlibc hd (BS.nonzeroOk' htop)

end

end X86.Pilot
