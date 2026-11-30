module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepKProgram
public import X86.Pilot.SweepHPProgram
public import X86.Pilot.SweepFProgram
public import X86.Cfg.Rec
public import X86.Pilot.BSScanSteps
public import X86.Pilot.BSZero1
public import X86.Pilot.BSWalks
public import X86.Spec.CallFrame
public import X86.Pilot.BSNz22a
public import X86.Pilot.NC15Steps7
public import X86.Pilot.BSNz38
public import X86.Pilot.BSNzFree
public import X86.Pilot.BSNzAlloc
public import X86.Pilot.BSNzTop
public import X86.Pilot.BSNzWalkKit
public import X86.Pilot.BSNzFreeKit
public import X86.Pilot.BSNzAllocKit
public import X86.Pilot.BSNz88a
public import X86.Pilot.VecLanes128
public import X86.Pilot.SdTail
public import X86.Code.F.Deferred_bytecode_sums_ccb8c562
public import X86.Code.F.New_call_28e09140
public import X86.Code.Placed
public import X86.Pilot.DispatchInline

/-!
# Sweep BS in the program

`deferred::bytecode_sums::<StableProver>`'s callees' contracts (`BS.Calls`, `bsCalls`); the function's own proof
was retired with the switch to the verification-stabilized binary (it now calls `Combine_rows`, which reaches
`dispatch`), so nothing consumes `Calls` yet. Proved: `from_iter`, `__rust_alloc`, `from_elem`, both `reserve`s,
`try_map`, by their program theorems, the pool task `New_call_15` by `combineRowsTask` (its `Post` keeps the
registry's entries), libc's allocator succeeding, and `dispatch`'s single-thread contract for allocating families
(`ADispatchSpecI`, for `144 ≤ D`). Hypothesis: `eq_table_serial`'s contract (`hEqTableSerial`).
-/

namespace X86.Pilot

open X86.Pilot.BS

@[expose] public section

/-- `New_call_15`'s contract with the registry's effect. -/
theorem bsTask [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_28e09140.offset) NC15Model.Pre BS.TaskPost :=
  (combineRowsTask h hlibc).post fun _ _ _ hq => ⟨hq, hq.2.2.1⟩

/-- The callees' contracts in the program, given `eq_table_serial`'s, `dispatch`'s single-thread contract
discharged. -/
theorem bsCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hD : 144 ≤ D)
    (hEqTableSerial : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.offset) EqTableSerial.Pre EqTableSerial.Post) : BS.Calls D where
  eq := Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.placed h)
    X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.entry_at (hEqTableSerial hlibc)
  fi := Spec.at_entry (X86.Code.F.From_iter_d085f9ef.placed h) X86.Code.F.From_iter_d085f9ef.entry_at (fromIter4 h hlibc)
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
    (rustAllocNN h hlibc)
  dsp := DispatchAlloc.adispatchSpecI_of h hlibc hD
  task := Spec.at_entry (X86.Code.F.New_call_28e09140.placed h) X86.Code.F.New_call_28e09140.entry_at (bsTask h hlibc)
  fe := Spec.at_entry (X86.Code.F.From_elem_454346b3.placed h) X86.Code.F.From_elem_454346b3.entry_at (fromElemZ h hlibc)
  rs2 := Spec.at_entry (X86.Code.F.Reserve_7affa5a9.placed h) X86.Code.F.Reserve_7affa5a9.entry_at (GrowNN.reserve_2 h hlibc)
  rs3 := Spec.at_entry (X86.Code.F.Reserve_b721962b.placed h) X86.Code.F.Reserve_b721962b.entry_at (GrowNN.reserve_3 h hlibc)
  tm := Spec.at_entry (X86.Code.F.Try_map_d5110cf3.placed h) X86.Code.F.Try_map_d5110cf3.entry_at (reduceMap h)
  mal := hlibc.mallocOk
  fr := hlibc.free

end

end X86.Pilot
