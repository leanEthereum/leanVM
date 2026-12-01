module

public import X86.Cfg.SpecWProgram6
public import X86.Cfg.SpecWNC15Spec
public import X86.Cfg.SpecWPartial16
public import X86.Pilot.SweepFProgram

/-!
# Allocating callees and pool tasks, every step's writes confined

libc's `posix_memalign`, `realloc` and `free` as confined contracts (`X86/Cfg/SpecWLibc.lean`); `__rust_alloc` with a
nonnull result and `vec![F128Unreduced::ZERO; n]` over the machine's step with libc's allocator (`SpecWX Alloc.Reg`);
`combine_rows`' fold block task (`New_call_15`); `multilinear::partial::<F128>`.
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- `__rust_alloc` with a nonnull result, every step's writes, `malloc`'s and `posix_memalign`'s included, confined
to its frame and the allocator's stack below it, the registry and the bytes not data memory before each step. -/
theorem rustAllocWX [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.Rustc_rust_alloc_f38707ec.offset) RustAlloc.Pre RustAllocNN.Wt
      (MallocKit.NonNull RustAlloc.Post) :=
  RustAllocNN.specWX (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocWX hlibc.posixMemalignWX

/-- `vec![F128Unreduced::ZERO; n]`, confined to `out`, its stack and the bytes not data memory at the entry (its
block), `__rust_alloc`'s confined contract discharged. -/
theorem fromElemZWX [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.From_elem_454346b3.offset) FromElemZ.Pre FromElemZ.Wt FromElemZ.Post :=
  FromElemZ.specWX (X86.Code.F.From_elem_454346b3.placed h)
    (SpecWX.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocWX h hlibc))

/-- **`combine_rows`' fold block pool task** (`New_call_15`), every step's writes, the allocator's included, confined
to the outputs of the range, its stack, the registry and the bytes not data memory at the entry; `from_elem`'s and
`block`'s confined contracts discharged, libc's allocator succeeding. -/
theorem combineRowsTaskWX [XHostV] [TrapHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_28e09140.offset) NC15Model.Pre NC15Model.Wt NC15Model.Post :=
  NC15Spec.specWX (X86.Code.F.New_call_28e09140.placed h)
    (SpecWX.at_entry (X86.Code.F.From_elem_454346b3.placed h) X86.Code.F.From_elem_454346b3.entry_at (fromElemZWX h hlibc))
    (SpecW.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at
      (blockW h)).toX

/-- `combine_rows`' fold block pool task's frame: at the return, memory as at the entry outside its window, the
registry and the bytes not data memory at the entry. -/
theorem combineRowsTaskFrame [XHostV] [TrapHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_28e09140.offset) NC15Model.Pre NC15Model.Wt fun m m' =>
      NC15Model.Post m m' ∧
        SameOutside m.dmem m'.dmem (fun p => NC15Model.Wt m p ∨ Alloc.Reg p ∨ m.dmem.get? p = none) :=
  (combineRowsTaskWX h hlibc).frame

/-- `multilinear::partial::<F128>`, confined to the output and its stack frame. -/
theorem partialF128W [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Multilinear_partial_5e18b88d.offset) Partial16.Pre Partial16.Wt Partial16.Post :=
  Partial16.specW (X86.Code.F.Multilinear_partial_5e18b88d.placed h)

end

end X86.Pilot.ProgramW
