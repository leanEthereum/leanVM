module

public import X86.Pilot.GrowProgram
public import X86.Pilot.RustAllocNN
public import X86.Pilot.GrowNNRealloc
public import X86.Pilot.GrowNNOne
public import X86.Pilot.GrowNNReserve
public import X86.Pilot.FinishGrow1
public import X86.Pilot.FinishGrow3
public import X86.Pilot.GrowNNOne4
public import X86.Pilot.GrowNNReserveH

/-!
# The vector growth path's contracts in the program, from allocators that succeed

`GrowProgram`'s functions again with libc's allocator contracts taken with success (`MallocKit.NonNull` for `malloc`
and `realloc`, `RustAllocNN.PmOk` for `posix_memalign`): `__rust_alloc` and `__rust_realloc` return nonnull,
`finish_grow` gives `Ok` for a valid layout, `grow_amortized` succeeds, and the `grow_one` and `reserve` copies return
(`Spec`, no `ud2` reached) under a precondition that the new layout is valid. `finish_grow`'s copies for bytes and
for 16-byte elements, which call libc directly (`FinishGrow1`, `FinishGrow3`), give `Ok` for a valid layout, and
`RawVec<u8>::grow_one` and `do_reserve_and_handle` for 16-byte elements, which inline `grow_amortized` and call them
(`GrowNNOne4`, `GrowNNReserveH`), return.
-/

namespace X86.Pilot.GrowNN

@[expose] public section

/-- `__rust_alloc`: nonnull, libc's `malloc` and `posix_memalign` succeeding. -/
theorem rustAlloc [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_alloc.offset) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post) :=
  RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hmal hpm

/-- `__rust_realloc`: nonnull, libc's `realloc` and `posix_memalign` succeeding, `memcpy`'s contract discharged. -/
theorem rustRealloc [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_realloc.offset) Realloc.Pre (MallocKit.NonNull Realloc.Post) :=
  Realloc.specNN (X86.Code.F.Rustc_rust_realloc.placed h) hrl hpm (memcpy h) hfree

/-- `RawVecInner::finish_grow` (`lean_xmss`'s copy): its contract at its address in the program, libc's `malloc`,
`posix_memalign`, `realloc` and `free` succeeding. -/
theorem finishGrow2 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Finish_grow_2.offset) FinishGrow.Pre FinishGrow.PostNN :=
  FinishGrow.specNN (X86.Code.F.Finish_grow_2.placed h) rfl rfl rfl rfl FinishGrow.b31
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (GrowNN.rustAlloc h hmal hpm))
    (Spec.at_entry (X86.Code.F.Rustc_rust_realloc.placed h) X86.Code.F.Rustc_rust_realloc.entry_at
      (GrowNN.rustRealloc h hrl hpm hfree))

/-- `RawVecInner::finish_grow` (`verifier`'s copy): its contract at its address in the program, libc's `malloc`,
`posix_memalign`, `realloc` and `free` succeeding. -/
theorem finishGrow6 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Finish_grow_6.offset) FinishGrow.Pre FinishGrow.PostNN :=
  FinishGrow.specNN (X86.Code.F.Finish_grow_6.placed h) FinishGrow.a6 FinishGrow.c6 FinishGrow.d6 FinishGrow.b6
    FinishGrow.b6'
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (GrowNN.rustAlloc h hmal hpm))
    (Spec.at_entry (X86.Code.F.Rustc_rust_realloc.placed h) X86.Code.F.Rustc_rust_realloc.entry_at
      (GrowNN.rustRealloc h hrl hpm hfree))

/-- `RawVecInner::grow_amortized` (`lean_xmss`'s copy): its contract at its address in the program, `finish_grow`'s
contract discharged, libc's allocator succeeding. -/
theorem growAmortized [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_amortized.offset) GrowAmortized.PreNN GrowAmortized.PostNN :=
  GrowAmortized.specNN (X86.Code.F.Grow_amortized.placed h) rfl GrowAmortized.wC rfl
    (Spec.at_entry (X86.Code.F.Finish_grow_2.placed h) X86.Code.F.Finish_grow_2.entry_at
      (GrowNN.finishGrow2 h hmal hpm hrl hfree))

/-- `RawVecInner::grow_amortized` (`verifier`'s copy): its contract at its address in the program, `finish_grow`'s
contract discharged, libc's allocator succeeding. -/
theorem growAmortized3 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_amortized_3.offset) GrowAmortized.PreNN GrowAmortized.PostNN :=
  GrowAmortized.specNN (X86.Code.F.Grow_amortized_3.placed h) GrowAmortized.a3 GrowAmortized.c3 GrowAmortized.b3
    (Spec.at_entry (X86.Code.F.Finish_grow_6.placed h) X86.Code.F.Finish_grow_6.entry_at
      (GrowNN.finishGrow6 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 24): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one.offset) (GrowOne.PreNN 8 24)
      (GrowOne.Post 8 24) :=
  GrowOne.specNN (X86.Code.F.Grow_one.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g1
    GrowOne.g1_ok rfl
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (GrowNN.growAmortized h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 48): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_2 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_2.offset) (GrowOne.PreNN 8 48)
      (GrowOne.Post 8 48) :=
  GrowOne.specNN (X86.Code.F.Grow_one_2.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g2
    GrowOne.g2_ok GrowOne.g2_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (GrowNN.growAmortized h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 1, size 64): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_3 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_3.offset) (GrowOne.PreNN 1 64)
      (GrowOne.Post 1 64) :=
  GrowOne.specNN (X86.Code.F.Grow_one_3.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g3
    GrowOne.g3_ok GrowOne.g3_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (GrowNN.growAmortized h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 32): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_5 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_5.offset) (GrowOne.PreNN 8 32)
      (GrowOne.Post 8 32) :=
  GrowOne.specNN (X86.Code.F.Grow_one_5.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g5
    GrowOne.g5_ok GrowOne.g5_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (GrowNN.growAmortized h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 40): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_6 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_6.offset) (GrowOne.PreNN 8 40)
      (GrowOne.Post 8 40) :=
  GrowOne.specNN (X86.Code.F.Grow_one_6.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g6
    GrowOne.g6_ok GrowOne.g6_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (GrowNN.growAmortized h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 4, size 7804): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_7 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_7.offset) (GrowOne.PreNN 4 7804)
      (GrowOne.Post 4 7804) :=
  GrowOne.specNN (X86.Code.F.Grow_one_7.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g7
    GrowOne.g7_ok GrowOne.g7_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (GrowNN.growAmortized h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 4, size 2468): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_8 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_8.offset) (GrowOne.PreNN 4 2468)
      (GrowOne.Post 4 2468) :=
  GrowOne.specNN (X86.Code.F.Grow_one_8.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g8
    GrowOne.g8_ok GrowOne.g8_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (GrowNN.growAmortized h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 160): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_9 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_9.offset) (GrowOne.PreNN 8 160)
      (GrowOne.Post 8 160) :=
  GrowOne.specNN (X86.Code.F.Grow_one_9.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g9
    GrowOne.g9_ok GrowOne.g9_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (GrowNN.growAmortized h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 4, size 4): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_10 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_10.offset) (GrowOne.PreNN 4 4)
      (GrowOne.Post 4 4) :=
  GrowOne.specNN (X86.Code.F.Grow_one_10.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g10
    GrowOne.g10_ok GrowOne.g10_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 40): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_11 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_11.offset) (GrowOne.PreNN 8 40)
      (GrowOne.Post 8 40) :=
  GrowOne.specNN (X86.Code.F.Grow_one_11.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g11
    GrowOne.g11_ok GrowOne.g11_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 16): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_12 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_12.offset) (GrowOne.PreNN 8 16)
      (GrowOne.Post 8 16) :=
  GrowOne.specNN (X86.Code.F.Grow_one_12.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g12
    GrowOne.g12_ok GrowOne.g12_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 64): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_13 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_13.offset) (GrowOne.PreNN 8 64)
      (GrowOne.Post 8 64) :=
  GrowOne.specNN (X86.Code.F.Grow_one_13.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g13
    GrowOne.g13_ok GrowOne.g13_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 48): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_14 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_14.offset) (GrowOne.PreNN 8 48)
      (GrowOne.Post 8 48) :=
  GrowOne.specNN (X86.Code.F.Grow_one_14.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g14
    GrowOne.g14_ok GrowOne.g14_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 80): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_15 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_15.offset) (GrowOne.PreNN 8 80)
      (GrowOne.Post 8 80) :=
  GrowOne.specNN (X86.Code.F.Grow_one_15.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g15
    GrowOne.g15_ok GrowOne.g15_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 32): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_16 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_16.offset) (GrowOne.PreNN 8 32)
      (GrowOne.Post 8 32) :=
  GrowOne.specNN (X86.Code.F.Grow_one_16.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g16
    GrowOne.g16_ok GrowOne.g16_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 4, size 8): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_17 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_17.offset) (GrowOne.PreNN 4 8)
      (GrowOne.Post 4 8) :=
  GrowOne.specNN (X86.Code.F.Grow_one_17.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g17
    GrowOne.g17_ok GrowOne.g17_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 24): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_18 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_18.offset) (GrowOne.PreNN 8 24)
      (GrowOne.Post 8 24) :=
  GrowOne.specNN (X86.Code.F.Grow_one_18.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g18
    GrowOne.g18_ok GrowOne.g18_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 88): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_19 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_19.offset) (GrowOne.PreNN 8 88)
      (GrowOne.Post 8 88) :=
  GrowOne.specNN (X86.Code.F.Grow_one_19.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g19
    GrowOne.g19_ok GrowOne.g19_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 1048): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_20 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_20.offset) (GrowOne.PreNN 8 1048)
      (GrowOne.Post 8 1048) :=
  GrowOne.specNN (X86.Code.F.Grow_one_20.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g20
    GrowOne.g20_ok GrowOne.g20_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 56): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_23 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_23.offset) (GrowOne.PreNN 8 56)
      (GrowOne.Post 8 56) :=
  GrowOne.specNN (X86.Code.F.Grow_one_23.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g23
    GrowOne.g23_ok GrowOne.g23_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVec::grow_one` (alignment 8, size 8): returns, the new layout valid, libc's allocator succeeding. -/
theorem growOne_24 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Grow_one_24.offset) (GrowOne.PreNN 8 8)
      (GrowOne.Post 8 8) :=
  GrowOne.specNN (X86.Code.F.Grow_one_24.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g24
    GrowOne.g24_ok GrowOne.g24_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `Vec::reserve` (alignment 1, size 64): returns, the new layout valid, libc's allocator succeeding. -/
theorem reserve [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Reserve.offset) (Reserve.PreNN 1 64)
      (Reserve.Post 1 64) :=
  Reserve.specNN (X86.Code.F.Reserve.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r1
    Reserve.r1_call Reserve.r1_ret rfl
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (GrowNN.growAmortized h hmal hpm hrl hfree))

/-- `Vec::reserve` (alignment 8, size 16): returns, the new layout valid, libc's allocator succeeding. -/
theorem reserve_2 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Reserve_2.offset) (Reserve.PreNN 8 16)
      (Reserve.Post 8 16) :=
  Reserve.specNN (X86.Code.F.Reserve_2.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r2
    Reserve.r2_call Reserve.r2_ret Reserve.r2_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `Vec::reserve` (alignment 8, size 16): returns, the new layout valid, libc's allocator succeeding. -/
theorem reserve_3 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Reserve_3.offset) (Reserve.PreNN 8 16)
      (Reserve.Post 8 16) :=
  Reserve.specNN (X86.Code.F.Reserve_3.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r3
    Reserve.r3_call Reserve.r3_ret Reserve.r3_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `Vec::reserve` (alignment 8, size 8): returns, the new layout valid, libc's allocator succeeding. -/
theorem reserve_4 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Reserve_4.offset) (Reserve.PreNN 8 8)
      (Reserve.Post 8 8) :=
  Reserve.specNN (X86.Code.F.Reserve_4.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r4
    Reserve.r4_call Reserve.r4_ret Reserve.r4_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `RawVecInner::finish_grow` for bytes: its contract at its address in the program, libc's `malloc` and `realloc`
succeeding. -/
theorem finishGrow [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost)) :
    Spec (Host.addrOf X86.Code.F.Finish_grow.offset) (FinishGrow1.Pre 1) (FinishGrow1.Post 1 1) :=
  FinishGrow1.spec (X86.Code.F.Finish_grow.placed h) hmal hrl

/-- `RawVecInner::finish_grow` for 16-byte elements aligned to 8: its contract at its address in the program, libc's
`malloc` and `realloc` succeeding. -/
theorem finishGrow3 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost)) :
    Spec (Host.addrOf X86.Code.F.Finish_grow_3.offset) (FinishGrow1.Pre 16) (FinishGrow1.Post 16 8) :=
  FinishGrow3.spec (X86.Code.F.Finish_grow_3.placed h) hmal hrl

/-- `RawVec<u8>::grow_one`: returns, the new layout valid, `finish_grow`'s contract discharged, libc's `malloc` and
`realloc` succeeding. -/
theorem growOne_4 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost)) :
    Spec (Host.addrOf X86.Code.F.Grow_one_4.offset) (GrowNNInline.Pre 1 1 GrowNNOne4.nc)
      (GrowNNInline.Post 1 1 GrowNNOne4.nc) :=
  GrowNNOne4.spec (X86.Code.F.Grow_one_4.placed h)
    (Spec.at_entry (X86.Code.F.Finish_grow.placed h) X86.Code.F.Finish_grow.entry_at (GrowNN.finishGrow h hmal hrl))

/-- `RawVecInner::reserve::do_reserve_and_handle` for 16-byte elements aligned to 8: returns, `len + additional` not
overflowing and the new layout valid, `finish_grow`'s contract discharged, libc's `malloc` and `realloc` succeeding. -/
theorem reserveHandle_2 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost)) :
    Spec (Host.addrOf X86.Code.F.Reserve_do_reserve_and_handle_2.offset) GrowNNReserveH.PreR
      (GrowNNInline.Post 16 8 GrowNNReserveH.nc) :=
  GrowNNReserveH.spec (X86.Code.F.Reserve_do_reserve_and_handle_2.placed h)
    (Spec.at_entry (X86.Code.F.Finish_grow_3.placed h) X86.Code.F.Finish_grow_3.entry_at
      (GrowNN.finishGrow3 h hmal hrl))

end

end X86.Pilot.GrowNN
