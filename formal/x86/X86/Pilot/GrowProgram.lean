module

public import X86.Pilot.Program
public import X86.Pilot.GrowAmortized
public import X86.Pilot.GrowOneCopies
public import X86.Pilot.Reserve
public import X86.Code.F.Finish_grow_2
public import X86.Code.F.Finish_grow_5
public import X86.Code.F.Grow_amortized
public import X86.Code.F.Grow_amortized_2

/-!
# The vector growth path's contracts in the program

`finish_grow`'s and `grow_amortized`'s generic copies and the `grow_one` and `reserve` copies that call them at their
addresses in the program, `__rust_alloc`'s and `__rust_realloc`'s contracts discharged, libc's allocator assumed.
-/

namespace X86.Pilot

@[expose] public section

/-- `RawVecInner::finish_grow` (`lean_xmss`'s copy): its contract at its address in the program, libc's `malloc`,
`posix_memalign`, `realloc` and `free` assumed. -/
theorem finishGrow2 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Finish_grow_2.offset) FinishGrow.Pre FinishGrow.Post :=
  FinishGrow.spec (X86.Code.F.Finish_grow_2.placed h) rfl rfl rfl rfl FinishGrow.b31
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAlloc h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_realloc.placed h) X86.Code.F.Rustc_rust_realloc.entry_at
      (rustRealloc h hlibc))

/-- `RawVecInner::finish_grow` (`verifier`'s copy): its contract at its address in the program, libc's `malloc`,
`posix_memalign`, `realloc` and `free` assumed. -/
theorem finishGrow6 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Finish_grow_5.offset) FinishGrow.Pre FinishGrow.Post :=
  FinishGrow.spec (X86.Code.F.Finish_grow_5.placed h) FinishGrow.a6 FinishGrow.c6 FinishGrow.d6 FinishGrow.b6
    FinishGrow.b6'
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAlloc h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_realloc.placed h) X86.Code.F.Rustc_rust_realloc.entry_at
      (rustRealloc h hlibc))

/-- `RawVecInner::grow_amortized` (`lean_xmss`'s copy): its contract at its address in the program, `finish_grow`'s
contract discharged, libc's allocator assumed. -/
theorem growAmortized [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Grow_amortized.offset) GrowAmortized.Pre GrowAmortized.Post :=
  GrowAmortized.spec (X86.Code.F.Grow_amortized.placed h) rfl GrowAmortized.wC rfl
    (Spec.at_entry (X86.Code.F.Finish_grow_2.placed h) X86.Code.F.Finish_grow_2.entry_at
      (finishGrow2 h hlibc))

/-- `RawVecInner::grow_amortized` (`verifier`'s copy): its contract at its address in the program, `finish_grow`'s
contract discharged, libc's allocator assumed. -/
theorem growAmortized3 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Grow_amortized_2.offset) GrowAmortized.Pre GrowAmortized.Post :=
  GrowAmortized.spec (X86.Code.F.Grow_amortized_2.placed h) GrowAmortized.a3 GrowAmortized.c3 GrowAmortized.b3
    (Spec.at_entry (X86.Code.F.Finish_grow_5.placed h) X86.Code.F.Finish_grow_5.entry_at
      (finishGrow6 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 24): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one.offset)
      (Host.addrOf (X86.Code.F.Grow_one.offset + 12)) (GrowOne.Pre 24) (GrowOne.Post 8 24) :=
  GrowOne.spec (X86.Code.F.Grow_one.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g1
    GrowOne.g1_ok rfl
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 48): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_2 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_2.offset)
      (Host.addrOf (X86.Code.F.Grow_one_2.offset + 12)) (GrowOne.Pre 48) (GrowOne.Post 8 48) :=
  GrowOne.spec (X86.Code.F.Grow_one_2.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g2
    GrowOne.g2_ok GrowOne.g2_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 1, size 64): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_3 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_3.offset)
      (Host.addrOf (X86.Code.F.Grow_one_3.offset + 12)) (GrowOne.Pre 64) (GrowOne.Post 1 64) :=
  GrowOne.spec (X86.Code.F.Grow_one_3.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g3
    GrowOne.g3_ok GrowOne.g3_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 32): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_5 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_5.offset)
      (Host.addrOf (X86.Code.F.Grow_one_5.offset + 12)) (GrowOne.Pre 32) (GrowOne.Post 8 32) :=
  GrowOne.spec (X86.Code.F.Grow_one_5.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g5
    GrowOne.g5_ok GrowOne.g5_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 40): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_6 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_6.offset)
      (Host.addrOf (X86.Code.F.Grow_one_6.offset + 12)) (GrowOne.Pre 40) (GrowOne.Post 8 40) :=
  GrowOne.spec (X86.Code.F.Grow_one_6.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g6
    GrowOne.g6_ok GrowOne.g6_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 4, size 7804): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_7 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_7.offset)
      (Host.addrOf (X86.Code.F.Grow_one_7.offset + 12)) (GrowOne.Pre 7804) (GrowOne.Post 4 7804) :=
  GrowOne.spec (X86.Code.F.Grow_one_7.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g7
    GrowOne.g7_ok GrowOne.g7_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 4, size 2468): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_8 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_8.offset)
      (Host.addrOf (X86.Code.F.Grow_one_8.offset + 12)) (GrowOne.Pre 2468) (GrowOne.Post 4 2468) :=
  GrowOne.spec (X86.Code.F.Grow_one_8.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g8
    GrowOne.g8_ok GrowOne.g8_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 160): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_9 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_9.offset)
      (Host.addrOf (X86.Code.F.Grow_one_9.offset + 12)) (GrowOne.Pre 160) (GrowOne.Post 8 160) :=
  GrowOne.spec (X86.Code.F.Grow_one_9.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g9
    GrowOne.g9_ok GrowOne.g9_b
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 4, size 4): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_10 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_10.offset)
      (Host.addrOf (X86.Code.F.Grow_one_10.offset + 12)) (GrowOne.Pre 4) (GrowOne.Post 4 4) :=
  GrowOne.spec (X86.Code.F.Grow_one_10.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g10
    GrowOne.g10_ok GrowOne.g10_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 40): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_11 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_11.offset)
      (Host.addrOf (X86.Code.F.Grow_one_11.offset + 12)) (GrowOne.Pre 40) (GrowOne.Post 8 40) :=
  GrowOne.spec (X86.Code.F.Grow_one_11.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g11
    GrowOne.g11_ok GrowOne.g11_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 16): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_12 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_12.offset)
      (Host.addrOf (X86.Code.F.Grow_one_12.offset + 12)) (GrowOne.Pre 16) (GrowOne.Post 8 16) :=
  GrowOne.spec (X86.Code.F.Grow_one_12.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g12
    GrowOne.g12_ok GrowOne.g12_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 64): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_13 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_13.offset)
      (Host.addrOf (X86.Code.F.Grow_one_13.offset + 12)) (GrowOne.Pre 64) (GrowOne.Post 8 64) :=
  GrowOne.spec (X86.Code.F.Grow_one_13.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g13
    GrowOne.g13_ok GrowOne.g13_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 48): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_14 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_14.offset)
      (Host.addrOf (X86.Code.F.Grow_one_14.offset + 12)) (GrowOne.Pre 48) (GrowOne.Post 8 48) :=
  GrowOne.spec (X86.Code.F.Grow_one_14.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g14
    GrowOne.g14_ok GrowOne.g14_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 80): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_15 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_16.offset)
      (Host.addrOf (X86.Code.F.Grow_one_16.offset + 12)) (GrowOne.Pre 80) (GrowOne.Post 8 80) :=
  GrowOne.spec (X86.Code.F.Grow_one_16.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g15
    GrowOne.g15_ok GrowOne.g15_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 32): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_16 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_15.offset)
      (Host.addrOf (X86.Code.F.Grow_one_15.offset + 12)) (GrowOne.Pre 32) (GrowOne.Post 8 32) :=
  GrowOne.spec (X86.Code.F.Grow_one_15.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g16
    GrowOne.g16_ok GrowOne.g16_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 4, size 8): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_17 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_17.offset)
      (Host.addrOf (X86.Code.F.Grow_one_17.offset + 12)) (GrowOne.Pre 8) (GrowOne.Post 4 8) :=
  GrowOne.spec (X86.Code.F.Grow_one_17.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g17
    GrowOne.g17_ok GrowOne.g17_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 24): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_18 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_18.offset)
      (Host.addrOf (X86.Code.F.Grow_one_18.offset + 12)) (GrowOne.Pre 24) (GrowOne.Post 8 24) :=
  GrowOne.spec (X86.Code.F.Grow_one_18.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g18
    GrowOne.g18_ok GrowOne.g18_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 88): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_19 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_19.offset)
      (Host.addrOf (X86.Code.F.Grow_one_19.offset + 12)) (GrowOne.Pre 88) (GrowOne.Post 8 88) :=
  GrowOne.spec (X86.Code.F.Grow_one_19.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g19
    GrowOne.g19_ok GrowOne.g19_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 1048): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_20 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_20.offset)
      (Host.addrOf (X86.Code.F.Grow_one_20.offset + 12)) (GrowOne.Pre 1048) (GrowOne.Post 8 1048) :=
  GrowOne.spec (X86.Code.F.Grow_one_20.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g20
    GrowOne.g20_ok GrowOne.g20_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 56): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_23 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_22.offset)
      (Host.addrOf (X86.Code.F.Grow_one_22.offset + 12)) (GrowOne.Pre 56) (GrowOne.Post 8 56) :=
  GrowOne.spec (X86.Code.F.Grow_one_22.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g23
    GrowOne.g23_ok GrowOne.g23_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 8): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_24 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_23.offset)
      (Host.addrOf (X86.Code.F.Grow_one_23.offset + 12)) (GrowOne.Pre 8) (GrowOne.Post 8 8) :=
  GrowOne.spec (X86.Code.F.Grow_one_23.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g24
    GrowOne.g24_ok GrowOne.g24_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `Vec::reserve` (alignment 1, size 64): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem reserve [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Reserve.offset)
      (Host.addrOf (X86.Code.F.Reserve.offset + 17)) (Reserve.Pre 64) (Reserve.Post 1 64) :=
  Reserve.spec (X86.Code.F.Reserve.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r1
    Reserve.r1_call Reserve.r1_ret rfl
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (growAmortized h hlibc))

/-- `Vec::reserve` (alignment 8, size 16): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem reserve_2 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Reserve_2.offset)
      (Host.addrOf (X86.Code.F.Reserve_2.offset + 17)) (Reserve.Pre 16) (Reserve.Post 8 16) :=
  Reserve.spec (X86.Code.F.Reserve_2.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r2
    Reserve.r2_call Reserve.r2_ret Reserve.r2_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `Vec::reserve` (alignment 8, size 16): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem reserve_3 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Reserve_3.offset)
      (Host.addrOf (X86.Code.F.Reserve_3.offset + 17)) (Reserve.Pre 16) (Reserve.Post 8 16) :=
  Reserve.spec (X86.Code.F.Reserve_3.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r3
    Reserve.r3_call Reserve.r3_ret Reserve.r3_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

/-- `Vec::reserve` (alignment 8, size 8): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem reserve_4 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Reserve_4.offset)
      (Host.addrOf (X86.Code.F.Reserve_4.offset + 17)) (Reserve.Pre 8) (Reserve.Post 8 8) :=
  Reserve.spec (X86.Code.F.Reserve_4.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r4
    Reserve.r4_call Reserve.r4_ret Reserve.r4_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (growAmortized3 h hlibc))

end

end X86.Pilot
