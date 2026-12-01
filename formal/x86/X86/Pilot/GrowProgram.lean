module

public import X86.Pilot.Program
public import X86.Pilot.GrowAmortized
public import X86.Pilot.GrowOneCopies
public import X86.Pilot.Reserve
public import X86.Code.F.Finish_grow_db4c5be0
public import X86.Code.F.Finish_grow_e8932da2
public import X86.Code.F.Grow_amortized_64a997ee
public import X86.Code.F.Grow_amortized_85c4b444

/-!
# The vector growth path's contracts in the program

`finish_grow`'s and `grow_amortized`'s generic copies and the `grow_one` and `reserve` copies that call them at their
addresses in the program, `__rust_alloc`'s and `__rust_realloc`'s contracts discharged, libc's allocator assumed.
-/

namespace X86.Pilot

@[expose] public section

/-- `RawVecInner::finish_grow` (`lean_xmss`'s copy): its contract at its address in the program, libc's `malloc`,
`posix_memalign`, `realloc` and `free` assumed. -/
theorem finishGrow2 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Finish_grow_db4c5be0.offset) FinishGrow.Pre FinishGrow.Post :=
  FinishGrow.spec (X86.Code.F.Finish_grow_db4c5be0.placed h) rfl rfl rfl rfl FinishGrow.b31
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAlloc h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_realloc_db82aac5.placed h) X86.Code.F.Rustc_rust_realloc_db82aac5.entry_at
      (rustRealloc h hlibc))

/-- `RawVecInner::finish_grow` (`verifier`'s copy): its contract at its address in the program, libc's `malloc`,
`posix_memalign`, `realloc` and `free` assumed. -/
theorem finishGrow6 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Finish_grow_e8932da2.offset) FinishGrow.Pre FinishGrow.Post :=
  FinishGrow.spec (X86.Code.F.Finish_grow_e8932da2.placed h) FinishGrow.a6 FinishGrow.c6 FinishGrow.d6 FinishGrow.b6
    FinishGrow.b6'
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAlloc h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_realloc_db82aac5.placed h) X86.Code.F.Rustc_rust_realloc_db82aac5.entry_at
      (rustRealloc h hlibc))

/-- `RawVecInner::grow_amortized` (`lean_xmss`'s copy): its contract at its address in the program, `finish_grow`'s
contract discharged, libc's allocator assumed. -/
theorem growAmortized [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Grow_amortized_64a997ee.offset) GrowAmortized.Pre GrowAmortized.Post :=
  GrowAmortized.spec (X86.Code.F.Grow_amortized_64a997ee.placed h) rfl GrowAmortized.wC rfl
    (Spec.at_entry (X86.Code.F.Finish_grow_db4c5be0.placed h) X86.Code.F.Finish_grow_db4c5be0.entry_at
      (finishGrow2 h hlibc))

/-- `RawVecInner::grow_amortized` (`verifier`'s copy): its contract at its address in the program, `finish_grow`'s
contract discharged, libc's allocator assumed. -/
theorem growAmortized3 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Grow_amortized_85c4b444.offset) GrowAmortized.Pre GrowAmortized.Post :=
  GrowAmortized.spec (X86.Code.F.Grow_amortized_85c4b444.placed h) GrowAmortized.a3 GrowAmortized.c3 GrowAmortized.b3
    (Spec.at_entry (X86.Code.F.Finish_grow_e8932da2.placed h) X86.Code.F.Finish_grow_e8932da2.entry_at
      (finishGrow6 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 24): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_62a63721.offset)
      (Host.addrOf (X86.Code.F.Grow_one_62a63721.offset + 12)) (GrowOne.Pre 24) (GrowOne.Post 8 24) :=
  GrowOne.spec (X86.Code.F.Grow_one_62a63721.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g1
    GrowOne.g1_ok rfl
    (Spec.at_entry (X86.Code.F.Grow_amortized_64a997ee.placed h) X86.Code.F.Grow_amortized_64a997ee.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 48): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_2 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_8ca521be.offset)
      (Host.addrOf (X86.Code.F.Grow_one_8ca521be.offset + 12)) (GrowOne.Pre 48) (GrowOne.Post 8 48) :=
  GrowOne.spec (X86.Code.F.Grow_one_8ca521be.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g2
    GrowOne.g2_ok GrowOne.g2_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_64a997ee.placed h) X86.Code.F.Grow_amortized_64a997ee.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 1, size 64): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_3 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_6cafa6ef.offset)
      (Host.addrOf (X86.Code.F.Grow_one_6cafa6ef.offset + 12)) (GrowOne.Pre 64) (GrowOne.Post 1 64) :=
  GrowOne.spec (X86.Code.F.Grow_one_6cafa6ef.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g3
    GrowOne.g3_ok GrowOne.g3_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_64a997ee.placed h) X86.Code.F.Grow_amortized_64a997ee.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 32): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_5 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_d7cb9efa.offset)
      (Host.addrOf (X86.Code.F.Grow_one_d7cb9efa.offset + 12)) (GrowOne.Pre 32) (GrowOne.Post 8 32) :=
  GrowOne.spec (X86.Code.F.Grow_one_d7cb9efa.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g5
    GrowOne.g5_ok GrowOne.g5_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_64a997ee.placed h) X86.Code.F.Grow_amortized_64a997ee.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 40): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_6 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_0d50c0d9.offset)
      (Host.addrOf (X86.Code.F.Grow_one_0d50c0d9.offset + 12)) (GrowOne.Pre 40) (GrowOne.Post 8 40) :=
  GrowOne.spec (X86.Code.F.Grow_one_0d50c0d9.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g6
    GrowOne.g6_ok GrowOne.g6_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_64a997ee.placed h) X86.Code.F.Grow_amortized_64a997ee.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 4, size 7804): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_7 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_8b4edc08.offset)
      (Host.addrOf (X86.Code.F.Grow_one_8b4edc08.offset + 12)) (GrowOne.Pre 7804) (GrowOne.Post 4 7804) :=
  GrowOne.spec (X86.Code.F.Grow_one_8b4edc08.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g7
    GrowOne.g7_ok GrowOne.g7_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_64a997ee.placed h) X86.Code.F.Grow_amortized_64a997ee.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 4, size 2468): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_8 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_573fc22c.offset)
      (Host.addrOf (X86.Code.F.Grow_one_573fc22c.offset + 12)) (GrowOne.Pre 2468) (GrowOne.Post 4 2468) :=
  GrowOne.spec (X86.Code.F.Grow_one_573fc22c.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g8
    GrowOne.g8_ok GrowOne.g8_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_64a997ee.placed h) X86.Code.F.Grow_amortized_64a997ee.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 160): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_9 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_5ef4cd15.offset)
      (Host.addrOf (X86.Code.F.Grow_one_5ef4cd15.offset + 12)) (GrowOne.Pre 160) (GrowOne.Post 8 160) :=
  GrowOne.spec (X86.Code.F.Grow_one_5ef4cd15.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g9
    GrowOne.g9_ok GrowOne.g9_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_64a997ee.placed h) X86.Code.F.Grow_amortized_64a997ee.entry_at
      (growAmortized h hlibc))

/-- `RawVec::grow_one` (alignment 4, size 4): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_10 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_6984a4ee.offset)
      (Host.addrOf (X86.Code.F.Grow_one_6984a4ee.offset + 12)) (GrowOne.Pre 4) (GrowOne.Post 4 4) :=
  GrowOne.spec (X86.Code.F.Grow_one_6984a4ee.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g10
    GrowOne.g10_ok GrowOne.g10_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 40): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_11 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_313e1134.offset)
      (Host.addrOf (X86.Code.F.Grow_one_313e1134.offset + 12)) (GrowOne.Pre 40) (GrowOne.Post 8 40) :=
  GrowOne.spec (X86.Code.F.Grow_one_313e1134.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g11
    GrowOne.g11_ok GrowOne.g11_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 16): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_12 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_24935e26.offset)
      (Host.addrOf (X86.Code.F.Grow_one_24935e26.offset + 12)) (GrowOne.Pre 16) (GrowOne.Post 8 16) :=
  GrowOne.spec (X86.Code.F.Grow_one_24935e26.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g12
    GrowOne.g12_ok GrowOne.g12_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 64): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_13 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_a036cbc7.offset)
      (Host.addrOf (X86.Code.F.Grow_one_a036cbc7.offset + 12)) (GrowOne.Pre 64) (GrowOne.Post 8 64) :=
  GrowOne.spec (X86.Code.F.Grow_one_a036cbc7.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g13
    GrowOne.g13_ok GrowOne.g13_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 48): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_14 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_13f9e4e2.offset)
      (Host.addrOf (X86.Code.F.Grow_one_13f9e4e2.offset + 12)) (GrowOne.Pre 48) (GrowOne.Post 8 48) :=
  GrowOne.spec (X86.Code.F.Grow_one_13f9e4e2.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g14
    GrowOne.g14_ok GrowOne.g14_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 80): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_15 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_a401a984.offset)
      (Host.addrOf (X86.Code.F.Grow_one_a401a984.offset + 12)) (GrowOne.Pre 80) (GrowOne.Post 8 80) :=
  GrowOne.spec (X86.Code.F.Grow_one_a401a984.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g15
    GrowOne.g15_ok GrowOne.g15_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 32): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_16 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_f0b66d40.offset)
      (Host.addrOf (X86.Code.F.Grow_one_f0b66d40.offset + 12)) (GrowOne.Pre 32) (GrowOne.Post 8 32) :=
  GrowOne.spec (X86.Code.F.Grow_one_f0b66d40.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g16
    GrowOne.g16_ok GrowOne.g16_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 4, size 8): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_17 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_ba66cf3c.offset)
      (Host.addrOf (X86.Code.F.Grow_one_ba66cf3c.offset + 12)) (GrowOne.Pre 8) (GrowOne.Post 4 8) :=
  GrowOne.spec (X86.Code.F.Grow_one_ba66cf3c.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g17
    GrowOne.g17_ok GrowOne.g17_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 24): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_18 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_b99442c3.offset)
      (Host.addrOf (X86.Code.F.Grow_one_b99442c3.offset + 12)) (GrowOne.Pre 24) (GrowOne.Post 8 24) :=
  GrowOne.spec (X86.Code.F.Grow_one_b99442c3.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g18
    GrowOne.g18_ok GrowOne.g18_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 88): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_19 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_f19d0524.offset)
      (Host.addrOf (X86.Code.F.Grow_one_f19d0524.offset + 12)) (GrowOne.Pre 88) (GrowOne.Post 8 88) :=
  GrowOne.spec (X86.Code.F.Grow_one_f19d0524.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g19
    GrowOne.g19_ok GrowOne.g19_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 1048): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_20 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_f2a3cb2c.offset)
      (Host.addrOf (X86.Code.F.Grow_one_f2a3cb2c.offset + 12)) (GrowOne.Pre 1048) (GrowOne.Post 8 1048) :=
  GrowOne.spec (X86.Code.F.Grow_one_f2a3cb2c.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g20
    GrowOne.g20_ok GrowOne.g20_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 56): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_23 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_82aff3aa.offset)
      (Host.addrOf (X86.Code.F.Grow_one_82aff3aa.offset + 12)) (GrowOne.Pre 56) (GrowOne.Post 8 56) :=
  GrowOne.spec (X86.Code.F.Grow_one_82aff3aa.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g23
    GrowOne.g23_ok GrowOne.g23_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `RawVec::grow_one` (alignment 8, size 8): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem growOne_24 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Grow_one_ae6c9d96.offset)
      (Host.addrOf (X86.Code.F.Grow_one_ae6c9d96.offset + 12)) (GrowOne.Pre 8) (GrowOne.Post 8 8) :=
  GrowOne.spec (X86.Code.F.Grow_one_ae6c9d96.placed h) (by decide) (by decide) (by decide) (by decide) GrowOne.g24
    GrowOne.g24_ok GrowOne.g24_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `Vec::reserve` (alignment 1, size 64): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem reserve [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Reserve_6b940334.offset)
      (Host.addrOf (X86.Code.F.Reserve_6b940334.offset + 17)) (Reserve.Pre 64) (Reserve.Post 1 64) :=
  Reserve.spec (X86.Code.F.Reserve_6b940334.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r1
    Reserve.r1_call Reserve.r1_ret rfl
    (Spec.at_entry (X86.Code.F.Grow_amortized_64a997ee.placed h) X86.Code.F.Grow_amortized_64a997ee.entry_at
      (growAmortized h hlibc))

/-- `Vec::reserve` (alignment 8, size 16): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem reserve_2 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Reserve_7affa5a9.offset)
      (Host.addrOf (X86.Code.F.Reserve_7affa5a9.offset + 17)) (Reserve.Pre 16) (Reserve.Post 8 16) :=
  Reserve.spec (X86.Code.F.Reserve_7affa5a9.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r2
    Reserve.r2_call Reserve.r2_ret Reserve.r2_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `Vec::reserve` (alignment 8, size 16): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem reserve_3 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Reserve_b721962b.offset)
      (Host.addrOf (X86.Code.F.Reserve_b721962b.offset + 17)) (Reserve.Pre 16) (Reserve.Post 8 16) :=
  Reserve.spec (X86.Code.F.Reserve_b721962b.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r3
    Reserve.r3_call Reserve.r3_ret Reserve.r3_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

/-- `Vec::reserve` (alignment 8, size 8): returns or stops at its `ud2`, libc's allocator assumed. -/
theorem reserve_4 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    GrowOne.SpecTrap (Host.addrOf X86.Code.F.Reserve_fde666a1.offset)
      (Host.addrOf (X86.Code.F.Reserve_fde666a1.offset + 17)) (Reserve.Pre 8) (Reserve.Post 8 8) :=
  Reserve.spec (X86.Code.F.Reserve_fde666a1.placed h) (by decide) (by decide) (by decide) (by decide) Reserve.r4
    Reserve.r4_call Reserve.r4_ret Reserve.r4_b
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (growAmortized3 h hlibc))

end

end X86.Pilot
