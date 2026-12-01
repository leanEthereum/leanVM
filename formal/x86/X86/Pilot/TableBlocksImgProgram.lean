module

public import X86.Pilot.SweepZProgram
public import X86.Pilot.PairValuesTask
public import X86.Pilot.ImageFacts2

/-!
# `table_blocks` and `pair_values`, their tables from the loaded image

`tableBlocksImg`: `tableBlocks` with `leaf_coord_at`'s jump table and `GPow`'s bit masks from `X86.Code.ImageLoaded`.
`PairValuesTask.specImg`: `pair_values`' contract from its steps with its tables (`T1`, `T2`, `G_SPILL` at `TG`) from
the image and `T1`'s alignment from `ImageFacts2.Aligned`.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- `Pre` with no table: `leaf_coord_at`'s jump table and `GPow`'s bit masks from the loaded image. -/
structure PreImg (D : Nat) (m : MachineData) : Prop where
  sp : xlo D ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (X D m) (xlo D + 16)
  wNw : NoWrap (X D m) (xlo D + 16)
  wG : Apart (X D m) (xlo D + 16) base size
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oG : Apart (outOf m) 24 base size
  oW : Apart (outOf m) 24 (X D m) (xlo D + 16)
  vec : VecAt m.dmem (outOf m) 80
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 80) (X D m) (xlo D + 16)
  fit : ncap 80 (lenM m + fn m) * 80 ≤ 2 ^ 63 - 8
  hMap : Mapped m.dmem (flp m) 24
  hNw : NoWrap (flp m) 24
  hG : Apart (flp m) 24 base size
  hW : Apart (flp m) 24 (X D m) (xlo D + 16)
  hO : Apart (flp m) 24 (outOf m) 24
  hB : capM m ≠ 0 → Apart (flp m) 24 (ptrM m) (capM m * 80)
  fle : fn m ≤ fcap m
  fcapOk : fcap m * 24 < 2 ^ 63
  fOwn : fcap m ≠ 0 → fptr m ≠ 0 ∧ live m.dmem (fptr m) = some (fcap m * 24) ∧
    Mapped m.dmem (fptr m) (fcap m * 24) ∧ NoWrap (fptr m) (fcap m * 24) ∧
    Apart (fptr m) (fcap m * 24) base size ∧
    Apart (fptr m) (fcap m * 24) (X D m) (xlo D + 16) ∧ Apart (fptr m) (fcap m * 24) (outOf m) 24 ∧
    Apart (fptr m) (fcap m * 24) (flp m) 24 ∧ (capM m ≠ 0 → Apart (fptr m) (fcap m * 24) (ptrM m) (capM m * 80))
  capOk : ∀ i < fn m, (hcap m i).toNat < 2 ^ 63
  lenOk : ∀ i < fn m, 32 * hlen m i < 2 ^ 63
  rMap : Mapped m.dmem (padP m) (8 * padN m)
  rNw : NoWrap (padP m) (8 * padN m)
  rW : Apart (padP m) (8 * padN m) (X D m) (xlo D + 16)
  rG : Apart (padP m) (8 * padN m) base size
  rO : Apart (padP m) (8 * padN m) (outOf m) 24
  rB : capM m ≠ 0 → Apart (padP m) (8 * padN m) (ptrM m) (capM m * 80)
  tMap : Mapped m.dmem anonT (8 * ((reg m .rsi).toNat + 1))
  tNw : NoWrap anonT (8 * ((reg m .rsi).toNat + 1))
  tW : Apart anonT (8 * ((reg m .rsi).toNat + 1)) (X D m) (xlo D + 16)
  tG : Apart anonT (8 * ((reg m .rsi).toNat + 1)) base size
  tO : Apart anonT (8 * ((reg m .rsi).toNat + 1)) (outOf m) 24
  tB : capM m ≠ 0 → Apart anonT (8 * ((reg m .rsi).toNat + 1)) (ptrM m) (capM m * 80)
  jMap : Mapped m.dmem LeafCoord.jtT 56
  jNw : NoWrap LeafCoord.jtT 56
  jW : Apart LeafCoord.jtT 56 (X D m) (xlo D + 16)
  jG : Apart LeafCoord.jtT 56 base size
  jR : Apart LeafCoord.jtT 56 (padP m) (8 * padN m)
  jO : Apart LeafCoord.jtT 56 (outOf m) 24
  jB : capM m ≠ 0 → Apart LeafCoord.jtT 56 (ptrM m) (capM m * 80)
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  gHMap : Mapped m.dmem GPow.hiT 524288
  gHNw : NoWrap GPow.hiT 524288
  mNw : NoWrap GPow.mT 8
  lW : Apart GPow.loT 524288 (X D m) (xlo D + 16)
  gHW : Apart GPow.hiT 524288 (X D m) (xlo D + 16)
  mW : Apart GPow.mT 8 (X D m) (xlo D + 16)
  lO : Apart GPow.loT 524288 (outOf m) 24
  gHO : Apart GPow.hiT 524288 (outOf m) 24
  mO : Apart GPow.mT 8 (outOf m) 24
  lB : capM m ≠ 0 → Apart GPow.loT 524288 (ptrM m) (capM m * 80)
  gHB : capM m ≠ 0 → Apart GPow.hiT 524288 (ptrM m) (capM m * 80)
  mB : capM m ≠ 0 → Apart GPow.mT 8 (ptrM m) (capM m * 80)
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lG : Apart GPow.loT 524288 base size
  gHG : Apart GPow.hiT 524288 base size
  mG : Apart GPow.mT 8 base size
  dec : ∀ i < fn m, ∀ j < hlen m i, CoordAt m.dmem (Yt D m) (cp m i j) (cOf m i j)
  top : ∀ i < fn m, ∀ j < hlen m i, ∀ b < 32, Yt D m (cp m i j + BitVec.ofNat 64 b)
  cNw : ∀ i < fn m, ∀ j < hlen m i, NoWrap (cp m i j) 32
  depth : ∀ i < fn m, ∀ j < hlen m i, (cOf m i j).depth ≤ D
  ok : ∀ i < fn m, ∀ j < hlen m i, TableOk (padN m) (baseOf m) (cOf m i j)
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {D : Nat} {m : MachineData} (h : PreImg D m) : Pre D m where
  sp := h.sp
  wMap := h.wMap
  wNw := h.wNw
  wG := h.wG
  al := h.al
  df := h.df
  oMap := h.oMap
  oNw := h.oNw
  oG := h.oG
  oW := h.oW
  vec := h.vec
  bW := h.bW
  fit := h.fit
  hMap := h.hMap
  hNw := h.hNw
  hG := h.hG
  hW := h.hW
  hO := h.hO
  hB := h.hB
  fle := h.fle
  fcapOk := h.fcapOk
  fOwn := h.fOwn
  capOk := h.capOk
  lenOk := h.lenOk
  rMap := h.rMap
  rNw := h.rNw
  rW := h.rW
  rG := h.rG
  rO := h.rO
  rB := h.rB
  tMap := h.tMap
  tNw := h.tNw
  tW := h.tW
  tG := h.tG
  tO := h.tO
  tB := h.tB
  jMap := h.jMap
  jNw := h.jNw
  jt := ImageFacts.leafCoord_jt h.img
  jW := h.jW
  jG := h.jG
  jR := h.jR
  jO := h.jO
  jB := h.jB
  lMap := h.lMap
  lNw := h.lNw
  gHMap := h.gHMap
  gHNw := h.gHNw
  mAt := ImageFacts2.gPow_masks h.img
  mNw := h.mNw
  lW := h.lW
  gHW := h.gHW
  mW := h.mW
  lO := h.lO
  gHO := h.gHO
  mO := h.mO
  lB := h.lB
  gHB := h.gHB
  mB := h.mB
  lh := h.lh
  lG := h.lG
  gHG := h.gHG
  mG := h.mG
  dec := h.dec
  top := h.top
  cNw := h.cNw
  depth := h.depth
  ok := h.ok

/-- **`cpu::layout::table_blocks`, its tables from the image**: `tableBlocks` under `PreImg`. -/
theorem tableBlocksImg (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (D : Nat) :
    Spec (Host.addrOf X86.Code.F.Layout_table_blocks_c7ee1e7c.offset) (PreImg D) (PostC D) :=
  (tableBlocks h hlibc D).pre fun _ hm => hm.toOld

end

end X86.Pilot.TableBlocks

namespace X86.Pilot.PairValuesModel

open X86.Sym
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.Gf2Affine (xorBits affBit)
open X86.Pilot.VecBytes (memByte)
open X86.Pilot.Along (along)

@[expose] public section

variable [XHostV]

/-- `Pre` with no table: `pair_values`' tables from the loaded image, the alignment from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  sp : 12224 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (Wb m) 12248
  kNw : NoWrap (Wb m) 12248
  oMap : Mapped m.dmem (outP m) 64
  oNw : NoWrap (outP m) 64
  oK : Apart (outP m) 64 (Wb m) 12248
  rMap : Mapped m.dmem (rowsP m) (16 * rowsN m)
  rNw : NoWrap (rowsP m) (16 * rowsN m)
  rK : Apart (rowsP m) (16 * rowsN m) (Wb m) 12248
  rO : Apart (rowsP m) (16 * rowsN m) (outP m) 64
  src : RO m (srcP m) 160
  sm : RO m (smP m) 25616
  wLo : 1600 ≤ (word m.dmem (smP m + BitVec.ofNat 64 8)).toNat
  wts : RO m (word m.dmem (smP m)) 25600
  t1 : RO m T1 32
  t2 : RO m T2 8
  t12 : Apart T1 32 T2 8
  tg : RO m TG 16
  tab : IsTab m → TabPre m
  wit : ¬IsTab m → WitPre m
  wr : ¬IsTab m → seg m < segs m → gI m < wrt m → WrPre m
  pad : ¬IsTab m → seg m < segs m → wrt m ≤ gI m → PadPre m
  df : m.df = false
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  sp := h.sp
  kMap := h.kMap
  kNw := h.kNw
  oMap := h.oMap
  oNw := h.oNw
  oK := h.oK
  rMap := h.rMap
  rNw := h.rNw
  rK := h.rK
  rO := h.rO
  src := h.src
  sm := h.sm
  wLo := h.wLo
  wts := h.wts
  t1At := (ImageFacts2.pairValues_tables h.img).1
  t1 := h.t1
  t1Al := hal.pv1
  t2At := (ImageFacts2.pairValues_tables h.img).2.1
  t2 := h.t2
  t12 := h.t12
  tg := h.tg
  tg0 := (ImageFacts2.pairValues_tables h.img).2.2.1
  tg1 := (ImageFacts2.pairValues_tables h.img).2.2.2
  tab := h.tab
  wit := h.wit
  wr := h.wr
  pad := h.pad
  df := h.df

end

end X86.Pilot.PairValuesModel

namespace X86.Pilot.PairValuesTask

open X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs

@[expose] public section

variable [XHostV]

/-- **`pair_values`' contract from its steps, its tables from the image**: `spec` under `PreImg`. -/
theorem specImg {k : Nat} (hs : Steps k) (hal : ImageFacts2.Aligned) : Spec (Host.addrOf k) PreImg Post :=
  (spec hs).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.PairValuesTask
