module

public import X86.Pilot.SweepHPProgram
public import X86.Pilot.SweepKProgram
public import X86.Pilot.SweepLMCProgram
public import X86.Pilot.SweepLOProgram
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (17)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `EqTableSerial.Pre`, `FromIterGp.Pre`, `MlFold.Pre`, `LayoutOf.Pre`.
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.LayerMulAdd (mulE mulP pxor tV tVal)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

section

variable [XHost] [AllocModel]

/-- `Pre` with no table: `tAl`, `t0`, `t1` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 48 m
  n58 : nOf m ≤ 58
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 48 m) (stack + 56)
  oG : Apart (outOf m) 24 base size
  rMap : Mapped m.dmem (rP m) (16 * nOf m)
  rNw : NoWrap (rP m) (16 * nOf m)
  rW : Apart (rP m) (16 * nOf m) (W 48 m) (stack + 56)
  rG : Apart (rP m) (16 * nOf m) base size
  rO : Apart (rP m) (16 * nOf m) (outOf m) 24
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  tW : Apart T 16 (W 48 m) (stack + 56)
  tG : Apart T 16 base size
  tO : Apart T 16 (outOf m) 24
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  stk := h.stk
  n58 := h.n58
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  rMap := h.rMap
  rNw := h.rNw
  rW := h.rW
  rG := h.rG
  rO := h.rO
  tMap := h.tMap
  tNw := h.tNw
  tAl := by aligned_from hal
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  tW := h.tW
  tG := h.tG
  tO := h.tO

end

/-- **`eqTableSerial`, its tables from the image**: under `PreImg`. -/
theorem eqTableSerialImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial.offset) EqTableSerial.PreImg EqTableSerial.Post :=
  (_root_.X86.Pilot.eqTableSerial h hlibc).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.EqTableSerial

namespace X86.Pilot.FromIterGp

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

section

variable [AllocModel] [XHost]

/-- `Pre` with no table: `mAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : stack + 296 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 304)
  wNw : NoWrap (W m) (stack + 304)
  wG : Apart (W m) (stack + 304) base size
  le : (srcOf m).toNat ≤ (reg m .rdx).toNat
  n16 : 16 * lenOf m ≤ 9223372036854775800
  sMap : Mapped m.dmem (srcOf m) (lenOf m)
  sW : Apart (srcOf m) (lenOf m) (W m) (stack + 304)
  sG : Apart (srcOf m) (lenOf m) base size
  sO : Apart (srcOf m) (lenOf m) (outOf m) 24
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 304)
  oG : Apart (outOf m) 24 base size
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lW : Apart GPow.loT 524288 (W m) (stack + 304)
  hW : Apart GPow.hiT 524288 (W m) (stack + 304)
  mW : Apart GPow.mT 8 (W m) (stack + 304)
  lG : Apart GPow.loT 524288 base size
  hG : Apart GPow.hiT 524288 base size
  mG : Apart GPow.mT 8 base size
  df : m.df = false
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  sp := h.sp
  al := h.al
  wMap := h.wMap
  wNw := h.wNw
  wG := h.wG
  le := h.le
  n16 := h.n16
  sMap := h.sMap
  sW := h.sW
  sG := h.sG
  sO := h.sO
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  lMap := h.lMap
  lNw := h.lNw
  hMap := h.hMap
  hNw := h.hNw
  mAt := Loaded.bytesAt h.img (by decide +kernel)
  mNw := h.mNw
  lh := h.lh
  lW := h.lW
  hW := h.hW
  mW := h.mW
  lG := h.lG
  hG := h.hG
  mG := h.mG
  df := h.df

end

/-- **`fromIterGp`, its tables from the image**: under `PreImg`. -/
theorem fromIterGpImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_iter.offset) FromIterGp.PreImg FromIterGp.Post :=
  (_root_.X86.Pilot.fromIterGp h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.FromIterGp

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.LayerMulAdd (mulP pxor tV)

@[expose] public section

section

variable [AllocModel]
variable [XHost]

/-- `Pre` with no table: `gAl` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 144 m
  img : X86.Code.ImageLoaded m
  w1 : 1 ≤ wOf m
  wLt : 32 * wOf m < 2 ^ 64
  nLt : 16 * nOf m < 2 ^ 63
  tMap : Mapped m.dmem (tabOf m) (16 * nOf m)
  tNw : NoWrap (tabOf m) (16 * nOf m)
  tW : Apart (tabOf m) (16 * nOf m) (W 144 m) (stack + 152)
  tG : Apart (tabOf m) (16 * nOf m) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 144 m) (stack + 152)
  oG : Apart (outOf m) 24 base size
  ot : Apart (outOf m) 24 (tabOf m) (16 * nOf m)
  gNw : NoWrap T 16
  gW : Apart T 16 (W 144 m) (stack + 152)
  gG : Apart T 16 base size

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  stk := h.stk
  img := h.img
  w1 := h.w1
  wLt := h.wLt
  nLt := h.nLt
  tMap := h.tMap
  tNw := h.tNw
  tW := h.tW
  tG := h.tG
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  ot := h.ot
  gNw := h.gNw
  gAl := by aligned_from hal
  gW := h.gW
  gG := h.gG

end

/-- **`multilinearFold`, its tables from the image**: under `PreImg`. -/
theorem multilinearFoldImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Multilinear_fold.offset) MlFold.PreImg MlFold.Post :=
  (_root_.X86.Pilot.multilinearFold h hlibc).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.MlFold

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

section

variable [AllocModel] [XHost]

/-- `Pre` with no table: `floorsAt`, `basesAt`, `widthsAt`, `swEndAt`, `swStartAt`, `bAAt`, `bCAt`, `ck2At`, `ck3At`,
`rcAt`, `gMAt`, `cJt`, `lJt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : wN ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  wMap : Mapped m.dmem (W m) (wN + 8)
  wNw : NoWrap (W m) (wN + 8)
  wG : Apart (W m) (wN + 8) base size
  oMap : Mapped m.dmem (outOf m) 208
  oNw : NoWrap (outOf m) 208
  oW : Apart (outOf m) 208 (W m) (wN + 8)
  oG : Apart (outOf m) 208 base size
  rMap : Mapped m.dmem (rowsP m) 48
  rNw : NoWrap (rowsP m) 48
  rW : Apart (rowsP m) 48 (W m) (wN + 8)
  rG : Apart (rowsP m) 48 base size
  rO : Apart (rowsP m) 48 (outOf m) 208
  obMap : ∀ o, o.ok → Mapped m.dmem (oAt o).1 (oAt o).2
  obNw : ∀ o, o.ok → NoWrap (oAt o).1 (oAt o).2
  obW : ∀ o, o.ok → Apart (oAt o).1 (oAt o).2 (W m) (wN + 8)
  obG : ∀ o, o.ok → Apart (oAt o).1 (oAt o).2 base size
  obO : ∀ o, o.ok → Apart (oAt o).1 (oAt o).2 (outOf m) 208
  obR : ∀ o, o.ok → Apart (oAt o).1 (oAt o).2 (rowsP m) 48
  obAp : ∀ o o', o.ok → o'.ok → o ≠ o' → Apart (oAt o).1 (oAt o).2 (oAt o').1 (oAt o').2
  fl : ∀ t < 6, ∀ i < flN.getD t 0, FlushAt m.dmem (Zr m) (flA t i) (flOf m t i)
  dep : ∀ t < 6, ∀ i < flN.getD t 0, C.depthL (flOf m t i).push ≤ 8 ∧
    C.depthL ((flOf m t i).pull.map Prod.snd) ≤ 8
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  sp := h.sp
  al := h.al
  df := h.df
  wMap := h.wMap
  wNw := h.wNw
  wG := h.wG
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  rMap := h.rMap
  rNw := h.rNw
  rW := h.rW
  rG := h.rG
  rO := h.rO
  obMap := h.obMap
  obNw := h.obNw
  obW := h.obW
  obG := h.obG
  obO := h.obO
  obR := h.obR
  obAp := h.obAp
  floorsAt := Loaded.bytesAt h.img (by decide +kernel)
  basesAt := Loaded.bytesAt h.img (by decide +kernel)
  widthsAt := Loaded.bytesAt h.img (by decide +kernel)
  swEndAt := Loaded.bytesAt h.img (by decide +kernel)
  swStartAt := Loaded.bytesAt h.img (by decide +kernel)
  bAAt := Loaded.bytesAt h.img (by decide +kernel)
  bCAt := Loaded.bytesAt h.img (by decide +kernel)
  ck2At := Loaded.bytesAt h.img (by decide +kernel)
  ck3At := Loaded.bytesAt h.img (by decide +kernel)
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  gMAt := Loaded.bytesAt h.img (by decide +kernel)
  cJt := ImageFacts2.jtI h.img Coord.jtLab (by decide +kernel)
  lJt := ImageFacts2.jtI h.img LeafCoord.jtLab (by decide +kernel)
  fl := h.fl
  dep := h.dep

end

/-- **`layoutOfOfParts`, its tables from the image**: under `PreImg`. -/
theorem layoutOfOfPartsImg [XHost] [AllocModel]
    (he : LayoutOf.EntryOk X86.Code.F.Layout_layout_of.offset)
    (ht : LayoutOf.TurnOk X86.Code.F.Layout_layout_of.offset)
    (hk : LayoutOf.KappaOk X86.Code.F.Layout_layout_of.offset)
    (hf : LayoutOf.FinOk X86.Code.F.Layout_layout_of.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_layout_of.offset) LayoutOf.PreImg LayoutOf.Post :=
  (_root_.X86.Pilot.layoutOfOfParts he ht hk hf).pre fun _ hm => hm.toOld

end

end X86.Pilot.LayoutOf
