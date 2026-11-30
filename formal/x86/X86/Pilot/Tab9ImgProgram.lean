module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (9)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `GPow.Pre`, `FoldStateTask.Pre`, `FieldDot.Pre`, `KeccakInputsTask.Pre`.
-/

namespace X86.Pilot.GPow

open X86.Sym X86.Pilot.VecLanes X86.Code.F.Program_g_pow

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `mAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 104 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (F m) 112
  kNw : NoWrap (F m) 112
  lMap : Mapped m.dmem loT 524288
  lNw : NoWrap loT 524288
  hMap : Mapped m.dmem hiT 524288
  hNw : NoWrap hiT 524288
  mNw : NoWrap mT 8
  lk : Apart loT 524288 (F m) 112
  hk : Apart hiT 524288 (F m) 112
  mF : Apart mT 8 (F m) 112
  lh : Apart loT 524288 hiT 524288
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  kLo := h.kLo
  al := h.al
  kMap := h.kMap
  kNw := h.kNw
  lMap := h.lMap
  lNw := h.lNw
  hMap := h.hMap
  hNw := h.hNw
  mAt := Loaded.bytesAt h.img (by decide +kernel)
  mNw := h.mNw
  lk := h.lk
  hk := h.hk
  mF := h.mF
  lh := h.lh

end

/-- **`gPow`, its tables from the image**: under `PreImg`. -/
theorem gPowImg [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Program_g_pow.offset) GPow.PreImg GPow.Post :=
  (_root_.X86.Pilot.gPow h).pre fun _ hm => hm.toOld

/-- **`fieldGPow`, its tables from the image**: under `PreImg`. -/
theorem fieldGPowImg [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_g_pow.offset) GPow.PreImg GPow.Post :=
  (_root_.X86.Pilot.fieldGPow h).pre fun _ hm => hm.toOld

end

end X86.Pilot.GPow

namespace X86.Pilot.FoldStateTask

open X86.Sym X86.Code.F.New_call_12
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.EndRun (and_m32 mapped_sub)

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `t0`, `t1` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  vB : ∀ i, sOf m ≤ i → i < eOf m → Wn m * i ≤ Ln m
  hB : ∀ i, sOf m ≤ i → i < eOf m → Cn m * i ≤ Hn m
  kLo : 880 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 888
  kNw : NoWrap (T m) 888
  cMap : Mapped m.dmem (clOf m) 56
  cNw : NoWrap (clOf m) 56
  pMap : Mapped m.dmem (cpOf m) 8
  pNw : NoWrap (cpOf m) 8
  lMap : Mapped m.dmem (loP m) (128 * Ln m)
  lNw : NoWrap (loP m) (128 * Ln m)
  hMap : Mapped m.dmem (hiP m) (128 * Hn m)
  hNw : NoWrap (hiP m) (128 * Hn m)
  rMap : Mapped m.dmem (rP m) 128
  rNw : NoWrap (rP m) 128
  lAl : (loP m).toNat % 32 = 0
  rAl : (rP m).toNat % 32 = 0
  tMap : Mapped m.dmem AccReduce.T 16
  tNw : NoWrap AccReduce.T 16
  cK : Apart (clOf m) 56 (T m) 888
  pK : Apart (cpOf m) 8 (T m) 888
  cP : Apart (clOf m) 56 (cpOf m) 8
  lK : Apart (loP m) (128 * Ln m) (T m) 888
  hK : Apart (hiP m) (128 * Hn m) (T m) 888
  rK : Apart (rP m) 128 (T m) 888
  tK : Apart AccReduce.T 16 (T m) 888
  lH : Apart (loP m) (128 * Ln m) (hiP m) (128 * Hn m)
  lR : Apart (loP m) (128 * Ln m) (rP m) 128
  lT : Apart (loP m) (128 * Ln m) AccReduce.T 16
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  vB := h.vB
  hB := h.hB
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  cMap := h.cMap
  cNw := h.cNw
  pMap := h.pMap
  pNw := h.pNw
  lMap := h.lMap
  lNw := h.lNw
  hMap := h.hMap
  hNw := h.hNw
  rMap := h.rMap
  rNw := h.rNw
  lAl := h.lAl
  rAl := h.rAl
  tMap := h.tMap
  tNw := h.tNw
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  cK := h.cK
  pK := h.pK
  cP := h.cP
  lK := h.lK
  hK := h.hK
  rK := h.rK
  tK := h.tK
  lH := h.lH
  lR := h.lR
  lT := h.lT

end

/-- **`foldStateTask`, its tables from the image**: under `PreImg`. -/
theorem foldStateTaskImg [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_12.offset) FoldStateTask.PreImg FoldStateTask.Post :=
  (_root_.X86.Pilot.foldStateTask h).pre fun _ hm => hm.toOld

end

end X86.Pilot.FoldStateTask

namespace X86.Pilot.FieldDot

open X86.Sym X86.Model X86.Code.F.Field_dot
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.XmulXAt (redX redX_eval)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.EndRun (and_m32 mapped_sub)
open X86.Pilot.VecLanes (lanes4_lane)
open X86.Pilot.LayerMulAdd (xor128)

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `tAl` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 944 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 952
  kNw : NoWrap (T m) 952
  aMap : Mapped m.dmem (aP m) (16 * nOf m)
  aNw : NoWrap (aP m) (16 * nOf m)
  bMap : Mapped m.dmem (bP m) (16 * mOf m)
  bNw : NoWrap (bP m) (16 * mOf m)
  aK : Apart (aP m) (16 * nOf m) (T m) 952
  bK : Apart (bP m) (16 * mOf m) (T m) 952
  ab : Apart (aP m) (16 * nOf m) (bP m) (16 * mOf m)
  eq : nOf m ≠ 0 → mOf m ≠ 0 → nOf m = mOf m
  tMap : Mapped m.dmem FieldMul.tableAddr 16
  tNw : NoWrap FieldMul.tableAddr 16
  tK : Apart FieldMul.tableAddr 16 (T m) 952
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  aMap := h.aMap
  aNw := h.aNw
  bMap := h.bMap
  bNw := h.bNw
  aK := h.aK
  bK := h.bK
  ab := h.ab
  eq := h.eq
  tMap := h.tMap
  tNw := h.tNw
  tAl := by aligned_from hal
  tK := h.tK

end

/-- **`fieldDot`, its tables from the image**: under `PreImg`. -/
theorem fieldDotImg [XHost] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Field_dot.offset) FieldDot.PreImg FieldDot.Post :=
  (_root_.X86.Pilot.fieldDot h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.FieldDot

namespace X86.Pilot.KeccakInputsTask

open X86.Sym X86.Code.F.New_call_19 X86.Pilot.KeccakInputsWalks

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `tAt`, `lAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 584 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (G m) 592
  kNw : NoWrap (G m) 592
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  cMap : Mapped m.dmem (clOf m) 40
  cNw : NoWrap (clOf m) 40
  cK : Apart (clOf m) 40 (G m) 592
  eL : sOf m < eOf m → eOf m ≤ (lenOf m).toNat
  pMap : Mapped m.dmem (progOf m) 24
  pNw : NoWrap (progOf m) 24
  pK : Apart (progOf m) 24 (G m) 592
  pO : Apart (progOf m) 24 (outR m) (outN m)
  pM : Apart (progOf m) 24 (memOf m) 24
  mMap : Mapped m.dmem (memOf m) 24
  mNw : NoWrap (memOf m) 24
  mK : Apart (memOf m) 24 (G m) 592
  mO : Apart (memOf m) 24 (outR m) (outN m)
  tNw : NoWrap tAddr 208
  tK : Apart tAddr 208 (G m) 592
  tO : Apart tAddr 208 (outR m) (outN m)
  lNw : NoWrap LanesOfCells.lab 832
  lK : Apart LanesOfCells.lab 832 (G m) 592
  lO : Apart LanesOfCells.lab 832 (outR m) (outN m)
  zLo : zAddr.toNat < 2 ^ 32
  oMap : Mapped m.dmem (outR m) (outN m)
  oNw : NoWrap (outR m) (outN m)
  oK : Apart (outR m) (outN m) (G m) 592
  items : ∀ i, sOf m ≤ i → i < eOf m → ItemOk m i
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  al := h.al
  df := h.df
  cMap := h.cMap
  cNw := h.cNw
  cK := h.cK
  eL := h.eL
  pMap := h.pMap
  pNw := h.pNw
  pK := h.pK
  pO := h.pO
  pM := h.pM
  mMap := h.mMap
  mNw := h.mNw
  mK := h.mK
  mO := h.mO
  tAt := ImageFacts2.bytesPrefixI h.img (by decide +kernel)
  tNw := h.tNw
  tK := h.tK
  tO := h.tO
  lAt := Loaded.bytesAt h.img (by decide +kernel)
  lNw := h.lNw
  lK := h.lK
  lO := h.lO
  zLo := h.zLo
  oMap := h.oMap
  oNw := h.oNw
  oK := h.oK
  items := h.items

end

/-- **`keccakInputsTask`, its tables from the image**: under `PreImg`. -/
theorem keccakInputsTaskImg [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_19.offset) KeccakInputsTask.PreImg KeccakInputsTask.Post :=
  (_root_.X86.Pilot.keccakInputsTask h).pre fun _ hm => hm.toOld

end

end X86.Pilot.KeccakInputsTask
