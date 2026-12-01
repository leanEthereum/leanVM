module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (11)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `ExpandModel.Pre`, `GPowersTask.Pre`, `TransposeBytes.Pre`, `EmbedRun.Pre`.
-/

namespace X86.Pilot.ExpandModel

open X86.Sym X86.Pilot.ExpandWalks
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `t0`, `t1` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  wNZ : widthOf m ≠ 0
  items : ∀ v, sOf m ≤ v → v < eOf m → ItemOk m v
  kLo : 976 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 984
  kNw : NoWrap (T m) 984
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  cMap : Mapped m.dmem (clOf m) 48
  cNw : NoWrap (clOf m) 48
  wMap : Mapped m.dmem (widthP m) 8
  wNw : NoWrap (widthP m) 8
  rMap : Mapped m.dmem (rowsP m) 8
  rNw : NoWrap (rowsP m) 8
  fMap : Mapped m.dmem (formP m) 48
  fNw : NoWrap (formP m) 48
  gMap : Mapped m.dmem (grP m) (32 * grN m)
  gNw : NoWrap (grP m) (32 * grN m)
  hMap : Mapped m.dmem (colsP m) (16 * colsN m)
  hNw : NoWrap (colsP m) (16 * colsN m)
  oMap : Mapped m.dmem (outV m (sOf m)) (128 * (eOf m - sOf m))
  oNw : NoWrap (outV m (sOf m)) (128 * (eOf m - sOf m))
  oAl : (outP m).toNat % 32 = 0
  tMap : Mapped m.dmem AccReduce.T 16
  tNw : NoWrap AccReduce.T 16
  /-- The fixed regions, pairwise apart: the stack, the slots, the closure, `width`, `rows`, `form`, the groups, the
  column headers, `G_SPILL`. -/
  sep : [(T m, 984), (outV m (sOf m), 128 * (eOf m - sOf m)), (clOf m, 48), (widthP m, 8), (rowsP m, 8),
    (formP m, 48), (grP m, 32 * grN m), (colsP m, 16 * colsN m), (AccReduce.T, 16)].Pairwise
    fun a b => Apart a.1 a.2 b.1 b.2
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  wNZ := h.wNZ
  items := h.items
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  al := h.al
  df := h.df
  cMap := h.cMap
  cNw := h.cNw
  wMap := h.wMap
  wNw := h.wNw
  rMap := h.rMap
  rNw := h.rNw
  fMap := h.fMap
  fNw := h.fNw
  gMap := h.gMap
  gNw := h.gNw
  hMap := h.hMap
  hNw := h.hNw
  oMap := h.oMap
  oNw := h.oNw
  oAl := h.oAl
  tMap := h.tMap
  tNw := h.tNw
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  sep := h.sep

end

/-- **`expandTask`, its tables from the image**: under `PreImg`. -/
theorem expandTaskImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_50580ca7.offset) ExpandModel.PreImg ExpandModel.Post :=
  (_root_.X86.Pilot.expandTask h).pre fun _ hm => hm.toOld

end

end X86.Pilot.ExpandModel

namespace X86.Pilot.GPowersTask

open X86.Sym X86.Code.F.New_call_390ccfe5

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `mAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 152 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (F m) 160
  kNw : NoWrap (F m) 160
  cMap : Mapped m.dmem (m.regs.get64 .rdi) 8
  cNw : NoWrap (m.regs.get64 .rdi) 8
  cK : Apart (m.regs.get64 .rdi) 8 (F m) 160
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mNw : NoWrap GPow.mT 8
  lk : Apart GPow.loT 524288 (F m) 160
  hk : Apart GPow.hiT 524288 (F m) 160
  mF : Apart GPow.mT 8 (F m) 160
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  oMap : Mapped m.dmem (outOf m) (8 * (eOf m - sOf m))
  oNw : NoWrap (outOf m) (8 * (eOf m - sOf m))
  oK : Apart (outOf m) (8 * (eOf m - sOf m)) (F m) 160
  oL : Apart (outOf m) (8 * (eOf m - sOf m)) GPow.loT 524288
  oH : Apart (outOf m) (8 * (eOf m - sOf m)) GPow.hiT 524288
  oM : Apart (outOf m) (8 * (eOf m - sOf m)) GPow.mT 8
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  kLo := h.kLo
  al := h.al
  kMap := h.kMap
  kNw := h.kNw
  cMap := h.cMap
  cNw := h.cNw
  cK := h.cK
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
  oMap := h.oMap
  oNw := h.oNw
  oK := h.oK
  oL := h.oL
  oH := h.oH
  oM := h.oM

end

/-- **`gPowersTask`, its tables from the image**: under `PreImg`. -/
theorem gPowersTaskImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_390ccfe5.offset) GPowersTask.PreImg GPowersTask.Post :=
  (_root_.X86.Pilot.gPowersTask h).pre fun _ hm => hm.toOld

end

end X86.Pilot.GPowersTask

namespace X86.Pilot.TransposeBytes

open X86.Sym X86.Code.F.X86_transpose_bytes_83be3869 X86.Pilot.VecBytes

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `t1At`, `t1Al`, `t2At` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  sp : 4304 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) 4312
  wNw : NoWrap (W m) 4312
  rMap : Mapped m.dmem (rowsOf m) 1024
  rNw : NoWrap (rowsOf m) 1024
  oMap : Mapped m.dmem (outOf m) 1024
  oNw : NoWrap (outOf m) 1024
  rW : Apart (rowsOf m) 1024 (W m) 4312
  oW : Apart (outOf m) 1024 (W m) 4312
  t1Nw : NoWrap T1 32
  t1W : Apart T1 32 (W m) 4312
  t2Nw : NoWrap T2 8
  t2W : Apart T2 8 (W m) 4312
  t12 : Apart T1 32 T2 8
  df : m.df = false
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  sp := h.sp
  wMap := h.wMap
  wNw := h.wNw
  rMap := h.rMap
  rNw := h.rNw
  oMap := h.oMap
  oNw := h.oNw
  rW := h.rW
  oW := h.oW
  t1At := Loaded.bytesAt h.img (by decide +kernel)
  t1Nw := h.t1Nw
  t1Al := by aligned_from hal
  t1W := h.t1W
  t2At := Loaded.bytesAt h.img (by decide +kernel)
  t2Nw := h.t2Nw
  t2W := h.t2W
  t12 := h.t12
  df := h.df

end

/-- **`transposeBytes`, its tables from the image**: under `PreImg`. -/
theorem transposeBytesImg [XHostV] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.X86_transpose_bytes_83be3869.offset) TransposeBytes.PreImg TransposeBytes.Post :=
  (_root_.X86.Pilot.transposeBytes h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.TransposeBytes

namespace X86.Pilot.EmbedRun

open X86.Sym X86.Code.F.Kernels_embed_run_82bfd8a1 X86.Pilot.VecBytes X86.Pilot.EmbedRunModel X86.Pilot.EmbedRunWalks

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `tAt`, `tabAt`, `al0`, `al15`, `al16` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  jB : 64 * jOf m + 512 ≤ 102400
  bMap : Mapped m.dmem (slice m) 512
  bNw : NoWrap (slice m) 512
  oMap : Mapped m.dmem (outA m) 2048
  oNw : NoWrap (outA m) 2048
  kLo : 1800 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 1808
  kNw : NoWrap (T m) 1808
  bo : Apart (slice m) 512 (outA m) 2048
  bk : Apart (slice m) 512 (T m) 1808
  ok : Apart (outA m) 2048 (T m) 1808
  tNw : ∀ e ∈ allTabs, NoWrap e.1 e.2
  tAp : allTabs.Pairwise fun e e' => Apart e.1 e.2 e'.1 e'.2
  tOut : ∀ e ∈ allTabs, Apart e.1 e.2 (slice m) 512 ∧ Apart e.1 e.2 (outA m) 2048 ∧ Apart e.1 e.2 (T m) 1808
  df : m.df = false
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  jB := h.jB
  bMap := h.bMap
  bNw := h.bNw
  oMap := h.oMap
  oNw := h.oNw
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  bo := h.bo
  bk := h.bk
  ok := h.ok
  tAt := Loaded.bytesAt h.img (by decide +kernel)
  tabAt := ImageFacts2.embedRun_tabs h.img
  tNw := h.tNw
  tAp := h.tAp
  tOut := h.tOut
  al0 := by aligned_from hal
  al15 := by aligned_from hal
  al16 := by aligned_from hal
  df := h.df

end

/-- **`embedRun`, its tables from the image**: under `PreImg`. -/
theorem embedRunImg [XHostV] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Kernels_embed_run_82bfd8a1.offset) EmbedRun.PreImg EmbedRun.Post :=
  (_root_.X86.Pilot.embedRun h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.EmbedRun
