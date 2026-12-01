module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (10)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `SplitEqLanes.Pre`, `ProductsTask.Pre`, `InduceBasisTask.Pre`.
-/

namespace X86.Pilot.SplitEqLanes

open X86.Sym X86.Code.F.Lanes_1083684c
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.LayerMulAdd (mulE)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `g0`, `g1` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 768 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 776
  kNw : NoWrap (T m) 776
  sMap : Mapped m.dmem (selfOf m) 56
  sNw : NoWrap (selfOf m) 56
  oMap : Mapped m.dmem (outOf m) 128
  oNw : NoWrap (outOf m) 128
  oAl : (outOf m).toNat % 32 = 0
  lb : lbOf m < 64
  gMap : Mapped m.dmem AccReduce.T 16
  gNw : NoWrap AccReduce.T 16
  sK : Apart (selfOf m) 56 (T m) 776
  oK : Apart (outOf m) 128 (T m) 776
  sO : Apart (selfOf m) 56 (outOf m) 128
  gK : Apart AccReduce.T 16 (T m) 776
  gO : Apart AccReduce.T 16 (outOf m) 128
  rd : blkOf m < hiN m → Rd m
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  sMap := h.sMap
  sNw := h.sNw
  oMap := h.oMap
  oNw := h.oNw
  oAl := h.oAl
  lb := h.lb
  gMap := h.gMap
  gNw := h.gNw
  g0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  g1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  sK := h.sK
  oK := h.oK
  sO := h.sO
  gK := h.gK
  gO := h.gO
  rd := h.rd

end

/-- **`splitEqLanes`, its tables from the image**: under `PreImg`. -/
theorem splitEqLanesImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_1083684c.offset) SplitEqLanes.PreImg SplitEqLanes.Post :=
  (_root_.X86.Pilot.splitEqLanes h).pre fun _ hm => hm.toOld

end

end X86.Pilot.SplitEqLanes

namespace X86.Pilot.ProductsTask

open X86.Sym X86.Code.F.New_call_9e4341ad
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.EndRun (and_m32 mapped_sub offE)
open X86.Pilot.FoldStateTask (mulL redL keepW frR ofN_eq toN subW lt64 shl7)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `t0`, `t1` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  eB : 512 * eOf m < 2 ^ 64
  vL : ∀ k, sOf m ≤ k → k < eOf m → 32 * k < vN m → 32 * k + 32 ≤ vN m
  kLo : 1360 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 1368
  kNw : NoWrap (T m) 1368
  cMap : Mapped m.dmem (clOf m) 40
  cNw : NoWrap (clOf m) 40
  vMap : Mapped m.dmem (vP m) (16 * vN m)
  vNw' : NoWrap (vP m) (16 * vN m)
  oMap : Mapped m.dmem (oP m) (16 * oN m)
  oNw' : NoWrap (oP m) (16 * oN m)
  uMap : Mapped m.dmem (uE m (sOf m)) (128 * (eOf m - sOf m))
  uNw : NoWrap (uE m (sOf m)) (128 * (eOf m - sOf m))
  tMap : Mapped m.dmem AccReduce.T 16
  tNw : NoWrap AccReduce.T 16
  cK : Apart (clOf m) 40 (T m) 1368
  vK : Apart (vP m) (16 * vN m) (T m) 1368
  oK : Apart (oP m) (16 * oN m) (T m) 1368
  uK : Apart (uE m (sOf m)) (128 * (eOf m - sOf m)) (T m) 1368
  tK : Apart AccReduce.T 16 (T m) 1368
  vU : Apart (vP m) (16 * vN m) (uE m (sOf m)) (128 * (eOf m - sOf m))
  oU : Apart (oP m) (16 * oN m) (uE m (sOf m)) (128 * (eOf m - sOf m))
  tU : Apart AccReduce.T 16 (uE m (sOf m)) (128 * (eOf m - sOf m))
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  eB := h.eB
  vL := h.vL
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  cMap := h.cMap
  cNw := h.cNw
  vMap := h.vMap
  vNw' := h.vNw'
  oMap := h.oMap
  oNw' := h.oNw'
  uMap := h.uMap
  uNw := h.uNw
  tMap := h.tMap
  tNw := h.tNw
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  cK := h.cK
  vK := h.vK
  oK := h.oK
  uK := h.uK
  tK := h.tK
  vU := h.vU
  oU := h.oU
  tU := h.tU

end

/-- **`productsTask`, its tables from the image**: under `PreImg`. -/
theorem productsTaskImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_9e4341ad.offset) ProductsTask.PreImg ProductsTask.Post :=
  (_root_.X86.Pilot.productsTask h).pre fun _ hm => hm.toOld

end

end X86.Pilot.ProductsTask

namespace X86.Pilot.InduceBasisTask

open X86.Sym X86.Model X86.Code.F.New_call_def13893
open X86.Pilot.EndRun (and_m32 mapped_sub)
open X86.Pilot.FieldMul (tableAddr)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `xAl`, `r0`, `r1` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  wPos : 0 < Wn m
  bB : ∀ i, sOf m ≤ i → i < eOf m → Wn m * i < bN m
  eqB : ∀ i, sOf m ≤ i → i < eOf m → ix m i + oL m i ≤ eqN m
  hiB : ∀ i, sOf m ≤ i → i < eOf m → ∀ t < tN m, i < highN m t
  loB : ∀ i, sOf m ≤ i → i < eOf m → ∀ t < tN m, ∀ k, 8 * k < oL m i → 8 * k + 8 ≤ lowN m t
  kLo : 976 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 984
  kNw : NoWrap (T m) 984
  cMap : Mapped m.dmem (clOf m) 64
  cNw : NoWrap (clOf m) 64
  oMap : Mapped m.dmem (loQ m) 8
  oNw : NoWrap (loQ m) 8
  aMap : Mapped m.dmem (lamP m) 16
  aNw : NoWrap (lamP m) 16
  hMap : Mapped m.dmem (tbQ m) 24
  hNw : NoWrap (tbQ m) 24
  dMap : Mapped m.dmem (tD m) (48 * tN m)
  dNw : NoWrap (tD m) (48 * tN m)
  lMap : ∀ t < tN m, Mapped m.dmem (lowP m t) (8 * lowN m t)
  lNw : ∀ t < tN m, NoWrap (lowP m t) (8 * lowN m t)
  gMap : ∀ t < tN m, Mapped m.dmem (highP m t) (16 * highN m t)
  gNw : ∀ t < tN m, NoWrap (highP m t) (16 * highN m t)
  qMap : Mapped m.dmem (eqP m) (16 * eqN m)
  qNw : NoWrap (eqP m) (16 * eqN m)
  bMap : Mapped m.dmem (bP m) (16 * bN m)
  bNw : NoWrap (bP m) (16 * bN m)
  xMap : Mapped m.dmem tableAddr 16
  xNw : NoWrap tableAddr 16
  rMap : Mapped m.dmem AccReduce.T 16
  rNw : NoWrap AccReduce.T 16
  kC : Apart (T m) 984 (clOf m) 64
  kO : Apart (T m) 984 (loQ m) 8
  kA : Apart (T m) 984 (lamP m) 16
  kH : Apart (T m) 984 (tbQ m) 24
  kD : Apart (T m) 984 (tD m) (48 * tN m)
  kL : ∀ t < tN m, Apart (T m) 984 (lowP m t) (8 * lowN m t)
  kG : ∀ t < tN m, Apart (T m) 984 (highP m t) (16 * highN m t)
  kQ : Apart (T m) 984 (eqP m) (16 * eqN m)
  kB : Apart (T m) 984 (bP m) (16 * bN m)
  kX : Apart (T m) 984 tableAddr 16
  kR : Apart (T m) 984 AccReduce.T 16
  -- `basis`, written, apart from what is read.
  bC : Apart (bP m) (16 * bN m) (clOf m) 64
  bO : Apart (bP m) (16 * bN m) (loQ m) 8
  bA : Apart (bP m) (16 * bN m) (lamP m) 16
  bH : Apart (bP m) (16 * bN m) (tbQ m) 24
  bD : Apart (bP m) (16 * bN m) (tD m) (48 * tN m)
  bL : ∀ t < tN m, Apart (bP m) (16 * bN m) (lowP m t) (8 * lowN m t)
  bG : ∀ t < tN m, Apart (bP m) (16 * bN m) (highP m t) (16 * highN m t)
  bQ : Apart (bP m) (16 * bN m) (eqP m) (16 * eqN m)
  bX : Apart (bP m) (16 * bN m) tableAddr 16
  bR : Apart (bP m) (16 * bN m) AccReduce.T 16
  -- What one walk reads together.
  oA : Apart (loQ m) 8 (lamP m) 16
  hD : Apart (tbQ m) 24 (tD m) (48 * tN m)
  hL : ∀ t < tN m, Apart (tbQ m) 24 (lowP m t) (8 * lowN m t)
  hG : ∀ t < tN m, Apart (tbQ m) 24 (highP m t) (16 * highN m t)
  dL : ∀ t < tN m, Apart (tD m) (48 * tN m) (lowP m t) (8 * lowN m t)
  dG : ∀ t < tN m, Apart (tD m) (48 * tN m) (highP m t) (16 * highN m t)
  lG : ∀ t < tN m, Apart (lowP m t) (8 * lowN m t) (highP m t) (16 * highN m t)
  xQ : Apart tableAddr 16 (eqP m) (16 * eqN m)
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  wPos := h.wPos
  bB := h.bB
  eqB := h.eqB
  hiB := h.hiB
  loB := h.loB
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  cMap := h.cMap
  cNw := h.cNw
  oMap := h.oMap
  oNw := h.oNw
  aMap := h.aMap
  aNw := h.aNw
  hMap := h.hMap
  hNw := h.hNw
  dMap := h.dMap
  dNw := h.dNw
  lMap := h.lMap
  lNw := h.lNw
  gMap := h.gMap
  gNw := h.gNw
  qMap := h.qMap
  qNw := h.qNw
  bMap := h.bMap
  bNw := h.bNw
  xMap := h.xMap
  xNw := h.xNw
  xAl := by aligned_from hal
  rMap := h.rMap
  rNw := h.rNw
  r0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  r1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  kC := h.kC
  kO := h.kO
  kA := h.kA
  kH := h.kH
  kD := h.kD
  kL := h.kL
  kG := h.kG
  kQ := h.kQ
  kB := h.kB
  kX := h.kX
  kR := h.kR
  bC := h.bC
  bO := h.bO
  bA := h.bA
  bH := h.bH
  bD := h.bD
  bL := h.bL
  bG := h.bG
  bQ := h.bQ
  bX := h.bX
  bR := h.bR
  oA := h.oA
  hD := h.hD
  hL := h.hL
  hG := h.hG
  dL := h.dL
  dG := h.dG
  lG := h.lG
  xQ := h.xQ

end

/-- **`induceBasisTask`, its tables from the image**: under `PreImg`. -/
theorem induceBasisTaskImg [XHostV] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.New_call_def13893.offset) InduceBasisTask.PreImg InduceBasisTask.Post :=
  (_root_.X86.Pilot.induceBasisTask h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.InduceBasisTask
