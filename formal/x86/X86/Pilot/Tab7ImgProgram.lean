module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (7)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `NttButterfly.Pre`, `GrindTask.Pre`, `AccReduce.Pre`, `XmssTh.Pre`.
-/

namespace X86.Pilot.NttButterfly

open X86.Sym X86.Code.F.Ntt_butterfly_924a78d6
open X86.Pilot.XmulXAt (mulF64 pS prod_lane0 prod_lane1)
open X86.Pilot.ReduceMap (red64 vS add_self_shl mul8_shl)
open X86.Pilot.VecLanes

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `g0`, `g1` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  nTlt : nTOf m < 2 ^ 60
  nBlt : nBOf m < 2 ^ 60
  tMap : Mapped m.dmem (TOf m) (8 * nTOf m)
  tNw : NoWrap (TOf m) (8 * nTOf m)
  bMap : Mapped m.dmem (BOf m) (8 * nBOf m)
  bNw : NoWrap (BOf m) (8 * nBOf m)
  tb : Apart (TOf m) (8 * nTOf m) (BOf m) (8 * nBOf m)
  kLo : 8 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (Fk m) 16
  kNw : NoWrap (Fk m) 16
  tk : Apart (TOf m) (8 * nTOf m) (Fk m) 16
  bk : Apart (BOf m) (8 * nBOf m) (Fk m) 16
  gMap : Mapped m.dmem tbl 16
  gNw : NoWrap tbl 16
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  nTlt := h.nTlt
  nBlt := h.nBlt
  tMap := h.tMap
  tNw := h.tNw
  bMap := h.bMap
  bNw := h.bNw
  tb := h.tb
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  tk := h.tk
  bk := h.bk
  gMap := h.gMap
  gNw := h.gNw
  g0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  g1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)

end

/-- **`nttButterfly`, its tables from the image**: under `PreImg`. -/
theorem nttButterflyImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Ntt_butterfly_924a78d6.offset) NttButterfly.PreImg NttButterfly.Post :=
  (_root_.X86.Pilot.nttButterfly h).pre fun _ hm => hm.toOld

end

end X86.Pilot.NttButterfly

namespace X86.Pilot.GrindTask

open X86.Sym X86.Code.F.New_call_6d209e4f
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `m0At`, `m0Al`, `m1At`, `m1Al` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  nb0 : nbOf m ≠ 0
  bits64 : bitsOf m < 64
  at25 : (laneOf m).toNat < 25
  kLo : 2928 ≤ (rspOf m).toNat
  df : m.df = false
  kMap : Mapped m.dmem (G m) 2936
  kNw : NoWrap (G m) 2936
  cMap : Mapped m.dmem (clOf m) 40
  cNw : NoWrap (clOf m) 40
  kc : Apart (G m) 2936 (clOf m) 40
  nMap : Mapped m.dmem (nPOf m) 8
  nNw : NoWrap (nPOf m) 8
  bMap : Mapped m.dmem (bPOf m) 8
  bNw : NoWrap (bPOf m) 8
  kn : Apart (G m) 2936 (nPOf m) 8
  kb : Apart (G m) 2936 (bPOf m) 8
  nb : Apart (nPOf m) 8 (bPOf m) 8
  on : Apart (outR m) (16 * (eOf m - sOf m)) (nPOf m) 8
  ob : Apart (outR m) (16 * (eOf m - sOf m)) (bPOf m) 8
  caps : (capsOf m).Pairwise fun x y => Apart x.1 x.2 y.1 y.2
  capsMap : AllOf (fun x : BitVec 64 × Nat => Mapped m.dmem x.1 x.2 ∧ NoWrap x.1 x.2) (capsOf m)
  tMap : Mapped m.dmem (tplOf m) 200
  tNw : NoWrap (tplOf m) 200
  kt : Apart (G m) 2936 (tplOf m) 200
  ot : Apart (outR m) (16 * (eOf m - sOf m)) (tplOf m) 200
  rcNw : NoWrap (tbl rcL) 192
  m0Nw : NoWrap (tbl m0L) 32
  m1Nw : NoWrap (tbl m1L) 32
  kRc : Apart (G m) 2936 (tbl rcL) 192
  kM0 : Apart (G m) 2936 (tbl m0L) 32
  kM1 : Apart (G m) 2936 (tbl m1L) 32
  oRc : Apart (outR m) (16 * (eOf m - sOf m)) (tbl rcL) 192
  oM0 : Apart (outR m) (16 * (eOf m - sOf m)) (tbl m0L) 32
  oM1 : Apart (outR m) (16 * (eOf m - sOf m)) (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  nb0 := h.nb0
  bits64 := h.bits64
  at25 := h.at25
  kLo := h.kLo
  df := h.df
  kMap := h.kMap
  kNw := h.kNw
  cMap := h.cMap
  cNw := h.cNw
  kc := h.kc
  nMap := h.nMap
  nNw := h.nNw
  bMap := h.bMap
  bNw := h.bNw
  kn := h.kn
  kb := h.kb
  nb := h.nb
  on := h.on
  ob := h.ob
  caps := h.caps
  capsMap := h.capsMap
  tMap := h.tMap
  tNw := h.tNw
  kt := h.kt
  ot := h.ot
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  m0At := Loaded.bytesAt h.img (by decide +kernel)
  m0Nw := h.m0Nw
  m0Al := by aligned_from hal
  m1At := Loaded.bytesAt h.img (by decide +kernel)
  m1Nw := h.m1Nw
  m1Al := by aligned_from hal
  kRc := h.kRc
  kM0 := h.kM0
  kM1 := h.kM1
  oRc := h.oRc
  oM0 := h.oM0
  oM1 := h.oM1
  rcM0 := h.rcM0
  rcM1 := h.rcM1
  m0M1 := h.m0M1

end

/-- **`grindTask`, its tables from the image**: under `PreImg`. -/
theorem grindTaskImg [XHostV] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.New_call_6d209e4f.offset) GrindTask.PreImg GrindTask.Post :=
  (_root_.X86.Pilot.grindTask h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.GrindTask

namespace X86.Pilot.AccReduce

open X86.Sym X86.Code.F.Reduce_52eedc55
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `t0`, `t1` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  aMap : Mapped m.dmem (accOf m) 256
  aNw : NoWrap (accOf m) 256
  oMap : Mapped m.dmem (outOf m) 128
  oNw : NoWrap (outOf m) 128
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  aAl : (accOf m).toNat % 32 = 0
  oAl : (outOf m).toNat % 32 = 0
  ao : Apart (accOf m) 256 (outOf m) 128
  ak : Apart (accOf m) 256 (rspOf m) 8
  aT : Apart (accOf m) 256 T 16
  oK : Apart (outOf m) 128 (rspOf m) 8
  oT : Apart (outOf m) 128 T 16
  kT : Apart (rspOf m) 8 T 16
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  aMap := h.aMap
  aNw := h.aNw
  oMap := h.oMap
  oNw := h.oNw
  kMap := h.kMap
  kNw := h.kNw
  tMap := h.tMap
  tNw := h.tNw
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  aAl := h.aAl
  oAl := h.oAl
  ao := h.ao
  ak := h.ak
  aT := h.aT
  oK := h.oK
  oT := h.oT
  kT := h.kT

end

/-- **`accReduce`, its tables from the image**: under `PreImg`. -/
theorem accReduceImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Reduce_52eedc55.offset) AccReduce.PreImg AccReduce.Post :=
  (_root_.X86.Pilot.accReduce h).pre fun _ hm => hm.toOld

end

end X86.Pilot.AccReduce

namespace X86.Pilot.XmssTh

open X86.Sym X86.Model.Keccak X86.Code.F.Hash_th_f3ef5305
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.HasherModel

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : 1296 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1304
  fNw : NoWrap (F m) 1304
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 16
  oNw : NoWrap (outOf m) 16
  oF : Apart (outOf m) 16 (F m) 1304
  pMap : Mapped m.dmem (HashHasher.ppOf m) 16
  pLt : (HashHasher.ppOf m).toNat + 16 < 2 ^ 64
  pF : Apart (HashHasher.ppOf m) 16 (F m) 1304
  tMap : Mapped m.dmem (HashHasher.twOf m) 10
  tNw : NoWrap (HashHasher.twOf m) 10
  tF : Apart (HashHasher.twOf m) 10 (F m) 1304
  mMap : Mapped m.dmem (plOf m) (plLen m)
  mLt : (plOf m).toNat + plLen m < 2 ^ 64
  mF : Apart (plOf m) (plLen m) (F m) 1304
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 1304
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  al := h.al
  df := h.df
  oMap := h.oMap
  oNw := h.oNw
  oF := h.oF
  pMap := h.pMap
  pLt := h.pLt
  pF := h.pF
  tMap := h.tMap
  tNw := h.tNw
  tF := h.tF
  mMap := h.mMap
  mLt := h.mLt
  mF := h.mF
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcF := h.rcF

end

/-- **`xmssTh`, its tables from the image**: under `PreImg`. -/
theorem xmssThImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_th_f3ef5305.offset) XmssTh.PreImg XmssTh.Post :=
  (_root_.X86.Pilot.xmssTh h).pre fun _ hm => hm.toOld

end

end X86.Pilot.XmssTh
