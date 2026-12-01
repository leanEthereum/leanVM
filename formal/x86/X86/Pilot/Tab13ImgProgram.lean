module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (13)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `NC33Model.Pre`, `LeavesModel.Pre`, `MessageModel.Pre`.
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.XmulXAt (hAt xAt tz mulF64)
open X86.Pilot.XmulXAtF128 (hAt2 xAt2)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `r0`, `r1` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  eB : 8 * eOf m < 2 ^ 64
  sNz : Sn m ≠ 0
  s8 : Sn m % 8 = 0
  kLo : 1376 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 1376
  kNw : NoWrap (T m) 1376
  cMap : Mapped m.dmem (clOf m) 40
  cNw : NoWrap (clOf m) 40
  cK : Apart (clOf m) 40 (T m) 1376
  pMap : Mapped m.dmem (spP m) 8
  pNw : NoWrap (spP m) 8
  pK : Apart (spP m) 8 (T m) 1376
  pL : Apart (spP m) 8 (lnP m) 40
  lMap : Mapped m.dmem (lnP m) 40
  lNw : NoWrap (lnP m) 40
  lK : Apart (lnP m) 40 (T m) 1376
  aMap : Mapped m.dmem (alP m) 128
  aNw : NoWrap (alP m) 128
  aK : Apart (alP m) 128 (T m) 1376
  aAl : (alP m).toNat % 32 = 0
  bMap : Mapped m.dmem (beP m) 128
  bNw : NoWrap (beP m) 128
  bK : Apart (beP m) 128 (T m) 1376
  bAl : (beP m).toNat % 32 = 0
  oMap : Mapped m.dmem (oA m) (oN m)
  oNw : NoWrap (oA m) (oN m)
  oK : Apart (oA m) (oN m) (T m) 1376
  oC : Apart (oA m) (oN m) (clOf m) 40
  oP : Apart (oA m) (oN m) (spP m) 8
  oL : Apart (oA m) (oN m) (lnP m) 40
  oAl : Apart (oA m) (oN m) (alP m) 128
  oB : Apart (oA m) (oN m) (beP m) 128
  oV : Apart (oA m) (oN m) (vP m) (vN m)
  oX : Apart (oA m) (oN m) XT 1536
  oR : Apart (oA m) (oN m) AccReduce.T 16
  vMap : Mapped m.dmem (vP m) (vN m)
  vNw : NoWrap (vP m) (vN m)
  vK : Apart (vP m) (vN m) (T m) 1376
  vX : Apart (vP m) (vN m) XT 1536
  xMap : Mapped m.dmem XT 1536
  xNw : NoWrap XT 1536
  xK : Apart XT 1536 (T m) 1376
  x8 : 8 ≤ XT.toNat
  rMap : Mapped m.dmem AccReduce.T 16
  rNw : NoWrap AccReduce.T 16
  rK : Apart AccReduce.T 16 (T m) 1376
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  eB := h.eB
  sNz := h.sNz
  s8 := h.s8
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  cMap := h.cMap
  cNw := h.cNw
  cK := h.cK
  pMap := h.pMap
  pNw := h.pNw
  pK := h.pK
  pL := h.pL
  lMap := h.lMap
  lNw := h.lNw
  lK := h.lK
  aMap := h.aMap
  aNw := h.aNw
  aK := h.aK
  aAl := h.aAl
  bMap := h.bMap
  bNw := h.bNw
  bK := h.bK
  bAl := h.bAl
  oMap := h.oMap
  oNw := h.oNw
  oK := h.oK
  oC := h.oC
  oP := h.oP
  oL := h.oL
  oAl := h.oAl
  oB := h.oB
  oV := h.oV
  oX := h.oX
  oR := h.oR
  vMap := h.vMap
  vNw := h.vNw
  vK := h.vK
  vX := h.vX
  xMap := h.xMap
  xNw := h.xNw
  xK := h.xK
  x8 := h.x8
  rMap := h.rMap
  rNw := h.rNw
  rK := h.rK
  r0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  r1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)

end

/-- **`foldTask`, its tables from the image**: under `PreImg`. -/
theorem foldTaskImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_e2812849.offset) NC33Model.PreImg NC33Model.Post :=
  (_root_.X86.Pilot.foldTask h).pre fun _ hm => hm.toOld

end

end X86.Pilot.NC33Model

namespace X86.Pilot.LeavesModel

open X86.Sym X86.Pilot.LeavesWalks
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.XmulXAt (mulF64)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `onAt`, `gAt`, `p3At`, `p4At`, `r0`, `r1`, `mAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 1104 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 1112
  kNw : NoWrap (T m) 1112
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sMap : Mapped m.dmem (selfP m) 64
  sNw : NoWrap (selfP m) 64
  oMap : Mapped m.dmem (outP m) 128
  oNw : NoWrap (outP m) 128
  onNw : NoWrap onesT 128
  gNw : NoWrap gT 16
  p3Nw : NoWrap p3T 4
  p4Nw : NoWrap p4T 4
  rMap : Mapped m.dmem AccReduce.T 16
  rNw : NoWrap AccReduce.T 16
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mNw : NoWrap GPow.mT 8
  /-- The fixed regions, pairwise apart: the stack, `self`, the result, `ONES`, `G_SPILL`, `G_POWERS`' halves,
  `reduce`'s `G_SPILL`, `g_pow`'s tables and matrix. -/
  sep : [(T m, 1112), (selfP m, 64), (outP m, 128), (onesT, 128), (gT, 16), (p3T, 4), (p4T, 4), (AccReduce.T, 16),
    (GPow.loT, 524288), (GPow.hiT, 524288), (GPow.mT, 8)].Pairwise fun a b => Apart a.1 a.2 b.1 b.2
  terms : zN m < rowsN m → ∀ t < termsN m, TermOk m t
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  al := h.al
  df := h.df
  sMap := h.sMap
  sNw := h.sNw
  oMap := h.oMap
  oNw := h.oNw
  onAt := Loaded.bytesAt h.img (by decide +kernel)
  onNw := h.onNw
  gAt := Loaded.bytesAt h.img (by decide +kernel)
  gNw := h.gNw
  p3At := Loaded.bytesAt h.img (by decide +kernel)
  p3Nw := h.p3Nw
  p4At := Loaded.bytesAt h.img (by decide +kernel)
  p4Nw := h.p4Nw
  rMap := h.rMap
  rNw := h.rNw
  r0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  r1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  lMap := h.lMap
  lNw := h.lNw
  hMap := h.hMap
  hNw := h.hNw
  mAt := Loaded.bytesAt h.img (by decide +kernel)
  mNw := h.mNw
  sep := h.sep
  terms := h.terms

end

/-- **`leaves`, its tables from the image**: under `PreImg`. -/
theorem leavesImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Leaves_4f5325c5.offset) LeavesModel.PreImg LeavesModel.Post :=
  (_root_.X86.Pilot.leaves h).pre fun _ hm => hm.toOld

end

end X86.Pilot.LeavesModel

namespace X86.Pilot.MessageModel

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `t0`, `t1` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 2224 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 2232
  kNw : NoWrap (T m) 2232
  df : m.df = false
  oMap : Mapped m.dmem (outE m (sOf m)) (48 * (eOf m - sOf m))
  oNw : NoWrap (outE m (sOf m)) (48 * (eOf m - sOf m))
  oK : Apart (outE m (sOf m)) (48 * (eOf m - sOf m)) (T m) 2232
  cl : Ro m (clOf m) 40
  nC : Ro m (cw m 8) 8
  bC : Ro m (cw m 16) 8
  svC : Ro m (svP m) 24
  chC : Ro m (sv m 0) 8
  vC : Ro m (sv m 8) 8
  fC : Ro m (fP m) 72
  wC : Ro m (fw m 0) 8
  pC : Ro m (fw m 56) 8
  eC : Ro m (endsP m) 2
  lo : Ro m (lowsP m) (128 * lowsN m)
  hi : Ro m (highsP m) (128 * highsN m)
  eq : Ro m (eqP m) (16 * eqN m)
  tb : Ro m TB 16
  nb : Apart (cw m 8) 8 (cw m 16) 8
  sch : Apart (svP m) 24 (sv m 0) 8
  svv : Apart (svP m) 24 (sv m 8) 8
  chv : Apart (sv m 0) 8 (sv m 8) 8
  svf : Apart (svP m) 24 (fP m) 72
  svw : Apart (svP m) 24 (fw m 0) 8
  fwd : Apart (fP m) 72 (fw m 0) 8
  fpe : Apart (fP m) 72 (fw m 56) 8
  fe : Apart (fP m) 72 (endsP m) 2
  qf : Apart (eqP m) (16 * eqN m) (fP m) 72
  qe : Apart (eqP m) (16 * eqN m) (endsP m) 2
  lh : Apart (lowsP m) (128 * lowsN m) (highsP m) (128 * highsN m)
  bk : bkW m ≠ 0
  odd : wd m % 2 = 1
  wl : wd m * vecs m ≤ lowsN m
  wh : wd m * vecs m ≤ highsN m
  pe : per m * vecs m ≤ eqN m
  la : (lowsP m).toNat % 32 = 0
  ha : (highsP m).toNat % 32 = 0
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  df := h.df
  oMap := h.oMap
  oNw := h.oNw
  oK := h.oK
  cl := h.cl
  nC := h.nC
  bC := h.bC
  svC := h.svC
  chC := h.chC
  vC := h.vC
  fC := h.fC
  wC := h.wC
  pC := h.pC
  eC := h.eC
  lo := h.lo
  hi := h.hi
  eq := h.eq
  tb := h.tb
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  nb := h.nb
  sch := h.sch
  svv := h.svv
  chv := h.chv
  svf := h.svf
  svw := h.svw
  fwd := h.fwd
  fpe := h.fpe
  fe := h.fe
  qf := h.qf
  qe := h.qe
  lh := h.lh
  bk := h.bk
  odd := h.odd
  wl := h.wl
  wh := h.wh
  pe := h.pe
  la := h.la
  ha := h.ha

end

/-- **`messageTask`, its tables from the image**: under `PreImg`. -/
theorem messageTaskImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_9c1f59df.offset) MessageModel.PreImg MessageModel.Post :=
  (_root_.X86.Pilot.messageTask h).pre fun _ hm => hm.toOld

end

end X86.Pilot.MessageModel
