module

public import X86.Pilot.SweepMProgram
public import X86.Pilot.SweepN39Program
public import X86.Pilot.SweepNProgram
public import X86.Pilot.SweepOProgram
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (18)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `Padding.Pre`, `NC39Model.Pre`, `AddScalar.Pre`, `MapSums.Pre`.
-/

namespace X86.Pilot.Padding

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Pilot.ExtKit
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)

@[expose] public section

section

variable [AllocModel] [XHostV]

/-- `Pre` with no table: `nAt`, `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  t6 : tOf m < 6
  sp : stack + 1192 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 1200)
  wNw : NoWrap (W m) (stack + 1200)
  wG : Apart (W m) (stack + 1200) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 1200)
  oG : Apart (outOf m) 24 base size
  nMap : Mapped m.dmem (tbl nL) 48
  nNw : NoWrap (tbl nL) 48
  nW : Apart (tbl nL) 48 (W m) (stack + 1200)
  rcNw : NoWrap (tbl rcL) 192
  rcW : Apart (tbl rcL) 192 (W m) (stack + 1200)
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  t6 := h.t6
  sp := h.sp
  al := h.al
  wMap := h.wMap
  wNw := h.wNw
  wG := h.wG
  df := h.df
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  nMap := h.nMap
  nNw := h.nNw
  nW := h.nW
  nAt := ImageFacts2.wordsI h.img (by decide +kernel)
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcW := h.rcW

end

/-- **`tablePadding`, its tables from the image**: under `PreImg`. -/
theorem tablePaddingImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Padding_979ccbd7.offset) Padding.PreImg Padding.Post :=
  (_root_.X86.Pilot.tablePadding h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.Padding

namespace X86.Pilot.NC39Model

open X86.Sym X86.Model X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Alloc X86.AllocModel

@[expose] public section

section

variable [AllocModel]
variable [XHostV]

/-- `Pre` with no table: `tAl` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  sp : stack + 400 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (T m) (stack + 408)
  kNw : NoWrap (T m) (stack + 408)
  kG : Apart (T m) (stack + 408) base size
  df : m.df = false
  oMap : Mapped m.dmem (outE m (sOf m)) (24 * (eOf m - sOf m))
  oNw : NoWrap (outE m (sOf m)) (24 * (eOf m - sOf m))
  oK : Apart (outE m (sOf m)) (24 * (eOf m - sOf m)) (T m) (stack + 408)
  oG : Apart (outE m (sOf m)) (24 * (eOf m - sOf m)) base size
  cl : Ro m (clOf m) 40
  pC : Ro m (pP m) 16
  nC : Ro m (ntP m) 8
  bC : Ro m (bkP m) 8
  fC : Ro m (fc m) 40
  rC : Ro m (rowsP m) 8
  hC : Ro m (hP m) 24
  lbC : Ro m (lbP m) 1
  cC : Ro m (cP m) 16
  lC : Ro m (lP m) 24
  colC : Ro m (colP m) (16 * colL m)
  colsC : ∀ t < colL m, Ro m (cpt m t) (8 * clt m t)
  loC : Ro m (loP m) (16 * loL m)
  hiC : Ro m (hiP m) (16 * hiL m)
  tC : Ro m FieldMul.tableAddr 16
  nb : Apart (ntP m) 8 (bkP m) 8
  rh : Apart (rowsP m) 8 (hP m) 24
  rf : Apart (rowsP m) 8 (fc m) 40
  hf : Apart (hP m) 24 (fc m) 40
  lbc : Apart (lbP m) 1 (cP m) 16
  coll : Apart (colP m) (16 * colL m) (lP m) 24
  colh : Apart (colP m) (16 * colL m) (hP m) 24
  colhi : Apart (colP m) (16 * colL m) (hiP m) (16 * hiL m)
  lh : Apart (lP m) 24 (hP m) 24
  lhi : Apart (lP m) 24 (hiP m) (16 * hiL m)
  hhi : Apart (hP m) 24 (hiP m) (16 * hiL m)
  loc : ∀ t < colL m, Apart (loP m) (16 * loL m) (cpt m t) (8 * clt m t)
  loh : Apart (loP m) (16 * loL m) (hP m) 24
  lohi : Apart (loP m) (16 * loL m) (hiP m) (16 * hiL m)
  ch : ∀ t < colL m, Apart (cpt m t) (8 * clt m t) (hP m) 24
  chi : ∀ t < colL m, Apart (cpt m t) (8 * clt m t) (hiP m) (16 * hiL m)
  bk : bkW m ≠ 0
  n16 : 16 * nA m ≤ 9223372036854775800
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  sp := h.sp
  al := h.al
  kMap := h.kMap
  kNw := h.kNw
  kG := h.kG
  df := h.df
  oMap := h.oMap
  oNw := h.oNw
  oK := h.oK
  oG := h.oG
  cl := h.cl
  pC := h.pC
  nC := h.nC
  bC := h.bC
  fC := h.fC
  rC := h.rC
  hC := h.hC
  lbC := h.lbC
  cC := h.cC
  lC := h.lC
  colC := fun _ => h.colC
  colsC := fun t ht _ => h.colsC t ht
  loC := h.loC
  hiC := h.hiC
  tC := h.tC
  tAl := by aligned_from hal
  nb := h.nb
  rh := h.rh
  rf := h.rf
  hf := h.hf
  lbc := h.lbc
  coll := h.coll
  colh := h.colh
  colhi := fun _ => h.colhi
  lh := h.lh
  lhi := h.lhi
  hhi := h.hhi
  loc := fun t ht _ => h.loc t ht
  loh := h.loh
  lohi := h.lohi
  ch := h.ch
  chi := fun t ht _ => h.chi t ht
  bk := h.bk
  n16 := h.n16

end

/-- **`eqSumsTask`, its tables from the image**: under `PreImg`. -/
theorem eqSumsTaskImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.New_call_08289a04.offset) NC39Model.PreImg NC39Model.Post :=
  (eqSumsTask h hlibc).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.NC39Model

namespace X86.Pilot.AddScalar

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit
open X86.Model.Keccak
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section

variable [AllocModel] [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 384 m
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n5 : FsAbsorb.nOf m ≤ 5
  sM : Mapped m.dmem (selfOf m) 256
  sN : NoWrap (selfOf m) 256
  sG : Apart (selfOf m) 256 base size
  sW : Apart (selfOf m) 256 (W 384 m) (stack + 392)
  vec : VecAt m.dmem (vOf m) 16
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (W 384 m) (stack + 392)
  bS : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (selfOf m) 232
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 232
  rcW : Apart (tbl rcL) 192 (W 384 m) (stack + 392)
  fit : lenM m = capM m → ncap 16 (capM m) * 16 ≤ 2 ^ 63 - 8
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  stk := h.stk
  al := h.al
  ground := h.ground
  n5 := h.n5
  sM := h.sM
  sN := h.sN
  sG := h.sG
  sW := h.sW
  vec := h.vec
  bW := h.bW
  bS := h.bS
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcS := h.rcS
  rcW := h.rcW
  fit := h.fit

end

/-- **`proverAddScalar`, its tables from the image**: under `PreImg`. -/
theorem proverAddScalarImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_scalar_364b598d.offset) AddScalar.PreImg AddScalar.Post :=
  (_root_.X86.Pilot.proverAddScalar h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.AddScalar

namespace X86.Pilot.MapSums

open X86.Sym X86.Cfg X86.Pilot.MapSumsWalks X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `t1At`, `t1Al`, `t2At` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  sp : 6472 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  fMap : Mapped m.dmem (Fb m) 6480
  fNw : NoWrap (Fb m) 6480
  mMap : Mapped m.dmem (mapsA m) (128 * nOf m)
  mNw : NoWrap (mapsA m) (128 * nOf m)
  wMap : Mapped m.dmem (wordsA m) (8 * lenOf m)
  wNw : NoWrap (wordsA m) (8 * lenOf m)
  oMap : Mapped m.dmem (outA m) 1024
  oNw : NoWrap (outA m) 1024
  mF : Apart (mapsA m) (128 * nOf m) (Fb m) 6480
  wF : Apart (wordsA m) (8 * lenOf m) (Fb m) 6480
  oF : Apart (outA m) 1024 (Fb m) 6480
  mW : Apart (mapsA m) (128 * nOf m) (wordsA m) (8 * lenOf m)
  mO : Apart (mapsA m) (128 * nOf m) (outA m) 1024
  wO : Apart (wordsA m) (8 * lenOf m) (outA m) 1024
  sPos : 0 < sOf m
  s32 : sOf m < 2 ^ 32
  l32 : lenOf m < 2 ^ 32
  inb : 0 < nOf m → sOf m * (nOf m - 1) + 8 ≤ lenOf m
  t1Nw : NoWrap TransposeBytes.T1 32
  t1F : Apart TransposeBytes.T1 32 (Fb m) 6480
  t1O : Apart TransposeBytes.T1 32 (outA m) 1024
  t2Nw : NoWrap TransposeBytes.T2 8
  t2F : Apart TransposeBytes.T2 8 (Fb m) 6480
  t2O : Apart TransposeBytes.T2 8 (outA m) 1024
  t12 : Apart TransposeBytes.T1 32 TransposeBytes.T2 8
  df : m.df = false
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  sp := h.sp
  al := h.al
  fMap := h.fMap
  fNw := h.fNw
  mMap := h.mMap
  mNw := h.mNw
  wMap := h.wMap
  wNw := h.wNw
  oMap := h.oMap
  oNw := h.oNw
  mF := h.mF
  wF := h.wF
  oF := h.oF
  mW := h.mW
  mO := h.mO
  wO := h.wO
  sPos := h.sPos
  s32 := h.s32
  l32 := h.l32
  inb := h.inb
  t1At := Loaded.bytesAt h.img (by decide +kernel)
  t1Nw := h.t1Nw
  t1Al := by aligned_from hal
  t1F := h.t1F
  t1O := h.t1O
  t2At := Loaded.bytesAt h.img (by decide +kernel)
  t2Nw := h.t2Nw
  t2F := h.t2F
  t2O := h.t2O
  t12 := h.t12
  df := h.df

end

/-- **`mapSums`, its tables from the image**: under `PreImg`. -/
theorem mapSumsImg [XHostV] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Kernels_map_sums_ea3dd269.offset) MapSums.PreImg MapSums.Post :=
  (_root_.X86.Pilot.mapSums h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.MapSums
