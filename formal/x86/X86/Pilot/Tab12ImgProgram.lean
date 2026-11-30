module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (12)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `ListSplit.Pre`, `GkrMsgModel.Pre`, `TransformCache.Pre`, `FieldPowers.Pre`, `LiftModel.Pre`.
-/

namespace X86.Pilot.ListSplit

open X86.Sym X86.Code.F.Statement_list_split X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section

variable [AllocModel]
variable [XHost]

/-- `Pre` with no table: `mAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 64 m
  al : (rspOf m).toNat % 16 = 8
  sp : 168 ≤ (rspOf m).toNat
  gMap : Mapped m.dmem (R 168 m) 112
  gNw : NoWrap (R 168 m) 112
  gG : Apart (R 168 m) 104 base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 64 m) (stack + 72)
  oG : Apart (outOf m) 24 base size
  oK : Apart (outOf m) 24 (R 168 m) 112
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lW : Apart GPow.loT 524288 (W 64 m) (stack + 72)
  lG : Apart GPow.loT 524288 base size
  lK : Apart GPow.loT 524288 (R 168 m) 112
  hW : Apart GPow.hiT 524288 (W 64 m) (stack + 72)
  hG : Apart GPow.hiT 524288 base size
  hK : Apart GPow.hiT 524288 (R 168 m) 112
  mW : Apart GPow.mT 8 (W 64 m) (stack + 72)
  mG : Apart GPow.mT 8 base size
  mK : Apart GPow.mT 8 (R 168 m) 112
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  stk := h.stk
  al := h.al
  sp := h.sp
  gMap := h.gMap
  gNw := h.gNw
  gG := h.gG
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  oK := h.oK
  lMap := h.lMap
  lNw := h.lNw
  hMap := h.hMap
  hNw := h.hNw
  mAt := Loaded.bytesAt h.img (by decide +kernel)
  mNw := h.mNw
  lh := h.lh
  lW := h.lW
  lG := h.lG
  lK := h.lK
  hW := h.hW
  hG := h.hG
  hK := h.hK
  mW := h.mW
  mG := h.mG
  mK := h.mK

end

/-- **`listSplit`, its tables from the image**: under `PreImg`. -/
theorem listSplitImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Statement_list_split.offset) ListSplit.PreImg ListSplit.Post :=
  (_root_.X86.Pilot.listSplit h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.ListSplit

namespace X86.Pilot.GkrMsgModel

open X86.Sym X86.Pilot.GkrMsgVal
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `t0`, `t1` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 4896 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (G m) 4896
  kNw : NoWrap (G m) 4896
  eMap : Mapped m.dmem (eqP m) 128
  eNw : NoWrap (eqP m) 128
  aMap : Mapped m.dmem (accP m) 1024
  aNw : NoWrap (accP m) 1024
  gMap : Mapped m.dmem (grpP m) 1024
  gNw : NoWrap (grpP m) 1024
  eAl : (eqP m).toNat % 32 = 0
  aAl : (accP m).toNat % 32 = 0
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  eK : Apart (eqP m) 128 (G m) 4896
  aK : Apart (accP m) 1024 (G m) 4896
  gK : Apart (grpP m) 1024 (G m) 4896
  tK : Apart T 16 (G m) 4896
  ea : Apart (eqP m) 128 (accP m) 1024
  eg : Apart (eqP m) 128 (grpP m) 1024
  ag : Apart (accP m) 1024 (grpP m) 1024
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  eMap := h.eMap
  eNw := h.eNw
  aMap := h.aMap
  aNw := h.aNw
  gMap := h.gMap
  gNw := h.gNw
  eAl := h.eAl
  aAl := h.aAl
  tMap := h.tMap
  tNw := h.tNw
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  eK := h.eK
  aK := h.aK
  gK := h.gK
  tK := h.tK
  ea := h.ea
  eg := h.eg
  ag := h.ag

end

/-- **`gkrAddMessage`, its tables from the image**: under `PreImg`. -/
theorem gkrAddMessageImg [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Gkr_add_message.offset) GkrMsgModel.PreImg GkrMsgModel.Post :=
  (_root_.X86.Pilot.gkrAddMessage h).pre fun _ hm => hm.toOld

end

end X86.Pilot.GkrMsgModel

namespace X86.Pilot.TransformCache

open X86.Sym X86.Code.F.Transform_in_cache
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `g0`, `g1` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  nn1 : 1 ≤ nnOf m
  shape : lenOf m = nnOf m * 2 ^ rOf m
  lenLt : lenOf m < 2 ^ 60
  bMap : Mapped m.dmem (blkOf m) (8 * lenOf m)
  bNw : NoWrap (blkOf m) (8 * lenOf m)
  kLo : 80 * rOf m + 88 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) (80 * rOf m + 96)
  kNw : NoWrap (F m) (80 * rOf m + 96)
  bk : Apart (blkOf m) (8 * lenOf m) (F m) (80 * rOf m + 96)
  sMap : Mapped m.dmem (selfOf m) 32
  sNw : NoWrap (selfOf m) 32
  sb : Apart (selfOf m) 32 (blkOf m) (8 * lenOf m)
  sk : Apart (selfOf m) 32 (F m) (80 * rOf m + 96)
  rows : ∀ j < rOf m, TwRow m.dmem (selfOf m) (layOf m + j) (blkOf m) (8 * lenOf m) (F m) (80 * rOf m + 96)
  gMap : Mapped m.dmem tbl 16
  gNw : NoWrap tbl 16
  gb : Apart tbl 16 (blkOf m) (8 * lenOf m)
  gk : Apart tbl 16 (F m) (80 * rOf m + 96)
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  nn1 := h.nn1
  shape := h.shape
  lenLt := h.lenLt
  bMap := h.bMap
  bNw := h.bNw
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  bk := h.bk
  sMap := h.sMap
  sNw := h.sNw
  sb := h.sb
  sk := h.sk
  rows := h.rows
  gMap := h.gMap
  gNw := h.gNw
  g0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  g1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  gb := h.gb
  gk := h.gk

end

/-- **`transformInCache`, its tables from the image**: under `PreImg`. -/
theorem transformInCacheImg [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Transform_in_cache.offset) TransformCache.PreImg TransformCache.Post :=
  (_root_.X86.Pilot.transformInCache h).pre fun _ hm => hm.toOld

end

end X86.Pilot.TransformCache

namespace X86.Pilot.FieldPowers

open X86.Sym X86.Model X86.Code.F.Field_powers X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

section

variable [AllocModel] [XHost]

/-- `Pre` with no table: `tAl` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 96 m
  n16 : 16 * nOf m ≤ 9223372036854775800
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 96 m) (stack + 104)
  oG : Apart (outOf m) 24 base size
  tMap : Mapped m.dmem FieldMul.tableAddr 16
  tNw : NoWrap FieldMul.tableAddr 16
  tW : Apart FieldMul.tableAddr 16 (W 96 m) (stack + 104)
  tO : Apart FieldMul.tableAddr 16 (outOf m) 24
  tG : Apart FieldMul.tableAddr 16 base size
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  stk := h.stk
  n16 := h.n16
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  tMap := h.tMap
  tNw := h.tNw
  tAl := by aligned_from hal
  tW := h.tW
  tO := h.tO
  tG := h.tG

end

/-- **`fieldPowers`, its tables from the image**: under `PreImg`. -/
theorem fieldPowersImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Field_powers.offset) FieldPowers.PreImg FieldPowers.Post :=
  (_root_.X86.Pilot.fieldPowers h hlibc).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.FieldPowers

namespace X86.Pilot.LiftModel

open X86.Sym X86.Model X86.Pilot.LiftWalks
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `tAl`, `t0`, `t1` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  cIx : ∀ p < patsN m, ∀ r < pcN m p, cIdx m p r < claimsN m
  cA : claimsN m ≤ aN m
  gam : ∀ c < claimsN m, eOf m ≤ gamN m c
  loNZ : ∀ i < ringsN m, eqLoN m i ≠ 0
  lenB : ∀ i < ringsN m, rLen m i ≤ eqLoN m i * eqHiN m i
  rProd : ∀ i < ringsN m, eqLoN m i * eqHiN m i < 2 ^ 64
  rEnd : ∀ i < ringsN m, rOff m i + rLen m i < 2 ^ 64
  eB : eOf m < 2 ^ 54
  kLo : 2912 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  fixed : ∀ o ∈ fixedObjs m, ObjOk m.dmem o
  var : ∀ o ∈ varObjs m, ObjOk m.dmem o
  sep : (fixedObjs m).Pairwise fun a b => Apart a.1 a.2 b.1 b.2
  varSep : ∀ o ∈ varObjs m, ∀ q ∈ fixedObjs m, Apart o.1 o.2 q.1 q.2
  pcGam : ∀ p < patsN m, ∀ c < claimsN m, Apart (pcP m p) (8 * pcN m p) (gamP m c) (16 * gamN m c)
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  cIx := h.cIx
  cA := h.cA
  gam := h.gam
  loNZ := h.loNZ
  lenB := h.lenB
  rProd := h.rProd
  rEnd := h.rEnd
  eB := h.eB
  kLo := h.kLo
  al := h.al
  df := h.df
  fixed := h.fixed
  var := h.var
  sep := h.sep
  varSep := h.varSep
  pcGam := h.pcGam
  tAl := by aligned_from hal
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)

end

/-- **`liftTask`, its tables from the image**: under `PreImg`. -/
theorem liftTaskImg [XHost] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.New_call_31.offset) LiftModel.PreImg LiftModel.Post :=
  (_root_.X86.Pilot.liftTask h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.LiftModel
