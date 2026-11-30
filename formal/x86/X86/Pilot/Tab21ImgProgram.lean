module

public import X86.Pilot.SweepUProgram
public import X86.Pilot.SweepWCProgram
public import X86.Pilot.SweepY3Program
public import X86.Pilot.WhirCommitPCProgram
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (21)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `NC38.Pre`, `WhirCommit.Pre`, `FI3.Pre`.
-/

namespace X86.Pilot.NC38

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_38 X86.Pilot.NC38Walks
open X86.Pilot.LayerMulAdd (mulE tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `t0`, `t1`, `tAl` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 16 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) 24
  kNw : NoWrap (F m) 24
  cMap : Mapped m.dmem (clo m) 24
  cNw : NoWrap (clo m) 24
  cK : Apart (clo m) 24 (F m) 24
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  kT : Apart (F m) 24 T 16
  cT : Apart (clo m) 24 T 16
  ahMap : Mapped m.dmem (aH m) 24
  ahNw : NoWrap (aH m) 24
  ahK : Apart (aH m) 24 (F m) 24
  bhMap : Mapped m.dmem (bH m) 24
  bhNw : NoWrap (bH m) 24
  bhK : Apart (bH m) 24 (F m) 24
  ab : Apart (aH m) 24 (bH m) 24
  aMap : Mapped m.dmem (aP m) (16 * aLen m)
  aNw : NoWrap (aP m) (16 * aLen m)
  aK : Apart (aP m) (16 * aLen m) (F m) 24
  aA : Apart (aP m) (16 * aLen m) (aH m) 24
  aB : Apart (aP m) (16 * aLen m) (bH m) 24
  bMap : Mapped m.dmem (bP m) (16 * bLen m)
  bNw : NoWrap (bP m) (16 * bLen m)
  bK : Apart (bP m) (16 * bLen m) (F m) 24
  oMap : Mapped m.dmem (outOf m) (16 * (eOf m - sOf m))
  oNw : NoWrap (outOf m) (16 * (eOf m - sOf m))
  oK : Apart (outOf m) (16 * (eOf m - sOf m)) (F m) 24
  oA : Apart (outOf m) (16 * (eOf m - sOf m)) (aH m) 24
  oB : Apart (outOf m) (16 * (eOf m - sOf m)) (bH m) 24
  oAd : Apart (outOf m) (16 * (eOf m - sOf m)) (aP m) (16 * aLen m)
  oBd : Apart (outOf m) (16 * (eOf m - sOf m)) (bP m) (16 * bLen m)
  aIdx : ∀ i, sOf m ≤ i → i < eOf m → i / 1024 < aLen m
  bnz : bLen m ≠ 0
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  cMap := h.cMap
  cNw := h.cNw
  cK := h.cK
  tMap := h.tMap
  tNw := h.tNw
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  tAl := by aligned_from hal
  kT := h.kT
  cT := h.cT
  ahMap := h.ahMap
  ahNw := h.ahNw
  ahK := h.ahK
  bhMap := h.bhMap
  bhNw := h.bhNw
  bhK := h.bhK
  ab := h.ab
  aMap := h.aMap
  aNw := h.aNw
  aK := h.aK
  aA := h.aA
  aB := h.aB
  bMap := h.bMap
  bNw := h.bNw
  bK := h.bK
  oMap := h.oMap
  oNw := h.oNw
  oK := h.oK
  oA := h.oA
  oB := h.oB
  oAd := h.oAd
  oBd := h.oBd
  aIdx := h.aIdx
  bnz := h.bnz

end

/-- **`newCall38`, its tables from the image**: under `PreImg`. -/
theorem newCall38Img [XHost] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.New_call_38.offset) NC38.PreImg NC38.Post :=
  (_root_.X86.Pilot.newCall38 h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.NC38

namespace X86.Pilot.WhirCommit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.HashManyCall
open X86.Pilot.KeccakF (tbl)

@[expose] public section

section

variable [XHost] [AllocModel]

/-- `Pre` with no table: `ivAt`, `zAt` from the loaded image. -/
structure PreImg (SX : Nat) (m : MachineData) : Prop where
  sp : SX + 1128 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W SX m) (SX + 1152)
  wNw : NoWrap (W SX m) (SX + 1152)
  wG : Apart (W SX m) (SX + 1152) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 64
  oNw : NoWrap (outOf m) 64
  oW : Apart (outOf m) 64 (W SX m) (SX + 1152)
  oG : Apart (outOf m) 64 base size
  mMap : Mapped m.dmem (msgP m) (8 * mlOf m)
  mNw : NoWrap (msgP m) (8 * mlOf m)
  mW : Apart (msgP m) (8 * mlOf m) (W SX m) (SX + 1152)
  mG : Apart (msgP m) (8 * mlOf m) base size
  mO : Apart (msgP m) (8 * mlOf m) (outOf m) 64
  rw0 : 0 < (argsOf m).rw
  rwl : (argsOf m).rw ≤ (argsOf m).lw
  lirl : (argsOf m).lir ≤ (argsOf m).ld
  ml : (argsOf m).ml = (argsOf m).rw * 2 ^ ((argsOf m).ld - (argsOf m).lir)
  bnd : 64 * (argsOf m).lw * 2 ^ (argsOf m).ld < 2 ^ 63
  tabs : Tabs m.dmem
  tW : TabsAp (W SX m) (SX + 1152)
  tO : TabsAp (outOf m) 64
  tG : TabsAp base size
  ivNw : NoWrap F64Inv.T 128
  ivW : Apart F64Inv.T 128 (W SX m) (SX + 1152)
  ivO : Apart F64Inv.T 128 (outOf m) 64
  ivG : Apart F64Inv.T 128 base size
  zNw : NoWrap (tbl zsL) 200
  zW : Apart (tbl zsL) 200 (W SX m) (SX + 1152)
  zO : Apart (tbl zsL) 200 (outOf m) 64
  zG : Apart (tbl zsL) 200 base size
  img : X86.Code.ImageLoaded m
  imgSep : ImgSep SX m
  lir1 : 1 ≤ (argsOf m).lir

theorem PreImg.toOld {SX : Nat} {m : MachineData} (h : PreImg SX m) : Pre SX m where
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
  mMap := h.mMap
  mNw := h.mNw
  mW := h.mW
  mG := h.mG
  mO := h.mO
  rw0 := h.rw0
  rwl := h.rwl
  lirl := h.lirl
  ml := h.ml
  bnd := h.bnd
  tabs := h.tabs
  tW := h.tW
  tO := h.tO
  tG := h.tG
  ivAt := Loaded.bytesAt h.img (by decide +kernel)
  ivNw := h.ivNw
  ivW := h.ivW
  ivO := h.ivO
  ivG := h.ivG
  zAt := Loaded.bytesAt h.img (by decide +kernel)
  zNw := h.zNw
  zW := h.zW
  zO := h.zO
  zG := h.zG
  img := h.img
  imgSep := h.imgSep
  lir1 := h.lir1

end

/-- **`whirCommitWords`, its tables from the image**: under `PreImg`. -/
theorem whirCommitWordsImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {SX : Nat} (hSX : 296 ≤ SX)
    (hb : WhirCommit.PBOk SX X86.Code.F.Whir_commit_words.offset)
    (hc : WhirCommit.PCOk SX X86.Code.F.Whir_commit_words.offset)
    (hd : WhirCommit.PDOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.PreImg SX) (WhirCommit.Post SX) :=
  (_root_.X86.Pilot.whirCommitWords h hSX hb hc hd).pre fun _ hm => hm.toOld

/-- **`whirCommitWordsPC`, its tables from the image**: under `PreImg`. -/
theorem whirCommitWordsPCImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {SX : Nat} (hSX : 296 ≤ SX)
    (hb : WhirCommit.PBOk SX X86.Code.F.Whir_commit_words.offset)
    (hd : WhirCommit.PDOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.PreImg SX) (WhirCommit.Post SX) :=
  (_root_.X86.Pilot.whirCommitWordsPC h hSX hb hd).pre fun _ hm => hm.toOld

end

end X86.Pilot.WhirCommit

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_3 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

section

variable [AllocModel]
variable [XHost]

/-- `Pre` with no table: `jt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  d24 : (eOf m - qOf m).toNat % 24 = 0
  n32 : 32 * nOf m ≤ 9223372036854775800
  qNw : NoWrap (qOf m) (24 * nOf m)
  len : (csOf m).length = nOf m
  dec : ∀ i (h : i < (csOf m).length), CAt m.dmem (Zf m) (qOf m + BitVec.ofNat 64 (24 * i)) (csOf m)[i]
  iMap : Mapped m.dmem (itOf m) 24
  iNw : NoWrap (itOf m) 24
  iF : Apart (itOf m) 24 (F m) (nF m + 8)
  iG : Apart (itOf m) 24 base size
  io : Apart (itOf m) 24 (outOf m) 24
  cMap : Mapped m.dmem (cpOf m) 8
  cNw : NoWrap (cpOf m) 8
  cF : Apart (cpOf m) 8 (F m) (nF m + 8)
  cG : Apart (cpOf m) 8 base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oF : Apart (outOf m) 24 (F m) (nF m + 8)
  oG : Apart (outOf m) 24 base size
  kLo : nF m ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) (nF m + 8)
  kNw : NoWrap (F m) (nF m + 8)
  kG : Apart (F m) (nF m + 8) base size
  df : m.df = false
  jMap : Mapped m.dmem Coord.jtT 40
  jNw : NoWrap Coord.jtT 40
  jk : Apart Coord.jtT 40 (F m) (nF m + 8)
  jG : Apart Coord.jtT 40 base size
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  d24 := h.d24
  n32 := h.n32
  qNw := h.qNw
  len := h.len
  dec := h.dec
  iMap := h.iMap
  iNw := h.iNw
  iF := h.iF
  iG := h.iG
  io := h.io
  cMap := h.cMap
  cNw := h.cNw
  cF := h.cF
  cG := h.cG
  oMap := h.oMap
  oNw := h.oNw
  oF := h.oF
  oG := h.oG
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  kG := h.kG
  df := h.df
  jMap := h.jMap
  jNw := h.jNw
  jt := ImageFacts2.jtI h.img Coord.jtLab (by decide +kernel)
  jk := h.jk
  jG := h.jG

end

/-- **`fromIterCoord`, its tables from the image**: under `PreImg`. -/
theorem fromIterCoordImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_iter_3.offset) FI3.PreImg FI3.Post :=
  (_root_.X86.Pilot.fromIterCoord h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.FI3
