module

public import X86.Pilot.Program
public import X86.Pilot.SampleVecProgram
public import X86.Pilot.SweepDisp3Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (15)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `NC5Model.Pre`, `SampleVec.Pre`, `FoldDisp.Pre`.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `mAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 1344 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 1352
  kNw : NoWrap (T m) 1352
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  cMap : Mapped m.dmem (clOf m) 56
  cNw : NoWrap (clOf m) 56
  cK : Apart (clOf m) 56 (T m) 1352
  nMap : Mapped m.dmem (cw m 16) 8
  nNw : NoWrap (cw m 16) 8
  nK : Apart (cw m 16) 8 (T m) 1352
  cN : Apart (clOf m) 56 (cw m 16) 8
  hMap : Mapped m.dmem (cw m 24) 24
  hNw : NoWrap (cw m 24) 24
  hK : Apart (cw m 24) 24 (T m) 1352
  aMap : Mapped m.dmem (fA m) (24 * fN m)
  aNw : NoWrap (fA m) (24 * fN m)
  aK : Apart (fA m) (24 * fN m) (T m) 1352
  fB : 1024 * (fN m + 1) ≤ 2 ^ 64
  chunk : cw m 40 = BitVec.ofNat 64 1024
  oLen : 1024 * eOf m ≤ (cw m 48).toNat
  wLen : eOf m * nN m ≤ (cw m 8).toNat
  tCnt : ∀ c < fN m, 8 ≤ tN m c
  tMap : ∀ c < fN m, Mapped m.dmem (tA m c) 32768
  tNw : ∀ c < fN m, NoWrap (tA m c) 32768
  tK : ∀ c < fN m, Apart (tA m c) 32768 (T m) 1352
  tO : ∀ c < fN m, Apart (tA m c) 32768 (oS m (sOf m)) (16384 * (eOf m - sOf m))
  wMap : Mapped m.dmem (wP m (sOf m)) (8 * nN m * (eOf m - sOf m))
  wNw : NoWrap (wP m (sOf m)) (8 * nN m * (eOf m - sOf m))
  wK : Apart (wP m (sOf m)) (8 * nN m * (eOf m - sOf m)) (T m) 1352
  wO : Apart (wP m (sOf m)) (8 * nN m * (eOf m - sOf m)) (oS m (sOf m)) (16384 * (eOf m - sOf m))
  oMap : Mapped m.dmem (oS m (sOf m)) (16384 * (eOf m - sOf m))
  oNw : NoWrap (oS m (sOf m)) (16384 * (eOf m - sOf m))
  oK : Apart (oS m (sOf m)) (16384 * (eOf m - sOf m)) (T m) 1352
  oC : Apart (oS m (sOf m)) (16384 * (eOf m - sOf m)) (clOf m) 56
  oN : Apart (oS m (sOf m)) (16384 * (eOf m - sOf m)) (cw m 16) 8
  oH : Apart (oS m (sOf m)) (16384 * (eOf m - sOf m)) (cw m 24) 24
  oA : Apart (oS m (sOf m)) (16384 * (eOf m - sOf m)) (fA m) (24 * fN m)
  mNw : NoWrap tbl 48
  mK : Apart tbl 48 (T m) 1352
  mO : Apart tbl 48 (oS m (sOf m)) (16384 * (eOf m - sOf m))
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
  nMap := h.nMap
  nNw := h.nNw
  nK := h.nK
  cN := h.cN
  hMap := h.hMap
  hNw := h.hNw
  hK := h.hK
  aMap := h.aMap
  aNw := h.aNw
  aK := h.aK
  fB := h.fB
  chunk := h.chunk
  oLen := h.oLen
  wLen := h.wLen
  tCnt := h.tCnt
  tMap := h.tMap
  tNw := h.tNw
  tK := h.tK
  tO := h.tO
  wMap := h.wMap
  wNw := h.wNw
  wK := h.wK
  wO := h.wO
  oMap := h.oMap
  oNw := h.oNw
  oK := h.oK
  oC := h.oC
  oN := h.oN
  oH := h.oH
  oA := h.oA
  mAt := Loaded.bytesAt h.img (by decide +kernel)
  mNw := h.mNw
  mK := h.mK
  mO := h.mO

end

/-- **`slicesTask`, its tables from the image**: under `PreImg`. -/
theorem slicesTaskImg [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_5.offset) NC5Model.PreImg NC5Model.Post :=
  (_root_.X86.Pilot.slicesTask h).pre fun _ hm => hm.toOld

end

end X86.Pilot.NC5Model

namespace X86.Pilot.SampleVec

open X86.Sym X86.Model.Keccak X86.Code.F.Sample_vec X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.RustAllocKit X86.Pilot.SampleVecModel
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

section

variable [AllocModel] [XHost]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  stk : RStk 80 m
  n16 : 16 * nOf m ≤ 9223372036854775800
  tSp : 384 ≤ (rspOf m).toNat
  tMap : Mapped m.dmem (T m) 392
  tNw : NoWrap (T m) 392
  tG : Apart (T m) 392 base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (WR 80 m) (stack + 120)
  oT : Apart (outOf m) 24 (T m) 392
  oG : Apart (outOf m) 24 base size
  sMap : Mapped m.dmem (sfOf m) 232
  sNw : NoWrap (sfOf m) 232
  sW : Apart (sfOf m) 232 (WR 80 m) (stack + 120)
  sT : Apart (sfOf m) 232 (T m) 392
  sG : Apart (sfOf m) 232 base size
  sO : Apart (sfOf m) 232 (outOf m) 24
  rcNw : NoWrap (tbl rcL) 192
  rcW : Apart (tbl rcL) 192 (WR 80 m) (stack + 120)
  rcT : Apart (tbl rcL) 192 (T m) 392
  rcS : Apart (tbl rcL) 192 (sfOf m) 232
  rcG : Apart (tbl rcL) 192 base size
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  stk := h.stk
  n16 := h.n16
  tSp := h.tSp
  tMap := h.tMap
  tNw := h.tNw
  tG := h.tG
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oT := h.oT
  oG := h.oG
  sMap := h.sMap
  sNw := h.sNw
  sW := h.sW
  sT := h.sT
  sG := h.sG
  sO := h.sO
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcW := h.rcW
  rcT := h.rcT
  rcS := h.rcS
  rcG := h.rcG

end

/-- **`sampleVec`, its tables from the image**: under `PreImg`. -/
theorem sampleVecImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Sample_vec.offset) SampleVec.PreImg SampleVec.Post :=
  (_root_.X86.Pilot.sampleVec h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.SampleVec

namespace X86.Pilot.FoldDisp

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldDispWalks X86.Pilot.FoldDispVal
open X86.Pilot.TransposeProg (nat_mask shlK shrK ofNatT)

@[expose] public section

section

variable [AllocModel] [XHost]

/-- `Pre` with no table: `r0`, `r1` from the loaded image. -/
structure PreImg (D : Nat) (m : MachineData) : Prop where
  sp : Z D ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (K D m) (Z D + 8)
  wNw : NoWrap (K D m) (Z D + 8)
  wG : Apart (K D m) (Z D + 8) base size
  oMap : Mapped m.dmem (outS m) 40
  oNw : NoWrap (outS m) 40
  oW : Apart (outS m) 40 (K D m) (Z D + 8)
  oG : Apart (outS m) 40 base size
  lMap : Mapped m.dmem (selfE m) 40
  lNw : NoWrap (selfE m) 40
  lW : Apart (selfE m) 40 (K D m) (Z D + 8)
  lG : Apart (selfE m) 40 base size
  cMap : Mapped m.dmem (chE m) 32
  cNw : NoWrap (chE m) 32
  cW : Apart (chE m) 32 (K D m) (Z D + 8)
  vMap : Mapped m.dmem (vPv (lwE m)) (vNv (lwE m))
  vNw : NoWrap (vPv (lwE m)) (vNv (lwE m))
  vW : Apart (vPv (lwE m)) (vNv (lwE m)) (K D m) (Z D + 8)
  vG : Apart (vPv (lwE m)) (vNv (lwE m)) base size
  vX : Apart (vPv (lwE m)) (vNv (lwE m)) NC33Model.XT 1536
  xMap : Mapped m.dmem NC33Model.XT 1536
  xNw : NoWrap NC33Model.XT 1536
  xW : Apart NC33Model.XT 1536 (K D m) (Z D + 8)
  xG : Apart NC33Model.XT 1536 base size
  x8 : 8 ≤ NC33Model.XT.toNat
  rMap : Mapped m.dmem AccReduce.T 16
  rNw : NoWrap AccReduce.T 16
  rW : Apart AccReduce.T 16 (K D m) (Z D + 8)
  rG : Apart AccReduce.T 16 base size
  nz : lwE m 32 ≠ 0
  lnB : ln m < 2 ^ 60
  cap : 16 * tot m ≤ 9223372036854775800
  df : m.df = false
  z32 : (Labels.label taskL).toBitVec.toNat < 2 ^ 32
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {D : Nat} {m : MachineData} (h : PreImg D m) : Pre D m where
  sp := h.sp
  al := h.al
  wMap := h.wMap
  wNw := h.wNw
  wG := h.wG
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  lMap := h.lMap
  lNw := h.lNw
  lW := h.lW
  lG := h.lG
  cMap := h.cMap
  cNw := h.cNw
  cW := h.cW
  vMap := h.vMap
  vNw := h.vNw
  vW := h.vW
  vG := h.vG
  vX := h.vX
  xMap := h.xMap
  xNw := h.xNw
  xW := h.xW
  xG := h.xG
  x8 := h.x8
  rMap := h.rMap
  rNw := h.rNw
  rW := h.rW
  rG := h.rG
  r0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  r1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  nz := h.nz
  lnB := h.lnB
  cap := h.cap
  df := h.df
  z32 := h.z32

end

/-- **`foldDisp`, its tables from the image**: under `PreImg`. -/
theorem foldDispImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) :
    Spec (Host.addrOf X86.Code.F.Fold.offset) (FoldDisp.PreImg D) (FoldDisp.Post D) :=
  (_root_.X86.Pilot.foldDisp h hlibc hd).pre fun _ hm => hm.toOld

end

end X86.Pilot.FoldDisp
