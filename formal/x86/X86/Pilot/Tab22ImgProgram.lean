module

public import X86.Pilot.SweepY3Program
public import X86.Pilot.WsqProgram
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (22)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `NC24.Pre`, `WsqModel.Pre`.
-/

namespace X86.Pilot.NC24

open X86.Sym X86.Pilot.HashManyCall X86.Cfg
open X86.Pilot.KeccakF (tbl)
open X86.Pilot.NC24Walks (zL)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `zAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  kLo : 3104 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (K m) 3112
  kNw : NoWrap (K m) 3112
  df : m.df = false
  eMap : Mapped m.dmem (envOf m) 32
  eNw : NoWrap (envOf m) 32
  eK : Apart (envOf m) 32 (K m) 3112
  hMap : Mapped m.dmem (hdr m) 24
  hNw : NoWrap (hdr m) 24
  hK : Apart (hdr m) 24 (K m) 3112
  hP : Apart (hdr m) 24 (pptr m) (32 * plen m)
  cMap : Mapped m.dmem (cptr m) (32 * clen m)
  cNw : NoWrap (cptr m) (32 * clen m)
  cLt : (cptr m).toNat + 32 * clen m < 2 ^ 64
  cK : Apart (cptr m) (32 * clen m) (K m) 3112
  cP : Apart (cptr m) (32 * clen m) (pptr m) (32 * plen m)
  pMap : Mapped m.dmem (pptr m) (32 * plen m)
  pNw : NoWrap (pptr m) (32 * plen m)
  pLt : 32 * plen m < 2 ^ 63
  pK : Apart (pptr m) (32 * plen m) (K m) 3112
  zNw : NoWrap (tbl zL) 200
  zLo : (tbl zL).toNat < 2 ^ 32
  zK : Apart (tbl zL) 200 (K m) 3112
  zP : Apart (tbl zL) 200 (pptr m) (32 * plen m)
  w0 : 0 < wd m
  ch : ∀ i, sOf m ≤ i → i < eOf m → wd m * i < plen m ∧ 2048 * i + 2 * cnt m i ≤ clen m
  tabs : Tabs m.dmem
  tK : TabsAp (K m) 3112
  tP : TabsAp (pptr m) (32 * plen m)
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  kLo := h.kLo
  al := h.al
  kMap := h.kMap
  kNw := h.kNw
  df := h.df
  eMap := h.eMap
  eNw := h.eNw
  eK := h.eK
  hMap := h.hMap
  hNw := h.hNw
  hK := h.hK
  hP := h.hP
  cMap := h.cMap
  cNw := h.cNw
  cLt := h.cLt
  cK := h.cK
  cP := h.cP
  pMap := h.pMap
  pNw := h.pNw
  pLt := h.pLt
  pK := h.pK
  zAt := Loaded.bytesAt h.img (by decide +kernel)
  zNw := h.zNw
  zLo := h.zLo
  zK := h.zK
  zP := h.zP
  w0 := h.w0
  ch := h.ch
  tabs := h.tabs
  tK := h.tK
  tP := h.tP

end

/-- **`merkleLeavesTask`, its tables from the image**: under `PreImg`. -/
theorem merkleLeavesTaskImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_de135192.offset) NC24.PreImg NC24.Post :=
  (_root_.X86.Pilot.merkleLeavesTask h).pre fun _ hm => hm.toOld

end

end X86.Pilot.NC24

namespace X86.Pilot.WsqModel

open X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.SpongeModel (spongeOf)

@[expose] public section

section

variable [AllocModel] [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 1080 m
  al : (rspOf m).toNat % 16 = 8
  bl2 : 2 ≤ blOf m
  c8 : 8 * cntOf m ≤ 9223372036854775800
  n4 : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 1080 m) (stack + 1088)
  oG : Apart (outOf m) 24 base size
  sMap : Mapped m.dmem (selfOf m) 328
  sNw : NoWrap (selfOf m) 328
  sW : Apart (selfOf m) 328 (W 1080 m) (stack + 1088)
  sG : Apart (selfOf m) 328 base size
  sO : Apart (selfOf m) 328 (outOf m) 24
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcW : Apart (tbl rcL) 192 (W 1080 m) (stack + 1088)
  rcG : Apart (tbl rcL) 192 base size
  rcS : Apart (tbl rcL) 192 (selfOf m) 328
  rhoNw : NoWrap (tbl rhoL) 100
  rhoW : Apart (tbl rhoL) 100 (W 1080 m) (stack + 1088)
  rhoG : Apart (tbl rhoL) 100 base size
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 328
  piNw : NoWrap (tbl piL) 200
  piW : Apart (tbl piL) 200 (W 1080 m) (stack + 1088)
  piG : Apart (tbl piL) 200 base size
  piS : Apart (tbl piL) 200 (selfOf m) 328
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  stk := h.stk
  al := h.al
  bl2 := h.bl2
  c8 := h.c8
  n4 := h.n4
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  sMap := h.sMap
  sNw := h.sNw
  sW := h.sW
  sG := h.sG
  sO := h.sO
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcLo := h.rcLo
  rcW := h.rcW
  rcG := h.rcG
  rcS := h.rcS
  rhoAt := Loaded.bytesAt h.img (by decide +kernel)
  rhoNw := h.rhoNw
  rhoW := h.rhoW
  rhoG := h.rhoG
  rhoS := h.rhoS
  piAt := Loaded.bytesAt h.img (by decide +kernel)
  piNw := h.piNw
  piW := h.piW
  piG := h.piG
  piS := h.piS
  rhoPi := h.rhoPi

end

/-- **`whirSampleQueries`, its tables from the image**: under `PreImg`. -/
theorem whirSampleQueriesImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_sample_queries_4a2092a6.offset) WsqModel.PreImg WsqModel.Post :=
  (_root_.X86.Pilot.whirSampleQueries h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.WsqModel
