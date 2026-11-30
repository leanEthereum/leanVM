module

public import X86.Pilot.SweepNC7Program
public import X86.Pilot.ImageFacts2

/-!
# The Keccak permutation's pool task in the program, its tables from the loaded image

`newCall7Img`: `newCall7` under `PreRI`, `NC7Round1.PreR` with `transpose64`'s masks and Keccak-f's three tables
from `X86.Code.ImageLoaded`.
-/

namespace X86.Pilot.NC7Img

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps22 X86.Pilot.NC7Round1

@[expose] public section

variable [XHost] [AllocModel]

/-- `NC7Round1.PreR` with no table: `transpose64`'s masks and Keccak-f's tables from the loaded image. -/
structure PreRI (m : MachineData) : Prop where
  sp : WIN + 41712 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (WB m) (WIN + 41720)
  fNw : NoWrap (WB m) (WIN + 41720)
  df : m.df = false
  cMap : Mapped m.dmem (clo m) 32
  cNw : NoWrap (clo m) 32
  dMap : Mapped m.dmem (depthP m) 8
  dNw : NoWrap (depthP m) 8
  kMap : Mapped m.dmem (keepP m) 1
  kNw : NoWrap (keepP m) 1
  iMap : Mapped m.dmem (inpP m) 32
  iNw : NoWrap (inpP m) 32
  xMap : Mapped m.dmem (dataP m) (dataN m)
  xNw : NoWrap (dataP m) (dataN m)
  tNw : NoWrap Transpose64.tbl 48
  oMap : Mapped m.dmem (slot m (sOf m)) (24 * (eOf m - sOf m))
  oNw : NoWrap (slot m (sOf m)) (24 * (eOf m - sOf m))
  d1 : 1 ≤ depthOf m
  d24 : depthOf m ≤ 24
  cnt : inW m 0 ≠ 0 → (inW m 3).toNat ≤ (inW m 2).toNat ∧ 25 * (inW m 2).toNat ≤ (inW m 1).toNat
  big : 102400 * (eOf m + 1) + 25 * (inW m 2).toNat < 2 ^ 62
  fC : Apart (WB m) (WIN + 41720) (clo m) 32
  fD : Apart (WB m) (WIN + 41720) (depthP m) 8
  fK : Apart (WB m) (WIN + 41720) (keepP m) 1
  fI : Apart (WB m) (WIN + 41720) (inpP m) 32
  fX : Apart (WB m) (WIN + 41720) (dataP m) (dataN m)
  fT : Apart (WB m) (WIN + 41720) Transpose64.tbl 48
  fO : Apart (WB m) (WIN + 41720) (slot m (sOf m)) (24 * (eOf m - sOf m))
  fR : Apart (WB m) (WIN + 41720) base size
  oD : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (depthP m) 8
  oK : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (keepP m) 1
  oI : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (inpP m) 32
  oX : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (dataP m) (dataN m)
  oT : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) Transpose64.tbl 48
  oR : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) base size
  rC : Apart base size (clo m) 32
  rD : Apart base size (depthP m) 8
  rK : Apart base size (keepP m) 1
  rI : Apart base size (inpP m) 32
  rX : Apart base size (dataP m) (dataN m)
  rT : Apart base size Transpose64.tbl 48
  dI : Apart (depthP m) 8 (inpP m) 32
  dK : Apart (depthP m) 8 (keepP m) 1
  iK : Apart (inpP m) 32 (keepP m) 1
  piNw : NoWrap (tbl piL) 200
  rhoNw : NoWrap (tbl rhoL) 100
  rcNw : NoWrap (tbl rcL) 192
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  piF : Apart (WB m) (WIN + 41720) (tbl piL) 200
  rhoF : Apart (WB m) (WIN + 41720) (tbl rhoL) 100
  rcF : Apart (WB m) (WIN + 41720) (tbl rcL) 192
  piO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (tbl piL) 200
  rhoO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (tbl rhoL) 100
  rcO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (tbl rcL) 192
  piR : Apart base size (tbl piL) 200
  rhoR : Apart base size (tbl rhoL) 100
  rcR : Apart base size (tbl rcL) 192
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m

theorem PreRI.toOld {m : MachineData} (h : PreRI m) : NC7Round1.PreR m where
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  df := h.df
  cMap := h.cMap
  cNw := h.cNw
  dMap := h.dMap
  dNw := h.dNw
  kMap := h.kMap
  kNw := h.kNw
  iMap := h.iMap
  iNw := h.iNw
  xMap := h.xMap
  xNw := h.xNw
  tAt := ImageFacts2.transpose64_masks h.img
  tNw := h.tNw
  oMap := h.oMap
  oNw := h.oNw
  d1 := h.d1
  d24 := h.d24
  cnt := h.cnt
  big := h.big
  fC := h.fC
  fD := h.fD
  fK := h.fK
  fI := h.fI
  fX := h.fX
  fT := h.fT
  fO := h.fO
  fR := h.fR
  oD := h.oD
  oK := h.oK
  oI := h.oI
  oX := h.oX
  oT := h.oT
  oR := h.oR
  rC := h.rC
  rD := h.rD
  rK := h.rK
  rI := h.rI
  rX := h.rX
  rT := h.rT
  dI := h.dI
  dK := h.dK
  iK := h.iK
  piAt := (ImageFacts.keccakF_tables h.img).2.2
  piNw := h.piNw
  rhoAt := (ImageFacts.keccakF_tables h.img).2.1
  rhoNw := h.rhoNw
  rcAt := (ImageFacts.keccakF_tables h.img).1
  rcNw := h.rcNw
  rhoPi := h.rhoPi
  piF := h.piF
  rhoF := h.rhoF
  rcF := h.rcF
  piO := h.piO
  rhoO := h.rhoO
  rcO := h.rcO
  piR := h.piR
  rhoR := h.rhoR
  rcR := h.rcR
  al := h.al

/-- **The Keccak permutation's pool task, its tables from the image**: `newCall7` under `PreRI`. -/
theorem newCall7Img (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_7.offset) PreRI NC7Inv1.Post :=
  (newCall7 h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.NC7Img
