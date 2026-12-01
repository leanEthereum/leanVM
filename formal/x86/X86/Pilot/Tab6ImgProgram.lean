module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (6)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `HasherUpdate.Pre`, `F64Inv.Pre`, `SkipScalars.Pre`, `HashTh.Pre`, `HashHasher.Pre`.
-/

namespace X86.Pilot.HasherUpdate

open X86.Sym X86.Model.Keccak X86.Code.F.Update_26e13f78
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.Finalize (kfL)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  n136 : nOf m < 136
  sMap : Mapped m.dmem (selfOf m) 344
  sNw : NoWrap (selfOf m) 344
  dMap : Mapped m.dmem (dataOf m) (lenOf m)
  dNw : NoWrap (dataOf m) (lenOf m)
  dLt : (dataOf m).toNat + lenOf m < 2 ^ 64
  sp : 480 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 488
  fNw : NoWrap (F m) 488
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sd : Apart (selfOf m) 344 (dataOf m) (lenOf m)
  sF : Apart (selfOf m) 344 (F m) 488
  dF : Apart (dataOf m) (lenOf m) (F m) 488
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 344
  rcF : Apart (tbl rcL) 192 (F m) 488
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  n136 := h.n136
  sMap := h.sMap
  sNw := h.sNw
  dMap := h.dMap
  dNw := h.dNw
  dLt := h.dLt
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  al := h.al
  df := h.df
  sd := h.sd
  sF := h.sF
  dF := h.dF
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcS := h.rcS
  rcF := h.rcF

end

/-- **`hasherUpdate`, its tables from the image**: under `PreImg`. -/
theorem hasherUpdateImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Update_26e13f78.offset) HasherUpdate.PreImg HasherUpdate.Post :=
  (_root_.X86.Pilot.hasherUpdate h).pre fun _ hm => hm.toOld

end

end X86.Pilot.HasherUpdate

namespace X86.Pilot.F64Inv

open X86.Sym X86.Code.F.Inv_3a9d846e X86.Pilot.ReduceMap
open X86.Pilot.XmulXAt (pS redX redT redX_eval redT_eval mulF64 prod_lane0 prod_lane1)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `tAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  kMap : Mapped m.dmem (Fk m) 80
  kNw : NoWrap (Fk m) 80
  tNw : NoWrap T 128
  tk : Apart T 128 (Fk m) 80
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  kMap := h.kMap
  kNw := h.kNw
  tAt := Loaded.bytesAt h.img (by decide +kernel)
  tNw := h.tNw
  tk := h.tk

end

/-- **`f64Inv`, its tables from the image**: under `PreImg`. -/
theorem f64InvImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Inv_3a9d846e.offset) F64Inv.PreImg F64Inv.Post :=
  (_root_.X86.Pilot.f64Inv h).pre fun _ hm => hm.toOld

end

end X86.Pilot.F64Inv

namespace X86.Pilot.SkipScalars

open X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Code.F.Skip_scalars_b37c0158
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  ground : word m.dmem (selfOf m) = 0
  n4 : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  sMap : Mapped m.dmem (selfOf m) 344
  sNw : NoWrap (selfOf m) 344
  pMap : Mapped m.dmem (prOf m) 24
  pNw : NoWrap (prOf m) 24
  pS : Apart (prOf m) 24 (selfOf m) 344
  pG : Apart (prOf m) 24 (G m) 1072
  eMap : ∀ i, offN m ≤ i → i < lenN m → Mapped m.dmem (elemAt (baseOf m) i) 16
  eNw : ∀ i, offN m ≤ i → i < lenN m → NoWrap (elemAt (baseOf m) i) 16
  eS : ∀ i, offN m ≤ i → i < lenN m → Apart (elemAt (baseOf m) i) 16 (selfOf m) 344
  eG : ∀ i, offN m ≤ i → i < lenN m → Apart (elemAt (baseOf m) i) 16 (G m) 1072
  eP : ∀ i, offN m ≤ i → i < lenN m → Apart (elemAt (baseOf m) i) 16 (prOf m) 24
  sp : 1064 ≤ (rspOf m).toNat
  gMap : Mapped m.dmem (G m) 1072
  gNw : NoWrap (G m) 1072
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sG : Apart (selfOf m) 344 (G m) 1072
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcG : Apart (tbl rcL) 192 (G m) 1072
  rcS : Apart (tbl rcL) 192 (selfOf m) 344
  rhoNw : NoWrap (tbl rhoL) 100
  rhoG : Apart (tbl rhoL) 100 (G m) 1072
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 344
  piNw : NoWrap (tbl piL) 200
  piG : Apart (tbl piL) 200 (G m) 1072
  piS : Apart (tbl piL) 200 (selfOf m) 344
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  ground := h.ground
  n4 := h.n4
  sMap := h.sMap
  sNw := h.sNw
  pMap := h.pMap
  pNw := h.pNw
  pS := h.pS
  pG := h.pG
  eMap := h.eMap
  eNw := h.eNw
  eS := h.eS
  eG := h.eG
  eP := h.eP
  sp := h.sp
  gMap := h.gMap
  gNw := h.gNw
  al := h.al
  df := h.df
  sG := h.sG
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcLo := h.rcLo
  rcG := h.rcG
  rcS := h.rcS
  rhoAt := Loaded.bytesAt h.img (by decide +kernel)
  rhoNw := h.rhoNw
  rhoG := h.rhoG
  rhoS := h.rhoS
  piAt := Loaded.bytesAt h.img (by decide +kernel)
  piNw := h.piNw
  piG := h.piG
  piS := h.piS
  rhoPi := h.rhoPi

end

/-- **`skipScalars`, its tables from the image**: under `PreImg`. -/
theorem skipScalarsImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Skip_scalars_b37c0158.offset) SkipScalars.PreImg SkipScalars.Post :=
  (_root_.X86.Pilot.skipScalars h).pre fun _ hm => hm.toOld

end

end X86.Pilot.SkipScalars

namespace X86.Pilot.HashTh

open X86.Sym X86.Model.Keccak X86.Code.F.Hash_th_f887c0e6
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.HasherModel

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : 1088 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1096
  fNw : NoWrap (F m) 1096
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 16
  oNw : NoWrap (outOf m) 16
  oF : Apart (outOf m) 16 (F m) 1096
  pMap : Mapped m.dmem (pkOf m) 16
  pLt : (pkOf m).toNat + 16 < 2 ^ 64
  pF : Apart (pkOf m) 16 (F m) 1096
  aMap : Mapped m.dmem (adOf m) 32
  aLt : (adOf m).toNat + 32 < 2 ^ 64
  aF : Apart (adOf m) 32 (F m) 1096
  mMap : Mapped m.dmem (msOf m) (mlOf m)
  mLt : (msOf m).toNat + mlOf m < 2 ^ 64
  mF : Apart (msOf m) (mlOf m) (F m) 1096
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 1096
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
  aMap := h.aMap
  aLt := h.aLt
  aF := h.aF
  mMap := h.mMap
  mLt := h.mLt
  mF := h.mF
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcF := h.rcF

end

/-- **`hashTh`, its tables from the image**: under `PreImg`. -/
theorem hashThImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_th_f887c0e6.offset) HashTh.PreImg HashTh.Post :=
  (_root_.X86.Pilot.hashTh h).pre fun _ hm => hm.toOld

end

end X86.Pilot.HashTh

namespace X86.Pilot.HashHasher

open X86.Sym X86.Model.Keccak X86.Code.F.Hash_hasher_0cede920
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.HasherModel

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : 880 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 888
  fNw : NoWrap (F m) 888
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 344
  oNw : NoWrap (outOf m) 344
  oF : Apart (outOf m) 344 (F m) 888
  pMap : Mapped m.dmem (ppOf m) 16
  pLt : (ppOf m).toNat + 16 < 2 ^ 64
  pF : Apart (ppOf m) 16 (F m) 888
  tMap : Mapped m.dmem (twOf m) 10
  tNw : NoWrap (twOf m) 10
  tF : Apart (twOf m) 10 (F m) 888
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 888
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
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcF := h.rcF

end

/-- **`hashHasher`, its tables from the image**: under `PreImg`. -/
theorem hashHasherImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_hasher_0cede920.offset) HashHasher.PreImg HashHasher.Post :=
  (_root_.X86.Pilot.hashHasher h).pre fun _ hm => hm.toOld

end

end X86.Pilot.HashHasher
