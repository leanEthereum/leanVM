module

public import X86.Pilot.Program
public import X86.Pilot.SweepRVProgram
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (5)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `GrindCheck.Pre`, `SkipSamples.Pre`, `NextScalar.Pre`, `FsAbsorb.Pre`.
-/

namespace X86.Pilot.GrindCheck

open X86.Sym X86.Model.Keccak X86.Code.F.Grind_check_b736ba0a
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.Duplex (selfOf nOf inp)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  ground : word m.dmem (selfOf m) = 0
  n4 : nOf m ≤ 4
  bits : bitsOf m < 256
  sMap : Mapped m.dmem (selfOf m) 360
  sNw : NoWrap (selfOf m) 360
  pMap : Mapped m.dmem (proofOf m) 24
  pNw : NoWrap (proofOf m) 24
  pS : Apart (proofOf m) 24 (selfOf m) 360
  pF : Apart (proofOf m) 24 (F m) 1008
  eMap : (offOf m).toNat < lenOf m → Mapped m.dmem (elemOf m) 16
  eNw : (offOf m).toNat < lenOf m → NoWrap (elemOf m) 16
  eS : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (selfOf m) 360
  eF : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (F m) 1008
  eP : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (proofOf m) 24
  sp : 1000 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1008
  fNw : NoWrap (F m) 1008
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (selfOf m) 360 (F m) 1008
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 1008
  rcS : Apart (tbl rcL) 192 (selfOf m) 360
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 1008
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 360
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 1008
  piS : Apart (tbl piL) 200 (selfOf m) 360
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  ground := h.ground
  n4 := h.n4
  bits := h.bits
  sMap := h.sMap
  sNw := h.sNw
  pMap := h.pMap
  pNw := h.pNw
  pS := h.pS
  pF := h.pF
  eMap := h.eMap
  eNw := h.eNw
  eS := h.eS
  eF := h.eF
  eP := h.eP
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  al := h.al
  df := h.df
  sF := h.sF
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcLo := h.rcLo
  rcF := h.rcF
  rcS := h.rcS
  rhoAt := Loaded.bytesAt h.img (by decide +kernel)
  rhoNw := h.rhoNw
  rhoF := h.rhoF
  rhoS := h.rhoS
  piAt := Loaded.bytesAt h.img (by decide +kernel)
  piNw := h.piNw
  piF := h.piF
  piS := h.piS
  rhoPi := h.rhoPi

end

/-- **`grindCheck`, its tables from the image**: under `PreImg`. -/
theorem grindCheckImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_check_b736ba0a.offset) GrindCheck.PreImg GrindCheck.Post :=
  (_root_.X86.Pilot.grindCheck h).pre fun _ hm => hm.toOld

/-- **`grindCheck2`, its tables from the image**: under `PreImg`. -/
theorem grindCheck2Img [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_check_b736ba0a.offset) GrindCheck.PreImg RVGrind.Post2 :=
  (_root_.X86.Pilot.grindCheck2 h).pre fun _ hm => hm.toOld

end

end X86.Pilot.GrindCheck

namespace X86.Pilot.SkipSamples

open X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Code.F.Skip_samples_42bcc216
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.Duplex (selfOf nOf)
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr sample_spec)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  n4 : nOf m ≤ 4
  sMap : Mapped m.dmem (selfOf m) 328
  sNw : NoWrap (selfOf m) 328
  sp : 968 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 976
  fNw : NoWrap (F m) 976
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (selfOf m) 328 (F m) 976
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 976
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 976
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 976
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  rcS : Apart (tbl rcL) 192 (selfOf m) 328
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 328
  piS : Apart (tbl piL) 200 (selfOf m) 328
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  n4 := h.n4
  sMap := h.sMap
  sNw := h.sNw
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  al := h.al
  df := h.df
  sF := h.sF
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcLo := h.rcLo
  rcF := h.rcF
  rhoAt := Loaded.bytesAt h.img (by decide +kernel)
  rhoNw := h.rhoNw
  rhoF := h.rhoF
  piAt := Loaded.bytesAt h.img (by decide +kernel)
  piNw := h.piNw
  piF := h.piF
  rhoPi := h.rhoPi
  rcS := h.rcS
  rhoS := h.rhoS
  piS := h.piS

end

/-- **`skipSamples`, its tables from the image**: under `PreImg`. -/
theorem skipSamplesImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Skip_samples_42bcc216.offset) SkipSamples.PreImg SkipSamples.Post :=
  (_root_.X86.Pilot.skipSamples h).pre fun _ hm => hm.toOld

/-- **`skipSamples2`, its tables from the image**: under `PreImg`. -/
theorem skipSamples2Img [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Skip_samples_42bcc216.offset) SkipSamples.PreImg RVSkipS.Post2 :=
  (_root_.X86.Pilot.skipSamples2 h).pre fun _ hm => hm.toOld

end

end X86.Pilot.SkipSamples

namespace X86.Pilot.NextScalar

open X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Code.F.Next_scalar_de082897
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  ground : word m.dmem (tsOf m) = 0
  n4 : nOf m ≤ 4
  sMap : Mapped m.dmem (tsOf m) 344
  sNw : NoWrap (tsOf m) 344
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  pMap : Mapped m.dmem (proofOf m) 24
  pNw : NoWrap (proofOf m) 24
  pS : Apart (proofOf m) 24 (tsOf m) 344
  pF : Apart (proofOf m) 24 (F m) 1008
  oS : Apart (outOf m) 24 (tsOf m) 344
  oF : Apart (outOf m) 24 (F m) 1008
  oP : Apart (outOf m) 24 (proofOf m) 24
  eMap : (offOf m).toNat < lenOf m → Mapped m.dmem (elemOf m) 16
  eNw : (offOf m).toNat < lenOf m → NoWrap (elemOf m) 16
  eS : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (tsOf m) 344
  eF : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (F m) 1008
  eP : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (proofOf m) 24
  sp : 1000 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1008
  fNw : NoWrap (F m) 1008
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (tsOf m) 344 (F m) 1008
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 1008
  rcS : Apart (tbl rcL) 192 (tsOf m) 344
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 1008
  rhoS : Apart (tbl rhoL) 100 (tsOf m) 344
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 1008
  piS : Apart (tbl piL) 200 (tsOf m) 344
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  ground := h.ground
  n4 := h.n4
  sMap := h.sMap
  sNw := h.sNw
  oMap := h.oMap
  oNw := h.oNw
  pMap := h.pMap
  pNw := h.pNw
  pS := h.pS
  pF := h.pF
  oS := h.oS
  oF := h.oF
  oP := h.oP
  eMap := h.eMap
  eNw := h.eNw
  eS := h.eS
  eF := h.eF
  eP := h.eP
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  al := h.al
  df := h.df
  sF := h.sF
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcLo := h.rcLo
  rcF := h.rcF
  rcS := h.rcS
  rhoAt := Loaded.bytesAt h.img (by decide +kernel)
  rhoNw := h.rhoNw
  rhoF := h.rhoF
  rhoS := h.rhoS
  piAt := Loaded.bytesAt h.img (by decide +kernel)
  piNw := h.piNw
  piF := h.piF
  piS := h.piS
  rhoPi := h.rhoPi

end

/-- **`nextScalar`, its tables from the image**: under `PreImg`. -/
theorem nextScalarImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Next_scalar_de082897.offset) NextScalar.PreImg NextScalar.Post :=
  (_root_.X86.Pilot.nextScalar h).pre fun _ hm => hm.toOld

end

end X86.Pilot.NextScalar

namespace X86.Pilot.FsAbsorb

open X86.Sym X86.Model.Keccak X86.Code.F.Absorb_b294ecf2
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.Finalize (kfL zS zS_eval)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  ground : word m.dmem (selfOf m) = 0
  n5 : nOf m ≤ 5
  sMap : Mapped m.dmem (selfOf m) 232
  sNw : NoWrap (selfOf m) 232
  sp : 336 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 344
  fNw : NoWrap (F m) 344
  sF : Apart (selfOf m) 232 (F m) 344
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 232
  rcF : Apart (tbl rcL) 192 (F m) 344
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  ground := h.ground
  n5 := h.n5
  sMap := h.sMap
  sNw := h.sNw
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  sF := h.sF
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcS := h.rcS
  rcF := h.rcF

end

/-- **`fsAbsorb`, its tables from the image**: under `PreImg`. -/
theorem fsAbsorbImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Absorb_b294ecf2.offset) FsAbsorb.PreImg FsAbsorb.Post :=
  (_root_.X86.Pilot.fsAbsorb h).pre fun _ hm => hm.toOld

end

end X86.Pilot.FsAbsorb
