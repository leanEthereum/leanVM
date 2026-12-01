module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (3)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `Sample.Pre`, `HintName.Pre`, `SpongeNew.Pre`, `Duplex.Pre`, `Finalize.Pre`.
-/

namespace X86.Pilot.Sample

open X86.Sym X86.Model.Keccak X86.Code.F.Sample_373eccbb
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) 232
  sNw : NoWrap (selfOf m) 232
  sp : 304 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 312
  fNw : NoWrap (F m) 312
  sF : Apart (selfOf m) 232 (F m) 312
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 232
  rcF : Apart (tbl rcL) 192 (F m) 312
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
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

/-- **`sample`, its tables from the image**: under `PreImg`. -/
theorem sampleImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Sample_373eccbb.offset) Sample.PreImg Sample.Post :=
  (_root_.X86.Pilot.sample h).pre fun _ hm => hm.toOld

end

end X86.Pilot.Sample

namespace X86.Pilot.HintName

open X86.Sym X86.Code.F.Execute_hint_name_3cf3100f

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `lAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  idx : idxOf m < 16
  lNw : NoWrap lenT 16
  pMap : Mapped m.dmem ptrT 128
  pNw : NoWrap ptrT 128
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  lp : Apart lenT 16 ptrT 128
  lk : Apart lenT 16 (rspOf m) 8
  pk : Apart ptrT 128 (rspOf m) 8
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  idx := h.idx
  lAt := Loaded.bytesAt h.img (by decide +kernel)
  lNw := h.lNw
  pMap := h.pMap
  pNw := h.pNw
  kMap := h.kMap
  kNw := h.kNw
  lp := h.lp
  lk := h.lk
  pk := h.pk

end

/-- **`hintName`, its tables from the image**: under `PreImg`. -/
theorem hintNameImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Execute_hint_name_3cf3100f.offset) HintName.PreImg HintName.Post :=
  (_root_.X86.Pilot.hintName h).pre fun _ hm => hm.toOld

end

end X86.Pilot.HintName

namespace X86.Pilot.SpongeNew

open X86.Sym X86.Model.Keccak X86.Code.F.New_ddd642e3
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl
  lanesAt)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  oMap : Mapped m.dmem (outOf m) 328
  oNw : NoWrap (outOf m) 328
  iMap : Mapped m.dmem (ivOf m) 32
  iNw : NoWrap (ivOf m) 32
  pMap : Mapped m.dmem (puOf m) 32
  pNw : NoWrap (puOf m) 32
  sp : 920 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 928
  fNw : NoWrap (F m) 928
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oi : Apart (outOf m) 328 (ivOf m) 32
  op : Apart (outOf m) 328 (puOf m) 32
  ip : Apart (ivOf m) 32 (puOf m) 32
  oF : Apart (outOf m) 328 (F m) 928
  iF : Apart (ivOf m) 32 (F m) 928
  pF : Apart (puOf m) 32 (F m) 928
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 928
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 928
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 928
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  oMap := h.oMap
  oNw := h.oNw
  iMap := h.iMap
  iNw := h.iNw
  pMap := h.pMap
  pNw := h.pNw
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  al := h.al
  df := h.df
  oi := h.oi
  op := h.op
  ip := h.ip
  oF := h.oF
  iF := h.iF
  pF := h.pF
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

end

/-- **`spongeNew`, its tables from the image**: under `PreImg`. -/
theorem spongeNewImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_ddd642e3.offset) SpongeNew.PreImg SpongeNew.Post :=
  (_root_.X86.Pilot.spongeNew h).pre fun _ hm => hm.toOld

end

end X86.Pilot.SpongeNew

namespace X86.Pilot.Duplex

open X86.Sym X86.Model.Keccak X86.Code.F.Duplex_e347ad61
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl
  lanesAt)
open X86.Pilot.SpongeNew (zS zS_eval kept3 kfL)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  n4 : nOf m ≤ 4
  sMap : Mapped m.dmem (selfOf m) 328
  sNw : NoWrap (selfOf m) 328
  sp : 920 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 928
  fNw : NoWrap (F m) 928
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (selfOf m) 328 (F m) 928
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 928
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 928
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 928
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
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

end

/-- **`duplex`, its tables from the image**: under `PreImg`. -/
theorem duplexImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Duplex_e347ad61.offset) Duplex.PreImg Duplex.Post :=
  (_root_.X86.Pilot.duplex h).pre fun _ hm => hm.toOld

end

end X86.Pilot.Duplex

namespace X86.Pilot.Finalize

open X86.Sym X86.Model.Keccak X86.Code.F.Finalize_1ce9c809
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  n136 : nOf m < 136
  sMap : Mapped m.dmem (selfOf m) 344
  sNw : NoWrap (selfOf m) 344
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  sp : 656 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 664
  fNw : NoWrap (F m) 664
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  so : Apart (selfOf m) 344 (outOf m) 32
  sF : Apart (selfOf m) 344 (F m) 664
  oF : Apart (outOf m) 32 (F m) 664
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 664
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  n136 := h.n136
  sMap := h.sMap
  sNw := h.sNw
  oMap := h.oMap
  oNw := h.oNw
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  al := h.al
  df := h.df
  so := h.so
  sF := h.sF
  oF := h.oF
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcF := h.rcF

end

/-- **`finalize`, its tables from the image**: under `PreImg`. -/
theorem finalizeImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Finalize_1ce9c809.offset) Finalize.PreImg Finalize.Post :=
  (_root_.X86.Pilot.finalize h).pre fun _ hm => hm.toOld

end

end X86.Pilot.Finalize
