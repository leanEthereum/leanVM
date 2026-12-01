module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (4)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `HashFromState.Pre`, `KeccakHash.Pre`, `SpongeSample.Pre`, `SpongeAbsorb.Pre`.
-/

namespace X86.Pilot.HashFromState

open X86.Sym X86.Model.Keccak X86.Code.F.Keccak256_hash_from_state_5df1209d
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.Finalize (kfL zS zS_eval laneS byteS kept4 xb1 xb128)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  dMap : Mapped m.dmem (dataOf m) (lenOf m)
  dNw : NoWrap (dataOf m) (lenOf m)
  /-- The end of `data` is an address, as a Rust slice's is. -/
  dLt : (dataOf m).toNat + lenOf m < 2 ^ 64
  sMap : Mapped m.dmem (stOf m) 200
  sNw : NoWrap (stOf m) 200
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  sp : 832 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 840
  fNw : NoWrap (F m) 840
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  dF : Apart (dataOf m) (lenOf m) (F m) 840
  sF : Apart (stOf m) 200 (F m) 840
  oF : Apart (outOf m) 32 (F m) 840
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 840
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  dMap := h.dMap
  dNw := h.dNw
  dLt := h.dLt
  sMap := h.sMap
  sNw := h.sNw
  oMap := h.oMap
  oNw := h.oNw
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  al := h.al
  df := h.df
  dF := h.dF
  sF := h.sF
  oF := h.oF
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcF := h.rcF

end

/-- **`hashFromState`, its tables from the image**: under `PreImg`. -/
theorem hashFromStateImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Keccak256_hash_from_state_5df1209d.offset) HashFromState.PreImg HashFromState.Post :=
  (_root_.X86.Pilot.hashFromState h).pre fun _ hm => hm.toOld

end

end X86.Pilot.HashFromState

namespace X86.Pilot.KeccakHash

open X86.Sym X86.Model.Keccak X86.Code.F.Hash_keccak_hash_82f82e2e
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl
  lanesAt)
open X86.Pilot.Finalize (zS zS_eval xb1 xb128)
open X86.Pilot.SpongeNew (kfL)
open X86.Pilot.HashFromState (blkS blkS_eval outOf dataOf lenOf nbOf tlOf blk xorBlock msgOf padByte tailLane)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  dMap : Mapped m.dmem (dataOf m) (lenOf m)
  dNw : NoWrap (dataOf m) (lenOf m)
  dLt : (dataOf m).toNat + lenOf m < 2 ^ 64
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  sp : 1352 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1360
  fNw : NoWrap (F m) 1360
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  dF : Apart (dataOf m) (lenOf m) (F m) 1360
  oF : Apart (outOf m) 32 (F m) 1360
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 1360
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 1360
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 1360
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  dMap := h.dMap
  dNw := h.dNw
  dLt := h.dLt
  oMap := h.oMap
  oNw := h.oNw
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  al := h.al
  df := h.df
  dF := h.dF
  oF := h.oF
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

/-- **`keccakHash`, its tables from the image**: under `PreImg`. -/
theorem keccakHashImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_keccak_hash_82f82e2e.offset) KeccakHash.PreImg KeccakHash.Post :=
  (_root_.X86.Pilot.keccakHash h).pre fun _ hm => hm.toOld

end

end X86.Pilot.KeccakHash

namespace X86.Pilot.SpongeSample

open X86.Sym X86.Model.Keccak X86.Code.F.Sample_527dd245
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.Duplex (selfOf nOf inp)
open X86.Pilot.Sample (tag_test)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  n4 : nOf m ≤ 4
  sMap : Mapped m.dmem (selfOf m) 328
  sNw : NoWrap (selfOf m) 328
  sp : 936 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 944
  fNw : NoWrap (F m) 944
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (selfOf m) 328 (F m) 944
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 944
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 944
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 944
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

/-- **`spongeSample`, its tables from the image**: under `PreImg`. -/
theorem spongeSampleImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Sample_527dd245.offset) SpongeSample.PreImg SpongeSample.Post :=
  (_root_.X86.Pilot.spongeSample h).pre fun _ hm => hm.toOld

end

end X86.Pilot.SpongeSample

namespace X86.Pilot.SpongeAbsorb

open X86.Sym X86.Model.Keccak X86.Code.F.Absorb_c562d808
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.Duplex (selfOf nOf inp)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  ground : word m.dmem (selfOf m) = 0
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
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  ground := h.ground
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

/-- **`spongeAbsorb`, its tables from the image**: under `PreImg`. -/
theorem spongeAbsorbImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Absorb_c562d808.offset) SpongeAbsorb.PreImg SpongeAbsorb.Post :=
  (_root_.X86.Pilot.spongeAbsorb h).pre fun _ hm => hm.toOld

end

end X86.Pilot.SpongeAbsorb
