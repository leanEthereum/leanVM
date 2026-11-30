module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (8)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `WotsMessageDigest.Pre`, `F128Inv.Pre`, `DaDigest.Pre`, `LayerMulAdd.Pre`, `Transpose64.Pre`.
-/

namespace X86.Pilot.WotsMessageDigest

open X86.Sym X86.Model.Keccak X86.Code.F.Wots_message_digest
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.HasherModel
open X86.Pilot.HashFromState (xorBlock)
open X86.Pilot.XmssTh (hshL updL finL bytesOf_congr)

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : 1328 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1344
  fNw : NoWrap (F m) 1344
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 16
  oNw : NoWrap (outOf m) 16
  oF : Apart (outOf m) 16 (F m) 1344
  pMap : Mapped m.dmem (HashHasher.ppOf m) 16
  pLt : (HashHasher.ppOf m).toNat + 16 < 2 ^ 64
  pF : Apart (HashHasher.ppOf m) 16 (F m) 1344
  rMap : Mapped m.dmem (rdOf m) 16
  rLt : (rdOf m).toNat + 16 < 2 ^ 64
  rF : Apart (rdOf m) 16 (F m) 1344
  mMap : Mapped m.dmem (msOf m) (mlOf m)
  mLt : (msOf m).toNat + mlOf m < 2 ^ 64
  mF : Apart (msOf m) (mlOf m) (F m) 1344
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 1344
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
  rMap := h.rMap
  rLt := h.rLt
  rF := h.rF
  mMap := h.mMap
  mLt := h.mLt
  mF := h.mF
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcF := h.rcF

end

/-- **`wotsMessageDigest`, its tables from the image**: under `PreImg`. -/
theorem wotsMessageDigestImg [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Wots_message_digest.offset) WotsMessageDigest.PreImg WotsMessageDigest.Post :=
  (_root_.X86.Pilot.wotsMessageDigest h).pre fun _ hm => hm.toOld

end

end X86.Pilot.WotsMessageDigest

namespace X86.Pilot.F128Inv

open X86.Sym X86.Code.F.Inv_2 X86.Pilot.ReduceMap
open X86.Pilot.XmulXAt (mulF64)
open X86.Pilot.F64Inv (invM)

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `gAt`, `gAl`, `tAt` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  sp : 184 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) 192
  wNw : NoWrap (W m) 192
  gNw : NoWrap G 16
  gW : Apart G 16 (W m) 192
  tNw : NoWrap X86.Pilot.F64Inv.T 128
  tW : Apart X86.Pilot.F64Inv.T 128 (W m) 192
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  sp := h.sp
  al := h.al
  wMap := h.wMap
  wNw := h.wNw
  gAt := Loaded.bytesAt h.img (by decide +kernel)
  gNw := h.gNw
  gAl := by aligned_from hal
  gW := h.gW
  tAt := Loaded.bytesAt h.img (by decide +kernel)
  tNw := h.tNw
  tW := h.tW

end

/-- **`f128Inv`, its tables from the image**: under `PreImg`. -/
theorem f128InvImg [XHost] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Inv_2.offset) F128Inv.PreImg F128Inv.Post :=
  (_root_.X86.Pilot.f128Inv h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.F128Inv

namespace X86.Pilot.DaDigest

open X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Code.F.Da_digest
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr absorb_spec byte_even_of_word)
open X86.Pilot.DaDigestModel

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `lAt`, `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  rMap : Mapped m.dmem (rtOf m) 33
  rNw : NoWrap (rtOf m) 33
  lNw : NoWrap labT 23
  lLo : labT.toNat < 2 ^ 32
  sp : 2152 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (G m) 2160
  kNw : NoWrap (G m) 2160
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oG : Apart (outOf m) 32 (G m) 2160
  rG : Apart (rtOf m) 33 (G m) 2160
  lG : Apart labT 23 (G m) 2160
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcG : Apart (tbl rcL) 192 (G m) 2160
  rhoNw : NoWrap (tbl rhoL) 100
  rhoG : Apart (tbl rhoL) 100 (G m) 2160
  piNw : NoWrap (tbl piL) 200
  piG : Apart (tbl piL) 200 (G m) 2160
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  oR : Apart (outOf m) 32 (rtOf m) 33
  oL : Apart (outOf m) 32 labT 23
  rL : Apart (rtOf m) 33 labT 23
  found : hasRoot m → ∃ n < 2 ^ 64, okN (S m) n = true
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  oMap := h.oMap
  oNw := h.oNw
  rMap := h.rMap
  rNw := h.rNw
  lAt := Loaded.bytesAt h.img (by decide +kernel)
  lNw := h.lNw
  lLo := h.lLo
  sp := h.sp
  kMap := h.kMap
  kNw := h.kNw
  al := h.al
  df := h.df
  oG := h.oG
  rG := h.rG
  lG := h.lG
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcLo := h.rcLo
  rcG := h.rcG
  rhoAt := Loaded.bytesAt h.img (by decide +kernel)
  rhoNw := h.rhoNw
  rhoG := h.rhoG
  piAt := Loaded.bytesAt h.img (by decide +kernel)
  piNw := h.piNw
  piG := h.piG
  rhoPi := h.rhoPi
  oR := h.oR
  oL := h.oL
  rL := h.rL
  found := h.found

end

/-- **`daDigest`, its tables from the image**: under `PreImg`. -/
theorem daDigestImg [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Da_digest.offset) DaDigest.PreImg DaDigest.Post :=
  (_root_.X86.Pilot.daDigest h).pre fun _ hm => hm.toOld

end

end X86.Pilot.DaDigest

namespace X86.Pilot.LayerMulAdd

open X86.Sym X86.Code.F.Layer_mul_add
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes
open X86.Pilot.MulUnreduced (karD0 karD1 kar lo_shl1 hi_shl1)

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `t0`, `t1`, `tAl` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  a1 : 1 ≤ nAOf m
  b1 : 1 ≤ nBOf m
  ac' : nAOf m ≤ nCOf m
  aLt : nAOf m < 2 ^ 60
  bLt : nBOf m < 2 ^ 60
  cLt : nCOf m < 2 ^ 60
  kLo : 8 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (Fk m) 16
  kNw : NoWrap (Fk m) 16
  aMap : Mapped m.dmem (AOf m) (16 * nAOf m)
  aNw : NoWrap (AOf m) (16 * nAOf m)
  bMap : Mapped m.dmem (BOf m) (16 * nBOf m)
  bNw : NoWrap (BOf m) (16 * nBOf m)
  cMap : Mapped m.dmem (COf m) (16 * nCOf m)
  cNw : NoWrap (COf m) (16 * nCOf m)
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  kT : Apart (Fk m) 16 T 16
  aK : Apart (AOf m) (16 * nAOf m) (Fk m) 16
  bK : Apart (BOf m) (16 * nBOf m) (Fk m) 16
  cK : Apart (COf m) (16 * nCOf m) (Fk m) 16
  ac : Apart (AOf m) (16 * nAOf m) (COf m) (16 * nCOf m)
  bc : Apart (BOf m) (16 * nBOf m) (COf m) (16 * nCOf m)
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  a1 := h.a1
  b1 := h.b1
  ac' := h.ac'
  aLt := h.aLt
  bLt := h.bLt
  cLt := h.cLt
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  aMap := h.aMap
  aNw := h.aNw
  bMap := h.bMap
  bNw := h.bNw
  cMap := h.cMap
  cNw := h.cNw
  tMap := h.tMap
  tNw := h.tNw
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  tAl := by aligned_from hal
  kT := h.kT
  aK := h.aK
  bK := h.bK
  cK := h.cK
  ac := h.ac
  bc := h.bc

end

/-- **`layerMulAdd`, its tables from the image**: under `PreImg`. -/
theorem layerMulAddImg [XHost] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Layer_mul_add.offset) LayerMulAdd.PreImg LayerMulAdd.Post :=
  (_root_.X86.Pilot.layerMulAdd h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.LayerMulAdd

namespace X86.Pilot.Transpose64

open X86.Sym X86.Code.F.Witness_transpose64

@[expose] public section

section

variable [XHost]

/-- `Pre` with no table: `tAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  aMap : Mapped m.dmem (aOf m) 512
  aNw : NoWrap (aOf m) 512
  kMap : Mapped m.dmem (B m) 104
  kNw : NoWrap (B m) 104
  tNw : NoWrap tbl 48
  ak : Apart (aOf m) 512 (B m) 104
  aT : Apart (aOf m) 512 tbl 48
  kt : Apart (B m) 104 tbl 48
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  aMap := h.aMap
  aNw := h.aNw
  kMap := h.kMap
  kNw := h.kNw
  tAt := Loaded.bytesAt h.img (by decide +kernel)
  tNw := h.tNw
  ak := h.ak
  aT := h.aT
  kt := h.kt

end

/-- **`transpose64`, its tables from the image**: under `PreImg`. -/
theorem transpose64Img [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Witness_transpose64.offset) Transpose64.PreImg Transpose64.Post :=
  (_root_.X86.Pilot.transpose64 h).pre fun _ hm => hm.toOld

end

end X86.Pilot.Transpose64
