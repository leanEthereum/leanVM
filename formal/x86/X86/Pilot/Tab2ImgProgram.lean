module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (2)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `PermuteAvx2.Pre`, `KeccakOutputs.Pre`, `PathRange.Pre`, `LanesOfCells.Pre`, `FirstNonce.Pre`.
-/

namespace X86.Pilot.PermuteAvx2

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_permute_a37c7c33
open X86.Pilot.KeccakF (rcL rcBytes rc_word rcBytes_length tbl a leBytes rounds rounds_succ rounds_24)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `m0At`, `m0Al`, `m1At`, `m1Al` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  aMap : Mapped m.dmem (a m) 800
  aNw : NoWrap (a m) 800
  aAl : (a m).toNat % 2 ^ 5 = 0
  sp : 840 ≤ (rspOf m).toNat
  gMap : Mapped m.dmem (G m) 848
  gNw : NoWrap (G m) 848
  rcNw : NoWrap (tbl rcL) 192
  m0Nw : NoWrap (tbl m0L) 32
  m1Nw : NoWrap (tbl m1L) 32
  aG : Apart (a m) 800 (G m) 848
  aRc : Apart (a m) 800 (tbl rcL) 192
  aM0 : Apart (a m) 800 (tbl m0L) 32
  aM1 : Apart (a m) 800 (tbl m1L) 32
  gRc : Apart (G m) 848 (tbl rcL) 192
  gM0 : Apart (G m) 848 (tbl m0L) 32
  gM1 : Apart (G m) 848 (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  aMap := h.aMap
  aNw := h.aNw
  aAl := h.aAl
  sp := h.sp
  gMap := h.gMap
  gNw := h.gNw
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  m0At := Loaded.bytesAt h.img (by decide +kernel)
  m0Nw := h.m0Nw
  m0Al := by aligned_from hal
  m1At := Loaded.bytesAt h.img (by decide +kernel)
  m1Nw := h.m1Nw
  m1Al := by aligned_from hal
  aG := h.aG
  aRc := h.aRc
  aM0 := h.aM0
  aM1 := h.aM1
  gRc := h.gRc
  gM0 := h.gM0
  gM1 := h.gM1
  rcM0 := h.rcM0
  rcM1 := h.rcM1
  m0M1 := h.m0M1

end

/-- **`permuteAvx2`, its tables from the image**: under `PreImg`. -/
theorem permuteAvx2Img [XHostV] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Lanes_permute_a37c7c33.offset) PermuteAvx2.PreImg PermuteAvx2.Post :=
  (_root_.X86.Pilot.permuteAvx2 h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.PermuteAvx2

namespace X86.Pilot.KeccakOutputs

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_b9e235f4
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

section

variable [XHostV]
variable {E : Env} in

/-- `Pre` with no table: `rcAt`, `m0At`, `m0Al`, `m1At`, `m1Al` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  cMap : Mapped m.dmem (clo m) 24
  cNw : NoWrap (clo m) 24
  w0 : 0 < wOf m
  lenLt : lenOf m < 2 ^ 56
  eLt : sOf m < eOf m → (eOf m - 1) * wOf m < lenOf m
  sMap : Mapped m.dmem (baseOf m) (200 * lenOf m)
  sNw : NoWrap (baseOf m) (200 * lenOf m)
  sp : 2160 ≤ (rspOf m).toNat
  tMap : Mapped m.dmem (TOf m) 2168
  tNw : NoWrap (TOf m) 2168
  df : m.df = false
  sT : Apart (baseOf m) (200 * lenOf m) (TOf m) 2168
  cT : Apart (clo m) 24 (TOf m) 2168
  rcNw : NoWrap (tbl rcL) 192
  m0Nw : NoWrap (tbl m0L) 32
  m1Nw : NoWrap (tbl m1L) 32
  sRc : Apart (baseOf m) (200 * lenOf m) (tbl rcL) 192
  sM0 : Apart (baseOf m) (200 * lenOf m) (tbl m0L) 32
  sM1 : Apart (baseOf m) (200 * lenOf m) (tbl m1L) 32
  tRc : Apart (TOf m) 2168 (tbl rcL) 192
  tM0 : Apart (TOf m) 2168 (tbl m0L) 32
  tM1 : Apart (TOf m) 2168 (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  cMap := h.cMap
  cNw := h.cNw
  w0 := h.w0
  lenLt := h.lenLt
  eLt := h.eLt
  sMap := fun hlt => mapped_rg h.sMap (Nat.le_of_lt (rg_lt h.w0 (h.eLt hlt) hlt)) (Nat.min_le_right _ _)
  sNw := h.sNw
  sp := h.sp
  tMap := h.tMap
  tNw := h.tNw
  df := h.df
  sT := fun hlt => apart_rg h.sT h.sNw (rg_lt h.w0 (h.eLt hlt) hlt) (Nat.min_le_right _ _)
  cT := h.cT
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  m0At := Loaded.bytesAt h.img (by decide +kernel)
  m0Nw := h.m0Nw
  m0Al := by aligned_from hal
  m1At := Loaded.bytesAt h.img (by decide +kernel)
  m1Nw := h.m1Nw
  m1Al := by aligned_from hal
  sRc := h.sRc
  sM0 := h.sM0
  sM1 := h.sM1
  tRc := h.tRc
  tM0 := h.tM0
  tM1 := h.tM1
  rcM0 := h.rcM0
  rcM1 := h.rcM1
  m0M1 := h.m0M1

end

/-- **`keccakOutputsTask`, its tables from the image**: under `PreImg`. -/
theorem keccakOutputsTaskImg [XHostV] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.New_call_b9e235f4.offset) KeccakOutputs.PreImg KeccakOutputs.Post :=
  (_root_.X86.Pilot.keccakOutputsTask h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.KeccakOutputs

namespace X86.Pilot.PathRange

open X86.Sym X86.Code.F.Scheme_path_range_62f08758

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `hAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  lt : (m.regs.get64 .rdi).toNat < 3
  hNw : NoWrap lab 24
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  hk : Apart lab 24 (rspOf m) 8
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  lt := h.lt
  hAt := Loaded.bytesAt h.img (by decide +kernel)
  hNw := h.hNw
  kMap := h.kMap
  kNw := h.kNw
  hk := h.hk

end

/-- **`pathRange`, its tables from the image**: under `PreImg`. -/
theorem pathRangeImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Scheme_path_range_62f08758.offset) PathRange.PreImg PathRange.Post :=
  (_root_.X86.Pilot.pathRange h).pre fun _ hm => hm.toOld

end

end X86.Pilot.PathRange

namespace X86.Pilot.LanesOfCells

open X86.Sym X86.Code.F.Keccak_lanes_of_cells_4e45055c

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `tAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  odd : (m.regs.get64 .rsi).toNat < 2
  oMap : Mapped m.dmem (outOf m) 200
  oNw : NoWrap (outOf m) 200
  cMap : Mapped m.dmem (cellsOf m) 208
  cNw : NoWrap (cellsOf m) 208
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  tNw : NoWrap lab 832
  oc : Apart (outOf m) 200 (cellsOf m) 208
  ok : Apart (outOf m) 200 (rspOf m) 8
  ot : Apart (outOf m) 200 lab 832
  ck : Apart (cellsOf m) 208 (rspOf m) 8
  ct : Apart (cellsOf m) 208 lab 832
  kt : Apart (rspOf m) 8 lab 832
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  odd := h.odd
  oMap := h.oMap
  oNw := h.oNw
  cMap := h.cMap
  cNw := h.cNw
  kMap := h.kMap
  kNw := h.kNw
  tAt := Loaded.bytesAt h.img (by decide +kernel)
  tNw := h.tNw
  oc := h.oc
  ok := h.ok
  ot := h.ot
  ck := h.ck
  ct := h.ct
  kt := h.kt

end

/-- **`lanesOfCells`, its tables from the image**: under `PreImg`. -/
theorem lanesOfCellsImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Keccak_lanes_of_cells_4e45055c.offset) LanesOfCells.PreImg LanesOfCells.Post :=
  (_root_.X86.Pilot.lanesOfCells h).pre fun _ hm => hm.toOld

end

end X86.Pilot.LanesOfCells

namespace X86.Pilot.FirstNonce

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_first_nonce_b25aaf49
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.KeccakOutputs (SP1 SP3 add_ofNat ofNat_toNat64 and_m32 permL SA saves)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `m0At`, `m0Al`, `m1At`, `m1Al` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  tMap : Mapped m.dmem (tplOf m) 200
  tNw : NoWrap (tplOf m) 200
  at25 : atOf m < 25
  sp : 2832 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (TOf m) 2840
  kNw : NoWrap (TOf m) 2840
  df : m.df = false
  tK : Apart (tplOf m) 200 (TOf m) 2840
  rcNw : NoWrap (tbl rcL) 192
  m0Nw : NoWrap (tbl m0L) 32
  m1Nw : NoWrap (tbl m1L) 32
  kRc : Apart (TOf m) 2840 (tbl rcL) 192
  kM0 : Apart (TOf m) 2840 (tbl m0L) 32
  kM1 : Apart (TOf m) 2840 (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  tMap := h.tMap
  tNw := h.tNw
  at25 := h.at25
  sp := h.sp
  kMap := h.kMap
  kNw := h.kNw
  df := h.df
  tK := h.tK
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  m0At := Loaded.bytesAt h.img (by decide +kernel)
  m0Nw := h.m0Nw
  m0Al := by aligned_from hal
  m1At := Loaded.bytesAt h.img (by decide +kernel)
  m1Nw := h.m1Nw
  m1Al := by aligned_from hal
  kRc := h.kRc
  kM0 := h.kM0
  kM1 := h.kM1
  rcM0 := h.rcM0
  rcM1 := h.rcM1
  m0M1 := h.m0M1

end

/-- **`firstNonce`, its tables from the image**: under `PreImg`. -/
theorem firstNonceImg [XHostV] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Lanes_first_nonce_b25aaf49.offset) FirstNonce.PreImg FirstNonce.Post :=
  (_root_.X86.Pilot.firstNonce h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.FirstNonce
