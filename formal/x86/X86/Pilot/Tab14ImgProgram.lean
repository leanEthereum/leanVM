module

public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (14)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `LeafCoord.Pre`, `HashMany.Pre`, `Coord.Pre`.
-/

namespace X86.Pilot.LeafCoord

open X86.Sym X86.Code.F.Leaf_coord_at_a248cf66 X86.Pilot.CoordModel X86.Pilot.XmulXAt

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `jt`, `mAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  dec : CoordAt m.dmem (Ym m) (pOf m) (cOf m)
  top : ∀ i < 32, Ym m (pOf m + BitVec.ofNat 64 i)
  pNw : NoWrap (pOf m) 32
  ok : TableOk (lenOf m) (baseOf m) (cOf m)
  rMap : Mapped m.dmem (rowOf m) (8 * lenOf m)
  rNw : NoWrap (rowOf m) (8 * lenOf m)
  kLo : nF m ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (F m) (nF m + 8)
  kNw : NoWrap (F m) (nF m + 8)
  rk : Apart (rowOf m) (8 * lenOf m) (F m) (nF m + 8)
  jMap : Mapped m.dmem jtT 56
  jNw : NoWrap jtT 56
  jk : Apart jtT 56 (F m) (nF m + 8)
  jr : Apart jtT 56 (rowOf m) (8 * lenOf m)
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mNw : NoWrap GPow.mT 8
  lk : Apart GPow.loT 524288 (F m) (nF m + 8)
  hk : Apart GPow.hiT 524288 (F m) (nF m + 8)
  mF : Apart GPow.mT 8 (F m) (nF m + 8)
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  dec := h.dec
  top := h.top
  pNw := h.pNw
  ok := h.ok
  rMap := h.rMap
  rNw := h.rNw
  kLo := h.kLo
  al := h.al
  kMap := h.kMap
  kNw := h.kNw
  rk := h.rk
  jMap := h.jMap
  jNw := h.jNw
  jt := ImageFacts2.jtI h.img jtLab (by decide +kernel)
  jk := h.jk
  jr := h.jr
  lMap := h.lMap
  lNw := h.lNw
  hMap := h.hMap
  hNw := h.hNw
  mAt := Loaded.bytesAt h.img (by decide +kernel)
  mNw := h.mNw
  lk := h.lk
  hk := h.hk
  mF := h.mF
  lh := h.lh

end

/-- **`leafCoordAt`, its tables from the image**: under `PreImg`. -/
theorem leafCoordAtImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Leaf_coord_at_a248cf66.offset) LeafCoord.PreImg LeafCoord.Post :=
  (_root_.X86.Pilot.leafCoordAt h).pre fun _ hm => hm.toOld

end

end X86.Pilot.LeafCoord

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `m0At`, `m0Al`, `m1At`, `m1Al`, `eAt` from the loaded image, alignments from `Aligned`.
-/
structure PreImg (m : MachineData) : Prop where
  oAl : olenOf m % 32 = 0
  oLt : olenOf m < 2 ^ 63
  dEq : dlenOf m = nOf m * lenOf m
  dMap : Mapped m.dmem (datOf m) (dlenOf m)
  dNw : NoWrap (datOf m) (dlenOf m)
  dLt : (datOf m).toNat + dlenOf m < 2 ^ 64
  sMap : Mapped m.dmem (stOf m) 200
  sNw : NoWrap (stOf m) 200
  oMap : Mapped m.dmem (outOf m) (olenOf m)
  oNw : NoWrap (outOf m) (olenOf m)
  kLo : 3024 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 3032
  kNw : NoWrap (T m) 3032
  df : m.df = false
  dK : Apart (datOf m) (dlenOf m) (T m) 3032
  sK : Apart (stOf m) 200 (T m) 3032
  oK : Apart (outOf m) (olenOf m) (T m) 3032
  dO : Apart (datOf m) (dlenOf m) (outOf m) (olenOf m)
  sO : Apart (stOf m) 200 (outOf m) (olenOf m)
  rcNw : NoWrap (tbl rcL) 192
  m0Nw : NoWrap (tbl m0L) 32
  m1Nw : NoWrap (tbl m1L) 32
  eNw : NoWrap (tbl endL) 8
  rcK : Apart (tbl rcL) 192 (T m) 3032
  m0K : Apart (tbl m0L) 32 (T m) 3032
  m1K : Apart (tbl m1L) 32 (T m) 3032
  eK : Apart (tbl endL) 8 (T m) 3032
  rcO : Apart (tbl rcL) 192 (outOf m) (olenOf m)
  m0O : Apart (tbl m0L) 32 (outOf m) (olenOf m)
  m1O : Apart (tbl m1L) 32 (outOf m) (olenOf m)
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  oAl := h.oAl
  oLt := h.oLt
  dEq := h.dEq
  dMap := h.dMap
  dNw := h.dNw
  dLt := h.dLt
  sMap := h.sMap
  sNw := h.sNw
  oMap := h.oMap
  oNw := h.oNw
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  df := h.df
  dK := h.dK
  sK := h.sK
  oK := h.oK
  dO := h.dO
  sO := h.sO
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  m0At := Loaded.bytesAt h.img (by decide +kernel)
  m0Nw := h.m0Nw
  m0Al := by aligned_from hal
  m1At := Loaded.bytesAt h.img (by decide +kernel)
  m1Nw := h.m1Nw
  m1Al := by aligned_from hal
  eAt := Loaded.bytesAt h.img (by decide +kernel)
  eNw := h.eNw
  rcK := h.rcK
  m0K := h.m0K
  m1K := h.m1K
  eK := h.eK
  rcO := h.rcO
  m0O := h.m0O
  m1O := h.m1O
  rcM0 := h.rcM0
  rcM1 := h.rcM1
  m0M1 := h.m0M1

end

/-- **`hashMany`, its tables from the image**: under `PreImg`. -/
theorem hashManyImg [XHostV] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.offset) HashMany.PreImg HashMany.Post :=
  (_root_.X86.Pilot.hashMany h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.HashMany

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

section

variable [AllocModel]
variable [XHostV]

/-- `Pre` with no table: `jt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  dec : CAt m.dmem (Zm m) (pOf m) (cOf m)
  pNw : NoWrap (pOf m) 24
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  ok : Apart (outOf m) 32 (F m) (nF m + 8)
  oG : Apart (outOf m) 32 base size
  oj : Apart (outOf m) 32 jtT 40
  kLo : nF m ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) (nF m + 8)
  kNw : NoWrap (F m) (nF m + 8)
  kG : Apart (F m) (nF m + 8) base size
  df : m.df = false
  jMap : Mapped m.dmem jtT 40
  jNw : NoWrap jtT 40
  jk : Apart jtT 40 (F m) (nF m + 8)
  jG : Apart jtT 40 base size
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  dec := h.dec
  pNw := h.pNw
  oMap := h.oMap
  oNw := h.oNw
  ok := h.ok
  oG := h.oG
  oj := h.oj
  kLo := h.kLo
  kMap := h.kMap
  kNw := h.kNw
  kG := h.kG
  df := h.df
  jMap := h.jMap
  jNw := h.jNw
  jt := ImageFacts2.jtI h.img jtLab (by decide +kernel)
  jk := h.jk
  jG := h.jG

end

/-- **`coord`, its tables from the image**: under `PreImg`. -/
theorem coordImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Coord_83ad8409.offset) Coord.PreImg Coord.Post :=
  (_root_.X86.Pilot.coord h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.Coord
