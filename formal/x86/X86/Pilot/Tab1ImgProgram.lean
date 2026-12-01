module

public import X86.Pilot.ColKappaProgram
public import X86.Pilot.DropCall4Program
public import X86.Pilot.Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (1)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `ColKappa.Pre`, `Drop4.Pre`, `FieldAxpy.Pre`, `KeccakF.Pre`, `Permute.Pre`.
-/

namespace X86.Pilot.ColKappa

open X86.Sym X86.Code.F.Layout_col_kappa_sources_b1db2fba X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section

variable [AllocModel]
variable [XHostV]

/-- `Pre` with no table: `bAt`, `wAt`, `pAt`, `qAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 32 m
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 32 m) (stack + 40)
  oG : Apart (outOf m) 24 base size
  bNw : NoWrap (tb t8L) 48
  bW : Apart (tb t8L) 48 (W 32 m) (stack + 40)
  bG : Apart (tb t8L) 48 base size
  bO : Apart (tb t8L) 48 (outOf m) 24
  wNw : NoWrap (tb t9L) 48
  wW : Apart (tb t9L) 48 (W 32 m) (stack + 40)
  wG : Apart (tb t9L) 48 base size
  wO : Apart (tb t9L) 48 (outOf m) 24
  pNw : NoWrap (tb c2L) 4
  pW : Apart (tb c2L) 4 (W 32 m) (stack + 40)
  pG : Apart (tb c2L) 4 base size
  pO : Apart (tb c2L) 4 (outOf m) 24
  qNw : NoWrap (tb c3L) 4
  qW : Apart (tb c3L) 4 (W 32 m) (stack + 40)
  qG : Apart (tb c3L) 4 base size
  qO : Apart (tb c3L) 4 (outOf m) 24
  bw : Apart (tb t8L) 48 (tb t9L) 48
  bp : Apart (tb t8L) 48 (tb c2L) 4
  bq : Apart (tb t8L) 48 (tb c3L) 4
  wp : Apart (tb t9L) 48 (tb c2L) 4
  wq : Apart (tb t9L) 48 (tb c3L) 4
  pq : Apart (tb c2L) 4 (tb c3L) 4
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  stk := h.stk
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  bAt := Loaded.bytesAt h.img (by decide +kernel)
  bNw := h.bNw
  bW := h.bW
  bG := h.bG
  bO := h.bO
  wAt := Loaded.bytesAt h.img (by decide +kernel)
  wNw := h.wNw
  wW := h.wW
  wG := h.wG
  wO := h.wO
  pAt := Loaded.bytesAt h.img (by decide +kernel)
  pNw := h.pNw
  pW := h.pW
  pG := h.pG
  pO := h.pO
  qAt := Loaded.bytesAt h.img (by decide +kernel)
  qNw := h.qNw
  qW := h.qW
  qG := h.qG
  qO := h.qO
  bw := h.bw
  bp := h.bp
  bq := h.bq
  wp := h.wp
  wq := h.wq
  pq := h.pq

end

/-- **`layoutColKappaSources`, its tables from the image**: under `PreImg`. -/
theorem layoutColKappaSourcesImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layout_col_kappa_sources_b1db2fba.offset) ColKappa.PreImg ColKappa.Post :=
  (_root_.X86.Pilot.layoutColKappaSources h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.ColKappa

namespace X86.Pilot.Drop4

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.Drop5 (same_word same_cap same_ptr same_len bufB_congr)
open X86.Pilot.DropSeq (K pM nM W OwnB Core)

@[expose] public section

section

variable [AllocModel]
variable [XHostV]

/-- `Pre` with no table: `jt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  core : Core N blkM m
  good : Good m.dmem (pM m) (nM m)
  jMap : Mapped m.dmem jtT 128
  jNw : NoWrap jtT 128
  jW : Apart jtT 128 (W m) (K + 8)
  jG : Apart jtT 128 base size
  jB : ∀ b ∈ blkM m, Apart jtT 128 b.1 b.2
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  core := h.core
  good := h.good
  jMap := h.jMap
  jNw := h.jNw
  jt := ImageFacts2.jtI h.img jtLab (by decide +kernel)
  jW := h.jW
  jG := h.jG
  jB := h.jB

end

/-- **`drop_d4`, its tables from the image**: under `PreImg`. -/
theorem drop_d4Img [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Drop_41d1754b.offset) Drop4.PreImg Drop4.Post :=
  (_root_.X86.Pilot.drop_d4 h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.Drop4

namespace X86.Pilot.FieldAxpy

open X86.Sym X86.Model X86.Code.F.Field_axpy_9a733bc7
open X86.Pilot.FieldMul (tableAddr)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `tAl` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  len : reg m .r9 = reg m .rsi
  size : 16 * n m < 2 ^ 64
  yMap : Mapped m.dmem (y m) (16 * n m)
  yNw : NoWrap (y m) (16 * n m)
  xMap : Mapped m.dmem (x m) (16 * n m)
  xNw : NoWrap (x m) (16 * n m)
  yx : Apart (y m) (16 * n m) (x m) (16 * n m)
  tMap : Mapped m.dmem tableAddr 16
  tNw : NoWrap tableAddr 16
  sp : 64 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 72
  fNw : NoWrap (F m) 72
  yF : Apart (y m) (16 * n m) (F m) 72
  xF : Apart (x m) (16 * n m) (F m) 72
  tF : Apart tableAddr 16 (F m) 72
  ty : Apart tableAddr 16 (y m) (16 * n m)
  tx : Apart tableAddr 16 (x m) (16 * n m)
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  len := h.len
  size := h.size
  yMap := h.yMap
  yNw := h.yNw
  xMap := h.xMap
  xNw := h.xNw
  yx := h.yx
  tMap := h.tMap
  tNw := h.tNw
  tAl := by aligned_from hal
  sp := h.sp
  fMap := h.fMap
  fNw := h.fNw
  yF := h.yF
  xF := h.xF
  tF := h.tF
  ty := h.ty
  tx := h.tx

end

/-- **`fieldAxpy`, its tables from the image**: under `PreImg`. -/
theorem fieldAxpyImg [XHostV] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Field_axpy_9a733bc7.offset) FieldAxpy.PreImg FieldAxpy.Post :=
  (_root_.X86.Pilot.fieldAxpy h).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.FieldAxpy

namespace X86.Pilot.KeccakF

open X86.Sym X86.Model.Keccak X86.Code.F.Hash_keccak_f_9e91eb10

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  aMap : Mapped m.dmem (a m) 200
  aNw : NoWrap (a m) 200
  sp : 680 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  gMap : Mapped m.dmem (G m) 688
  gNw : NoWrap (G m) 688
  aG : Apart (a m) 200 (G m) 688
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcG : Apart (tbl rcL) 192 (G m) 688
  rhoNw : NoWrap (tbl rhoL) 100
  rhoA : Apart (tbl rhoL) 100 (a m) 200
  rhoG : Apart (tbl rhoL) 100 (G m) 688
  piNw : NoWrap (tbl piL) 200
  piA : Apart (tbl piL) 200 (a m) 200
  piG : Apart (tbl piL) 200 (G m) 688
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  aMap := h.aMap
  aNw := h.aNw
  sp := h.sp
  al := h.al
  df := h.df
  gMap := h.gMap
  gNw := h.gNw
  aG := h.aG
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcLo := h.rcLo
  rcG := h.rcG
  rhoAt := Loaded.bytesAt h.img (by decide +kernel)
  rhoNw := h.rhoNw
  rhoA := h.rhoA
  rhoG := h.rhoG
  piAt := Loaded.bytesAt h.img (by decide +kernel)
  piNw := h.piNw
  piA := h.piA
  piG := h.piG
  rhoPi := h.rhoPi

end

/-- **`keccakF`, its tables from the image**: under `PreImg`. -/
theorem keccakFImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_keccak_f_9e91eb10.offset) KeccakF.PreImg KeccakF.Post :=
  (_root_.X86.Pilot.keccakF h).pre fun _ hm => hm.toOld

end

end X86.Pilot.KeccakF

namespace X86.Pilot.Permute

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_permute_d8b14267
open X86.Pilot.KeccakF (rcL rcBytes rc_word rcBytes_length tbl a A lanesAt rounds rounds_succ rounds_24 lane_A)

@[expose] public section

section

variable [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  aMap : Mapped m.dmem (a m) 200
  aNw : NoWrap (a m) 200
  sp : 288 ≤ (rspOf m).toNat
  gMap : Mapped m.dmem (G m) 296
  gNw : NoWrap (G m) 296
  aG : Apart (a m) 200 (G m) 296
  rcNw : NoWrap (tbl rcL) 192
  rcA : Apart (tbl rcL) 192 (a m) 200
  rcG : Apart (tbl rcL) 192 (G m) 296
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  aMap := h.aMap
  aNw := h.aNw
  sp := h.sp
  gMap := h.gMap
  gNw := h.gNw
  aG := h.aG
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcA := h.rcA
  rcG := h.rcG

end

/-- **`permute`, its tables from the image**: under `PreImg`. -/
theorem permuteImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_permute_d8b14267.offset) Permute.PreImg Permute.Post :=
  (_root_.X86.Pilot.permute h).pre fun _ hm => hm.toOld

/-- **`keccak256KeccakF`, its tables from the image**: under `PreImg`. -/
theorem keccak256KeccakFImg [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Keccak256_keccak_f_eceb2b89.offset) Permute.PreImg Permute.Post :=
  (_root_.X86.Pilot.keccak256KeccakF h).pre fun _ hm => hm.toOld

end

end X86.Pilot.Permute
