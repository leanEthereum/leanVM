module

public import X86.Pilot.SweepDisp4Program
public import X86.Pilot.SweepFCProgram
public import X86.Pilot.SweepHP2Program
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (16)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `FoldReduce.Pre`, `SweepFC.Pre`, `FromSums.Pre`.
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Model.Keccak (KeccakState)
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)

@[expose] public section

section

variable [AllocModel] [XHost]

/-- `Pre` with no table: `rcAt`, `m0At`, `m0Al`, `m1At`, `m1Al` from the loaded image, alignments from `Aligned`. -/
structure PreImg (D : Nat) (m : MachineData) : Prop where
  sp : Z D ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (K D m) (Z D + 8)
  wNw : NoWrap (K D m) (Z D + 8)
  wG : Apart (K D m) (Z D + 8) base size
  n1 : 1 ≤ nE m
  nw : nE m * nb m < 2 ^ 64
  bits64 : bitsE m < 64
  at25 : (laneE m).toNat < 25
  ins : ∀ x ∈ insE m, Mapped m.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ Apart x.1 x.2 (K D m) (Z D + 8) ∧
    Apart x.1 x.2 base size
  caps : (capsE m).Pairwise fun x y => Apart x.1 x.2 y.1 y.2
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  df : m.df = false
  z32 : (Labels.label taskL).toBitVec.toNat < 2 ^ 32
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {D : Nat} {m : MachineData} (h : PreImg D m) (hal : ImageFacts2.Aligned) : Pre D m where
  sp := h.sp
  al := h.al
  wMap := h.wMap
  wNw := h.wNw
  wG := h.wG
  n1 := h.n1
  nw := h.nw
  bits64 := h.bits64
  at25 := h.at25
  ins := h.ins
  caps := h.caps
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  m0At := Loaded.bytesAt h.img (by decide +kernel)
  m0Al := by aligned_from hal
  m1At := Loaded.bytesAt h.img (by decide +kernel)
  m1Al := by aligned_from hal
  rcM0 := h.rcM0
  rcM1 := h.rcM1
  m0M1 := h.m0M1
  df := h.df
  z32 := h.z32

end

/-- **`foldReduce`, its tables from the image**: under `PreImg`. -/
theorem foldReduceImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_fold_reduce.offset) (FoldReduce.PreImg D) (FoldReduce.Post D) :=
  (_root_.X86.Pilot.foldReduce h hlibc hd).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.FoldReduce

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa

@[expose] public section

section

variable [AllocModel]
variable [XHost]

/-- `Pre` with no table: `bAt`, `tAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : stack + 472 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wM : Mapped m.dmem (W0 m) (stack + 488)
  wN : NoWrap (W0 m) (stack + 488)
  wG : Apart (W0 m) (stack + 488) base size
  df : m.df = false
  oM : Mapped m.dmem (outOf m) 24
  oN : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W0 m) (stack + 488)
  oG : Apart (outOf m) 24 base size
  lM : Mapped m.dmem (lOf m) 160
  lN : NoWrap (lOf m) 160
  lW : Apart (lOf m) 160 (W0 m) (stack + 488)
  lG : Apart (lOf m) 160 base size
  uM : Mapped m.dmem (busOf m) 48
  uN : NoWrap (busOf m) 48
  uW : Apart (busOf m) 48 (W0 m) (stack + 488)
  uG : Apart (busOf m) 48 base size
  ul : Apart (busOf m) 48 (lOf m) 160
  bn : bnOf m ≤ 2 ^ 40
  cM : Mapped m.dmem (bcOf m) (16 * bnOf m)
  cN : NoWrap (bcOf m) (16 * bnOf m)
  cW : Apart (bcOf m) (16 * bnOf m) (W0 m) (stack + 488)
  cG : Apart (bcOf m) (16 * bnOf m) base size
  cInb : ∀ j < bnOf m, PushClaim.slotOf (colJ m j) = none → (colJ m j).toNat < plenOf m
  cLe : ∀ j < bnOf m, nJ m j ≤ bplOf m
  pM : Mapped m.dmem (bpOf m) (16 * bplOf m)
  pN : NoWrap (bpOf m) (16 * bplOf m)
  pW : Apart (bpOf m) (16 * bplOf m) (W0 m) (stack + 488)
  pG : Apart (bpOf m) (16 * bplOf m) base size
  p16 : 16 * bplOf m < 2 ^ 63
  hM : Mapped m.dmem (chiOf m) (16 * chiN m)
  hN : NoWrap (chiOf m) (16 * chiN m)
  hW : Apart (chiOf m) (16 * chiN m) (W0 m) (stack + 488)
  hG : Apart (chiOf m) (16 * chiN m) base size
  h16 : 16 * chiN m < 2 ^ 63
  tau : ∀ t < 6, tauOf m t ≤ chiN m
  plen : 158 ≤ plenOf m
  qM : Mapped m.dmem (plOf m) (16 * plenOf m)
  qN : NoWrap (plOf m) (16 * plenOf m)
  qW : Apart (plOf m) (16 * plenOf m) (W0 m) (stack + 488)
  qG : Apart (plOf m) (16 * plenOf m) base size
  nv1 : 1 ≤ nvOf m
  nv16 : 16 * nvOf m ≤ 9223372036854775800
  bN : NoWrap (tb t8L) 48
  bW : Apart (tb t8L) 48 (W0 m) (stack + 488)
  bG : Apart (tb t8L) 48 base size
  tN : NoWrap (tb t9L) 48
  tW : Apart (tb t9L) 48 (W0 m) (stack + 488)
  tG : Apart (tb t9L) 48 base size
  bt : Apart (tb t8L) 48 (tb t9L) 48
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  sp := h.sp
  al := h.al
  wM := h.wM
  wN := h.wN
  wG := h.wG
  df := h.df
  oM := h.oM
  oN := h.oN
  oW := h.oW
  oG := h.oG
  lM := h.lM
  lN := h.lN
  lW := h.lW
  lG := h.lG
  uM := h.uM
  uN := h.uN
  uW := h.uW
  uG := h.uG
  ul := h.ul
  bn := h.bn
  cM := h.cM
  cN := h.cN
  cW := h.cW
  cG := h.cG
  cInb := h.cInb
  cLe := h.cLe
  pM := h.pM
  pN := h.pN
  pW := h.pW
  pG := h.pG
  p16 := h.p16
  hM := h.hM
  hN := h.hN
  hW := h.hW
  hG := h.hG
  h16 := h.h16
  tau := h.tau
  plen := h.plen
  qM := h.qM
  qN := h.qN
  qW := h.qW
  qG := h.qG
  nv1 := h.nv1
  nv16 := h.nv16
  bAt := Loaded.bytesAt h.img (by decide +kernel)
  bN := h.bN
  bW := h.bW
  bG := h.bG
  tAt := Loaded.bytesAt h.img (by decide +kernel)
  tN := h.tN
  tW := h.tW
  tG := h.tG
  bt := h.bt

end

/-- **`cpuFinishClaims`, its tables from the image**: under `PreImg`. -/
theorem cpuFinishClaimsImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Cpu_finish_claims.offset) SweepFC.PreImg SweepFC.Post :=
  (_root_.X86.Pilot.cpuFinishClaims h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.SweepFC

namespace X86.Pilot.FromSums

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El eqT TblAt)

@[expose] public section

section

variable [XHost]
variable [AllocModel]

/-- `Pre` with no table: `tAl`, `t0`, `t1`, `fAl` from the loaded image, alignments from `Aligned`. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 1024 m
  pvMap : Mapped m.dmem (pvOf m) 24
  pvNw : NoWrap (pvOf m) 24
  pvW : Apart (pvOf m) 24 (W 1024 m) (stack + 1032)
  pvG : Apart (pvOf m) 24 base size
  len : 10 ≤ ptLen m
  rMap : Mapped m.dmem (ptP m) 160
  rNw : NoWrap (ptP m) 160
  rW : Apart (ptP m) 160 (W 1024 m) (stack + 1032)
  rG : Apart (ptP m) 160 base size
  oMap : Mapped m.dmem (outOf m) 40
  oNw : NoWrap (outOf m) 40
  oW : Apart (outOf m) 40 (W 1024 m) (stack + 1032)
  oG : Apart (outOf m) 40 base size
  oPv : Apart (outOf m) 40 (pvOf m) 24
  sn : sN m = 1024
  sMap : Mapped m.dmem (sP m) 16384
  sNw : NoWrap (sP m) 16384
  sW : Apart (sP m) 16384 (W 1024 m) (stack + 1032)
  sG : Apart (sP m) 16384 base size
  tMap : Mapped m.dmem EqTableSerial.T 16
  tNw : NoWrap EqTableSerial.T 16
  tW : Apart EqTableSerial.T 16 (W 1024 m) (stack + 1032)
  tG : Apart EqTableSerial.T 16 base size
  fMap : Mapped m.dmem FieldMul.tableAddr 16
  fNw : NoWrap FieldMul.tableAddr 16
  fW : Apart FieldMul.tableAddr 16 (W 1024 m) (stack + 1032)
  fG : Apart FieldMul.tableAddr 16 base size
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) (hal : ImageFacts2.Aligned) : Pre m where
  stk := h.stk
  pvMap := h.pvMap
  pvNw := h.pvNw
  pvW := h.pvW
  pvG := h.pvG
  len := h.len
  rMap := h.rMap
  rNw := h.rNw
  rW := h.rW
  rG := h.rG
  oMap := h.oMap
  oNw := h.oNw
  oW := h.oW
  oG := h.oG
  oPv := h.oPv
  sn := h.sn
  sMap := h.sMap
  sNw := h.sNw
  sW := h.sW
  sG := h.sG
  tMap := h.tMap
  tNw := h.tNw
  tAl := by aligned_from hal
  t0 := ImageFacts2.wordI0 h.img (by decide +kernel) (by decide +kernel)
  t1 := ImageFacts2.wordI h.img (by decide +kernel) (by decide +kernel)
  tW := h.tW
  tG := h.tG
  fMap := h.fMap
  fNw := h.fNw
  fAl := by aligned_from hal
  fW := h.fW
  fG := h.fG

end

/-- **`fromSums`, its tables from the image**: under `PreImg`. -/
theorem fromSumsImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.From_sums.offset) FromSums.PreImg FromSums.Post :=
  (_root_.X86.Pilot.fromSums h hlibc).pre fun _ hm => hm.toOld hal

end

end X86.Pilot.FromSums
