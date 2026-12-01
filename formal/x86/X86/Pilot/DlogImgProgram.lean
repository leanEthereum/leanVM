module

public import X86.Pilot.SweepLBProgram
public import X86.Pilot.SweepHintProgram
public import X86.Pilot.SweepHint2Program
public import X86.Pilot.SweepHint3Program
public import X86.Pilot.ImageFacts2

/-!
# The discrete-log chain in the program, `F64::inv`'s table from the loaded image

`GPow::dlog`, `GPow::log_below`, `execute::dlog_at` and `execute::log_at` (both postconditions) under their
preconditions with `F64::inv`'s steps (`F64Inv.stepBytes`) from `X86.Code.ImageLoaded` instead of assumed.
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg

@[expose] public section

variable [AllocModel] [XHostV]

/-- `Dlog.Pre` with no table: `F64::inv`'s steps from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : stack + 288 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (WD m) (stack + 296)
  wNw : NoWrap (WD m) (stack + 296)
  wG : Apart (WD m) (stack + 296) base size
  df : m.df = false
  sMap : Mapped m.dmem (selfOf m) 96
  sNw : NoWrap (selfOf m) 96
  sG : Apart (selfOf m) 96 base size
  sW : Apart (selfOf m) 96 (WD m) (stack + 296)
  rMap : Mapped m.dmem (retP m) 32
  rNw : NoWrap (retP m) 32
  rG : Apart (retP m) 32 base size
  rW : Apart (retP m) 32 (WD m) (stack + 296)
  rS : Apart (retP m) 32 (selfOf m) 96
  tNw : NoWrap F64Inv.T 128
  tG : Apart F64Inv.T 128 base size
  tW : Apart F64Inv.T 128 (WD m) (stack + 296)
  tR : Apart F64Inv.T 128 (retP m) 32
  tS : Apart F64Inv.T 128 (selfOf m) 96
  box : boxOf m.dmem (selfOf m) ≠ 0 → BabyOk m.dmem (boxOf m.dmem (selfOf m)) ∧
    Away m.dmem (boxOf m.dmem (selfOf m)) (WD m) (stack + 296) ∧ Away m.dmem (boxOf m.dmem (selfOf m)) (retP m) 32
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Dlog.Pre m where
  sp := h.sp
  al := h.al
  wMap := h.wMap
  wNw := h.wNw
  wG := h.wG
  df := h.df
  sMap := h.sMap
  sNw := h.sNw
  sG := h.sG
  sW := h.sW
  rMap := h.rMap
  rNw := h.rNw
  rG := h.rG
  rW := h.rW
  rS := h.rS
  tAt := ImageFacts2.f64Inv_steps h.img
  tNw := h.tNw
  tG := h.tG
  tW := h.tW
  tR := h.tR
  tS := h.tS
  box := h.box

/-- **`GPow::dlog`, `F64::inv`'s table from the image**: its contract under `PreImg`. -/
theorem dlogImg (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Dlog_53c7eb9e.offset) PreImg Dlog.Post :=
  (SweepDlogProgram.dlog h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.Dlog

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit

@[expose] public section

variable [AllocModel] [XHostV]

/-- `LogBelow.Pre` with no table: `F64::inv`'s steps from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : stack + 424 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (WL m) (stack + 432)
  wNw : NoWrap (WL m) (stack + 432)
  wG : Apart (WL m) (stack + 432) base size
  df : m.df = false
  gp : GPowOk m.dmem (selfOf m)
  aw : Away m.dmem (selfOf m) (WL m) (stack + 432)
  a88 : Away m.dmem (selfOf m) (selfOf m + BitVec.ofNat 64 88) 8
  sMap : Mapped m.dmem (selfOf m) 96
  sNw : NoWrap (selfOf m) 96
  sG : Apart (selfOf m) 96 base size
  sW : Apart (selfOf m) 96 (WL m) (stack + 432)
  bnd : (bndL m).toNat ≤ 2 ^ 30
  cl : mL m.dmem (selfOf m + BitVec.ofNat 64 56) < 2 ^ 36
  il : mL m.dmem (selfOf m + BitVec.ofNat 64 24) < 2 ^ 37
  cH : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 → 2 ≤ mN m.dmem (selfOf m + BitVec.ofNat 64 56) ∧
    mL m.dmem (selfOf m + BitVec.ofNat 64 56) < mN m.dmem (selfOf m + BitVec.ofNat 64 56)
  iH : mN m.dmem (selfOf m + BitVec.ofNat 64 24) ≠ 0 → 2 ≤ mN m.dmem (selfOf m + BitVec.ofNat 64 24) ∧
    mL m.dmem (selfOf m + BitVec.ofNat 64 24) < mN m.dmem (selfOf m + BitVec.ofNat 64 24)
  tNw : NoWrap F64Inv.T 128
  tG : Apart F64Inv.T 128 base size
  tW : Apart F64Inv.T 128 (WL m) (stack + 432)
  tS : Apart F64Inv.T 128 (selfOf m) 96
  box : Dlog.boxOf m.dmem (selfOf m) ≠ 0 → BoxOk m m.dmem (Dlog.boxOf m.dmem (selfOf m))
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : LogBelow.Pre m where
  sp := h.sp
  al := h.al
  wMap := h.wMap
  wNw := h.wNw
  wG := h.wG
  df := h.df
  gp := h.gp
  aw := h.aw
  a88 := h.a88
  sMap := h.sMap
  sNw := h.sNw
  sG := h.sG
  sW := h.sW
  bnd := h.bnd
  cl := h.cl
  il := h.il
  cH := h.cH
  iH := h.iH
  tAt := ImageFacts2.f64Inv_steps h.img
  tNw := h.tNw
  tG := h.tG
  tW := h.tW
  tS := h.tS
  box := h.box

/-- **`GPow::log_below`, `F64::inv`'s table from the image**: its contract under `PreImg`. -/
theorem gpowLogBelowImg (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Log_below_bcb8c248.offset) PreImg LogBelow.Post :=
  (gpowLogBelow h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.LogBelow

namespace X86.Pilot.ExecDlogAt

open X86.Sym X86.Code.F.Execute_dlog_at_8e8a41e6 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [AllocModel] [XHostV]

/-- `ExecDlogAt.Pre` with no table: `F64::inv`'s steps from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : stack + 400 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W 400 m) (stack + 432)
  wNw : NoWrap (W 400 m) (stack + 432)
  wG : Apart (W 400 m) (stack + 432) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  oG : Apart (outOf m) 32 base size
  oW : Apart (outOf m) 32 (W 400 m) (stack + 432)
  gMap : Mapped m.dmem (gOf m) 96
  gNw : NoWrap (gOf m) 96
  gG : Apart (gOf m) 96 base size
  gW : Apart (gOf m) 96 (W 400 m) (stack + 432)
  gO : Apart (gOf m) 96 (outOf m) 32
  tNw : NoWrap F64Inv.T 128
  tG : Apart F64Inv.T 128 base size
  tW : Apart F64Inv.T 128 (W 400 m) (stack + 432)
  tO : Apart F64Inv.T 128 (outOf m) 32
  tS : Apart F64Inv.T 128 (gOf m) 96
  box : Dlog.boxOf m.dmem (gOf m) ≠ 0 → Dlog.BabyOk m.dmem (Dlog.boxOf m.dmem (gOf m)) ∧
    Dlog.Away m.dmem (Dlog.boxOf m.dmem (gOf m)) (W 400 m) (stack + 432) ∧
    Dlog.Away m.dmem (Dlog.boxOf m.dmem (gOf m)) (outOf m) 32 ∧
    Dlog.Away m.dmem (Dlog.boxOf m.dmem (gOf m)) (gOf m) 96
  cell : cD m < 2 ^ 28 → CellD m
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : ExecDlogAt.Pre m where
  sp := h.sp
  al := h.al
  wMap := h.wMap
  wNw := h.wNw
  wG := h.wG
  df := h.df
  oMap := h.oMap
  oNw := h.oNw
  oG := h.oG
  oW := h.oW
  gMap := h.gMap
  gNw := h.gNw
  gG := h.gG
  gW := h.gW
  gO := h.gO
  tAt := ImageFacts2.f64Inv_steps h.img
  tNw := h.tNw
  tG := h.tG
  tW := h.tW
  tO := h.tO
  tS := h.tS
  box := h.box
  cell := h.cell

/-- **`execute::dlog_at`, `F64::inv`'s table from the image**: its contract under `PreImg`. -/
theorem execDlogAtImg (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_dlog_at_8e8a41e6.offset) PreImg ExecDlogAt.Post :=
  (execDlogAt h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.ExecDlogAt

namespace X86.Pilot.ExecLogAt

open X86.Sym X86.Code.F.Execute_log_at_8d4fe02a X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX
open X86.Pilot.ExtKit
open X86.Pilot.ExecDlogAt (cD segD offD pageD srcD loD hiD BoxD)

@[expose] public section

variable [AllocModel] [XHostV]

/-- `ExecLogAt.Pre` with no table: `F64::inv`'s steps from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  sp : stack + 536 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W 536 m) (stack + 560)
  wNw : NoWrap (W 536 m) (stack + 560)
  wG : Apart (W 536 m) (stack + 560) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 16
  oNw : NoWrap (outOf m) 16
  oG : Apart (outOf m) 16 base size
  oW : Apart (outOf m) 16 (W 536 m) (stack + 560)
  gp : GPowOk m.dmem (gOf m)
  aw : Away m.dmem (gOf m) (W 536 m) (stack + 560)
  a88 : Away m.dmem (gOf m) (gOf m + BitVec.ofNat 64 88) 8
  sMap : Mapped m.dmem (gOf m) 96
  sNw : NoWrap (gOf m) 96
  sG : Apart (gOf m) 96 base size
  sW : Apart (gOf m) 96 (W 536 m) (stack + 560)
  sO : Apart (gOf m) 96 (outOf m) 16
  ao : Away m.dmem (gOf m) (outOf m) 16
  cl : mL m.dmem (gOf m + BitVec.ofNat 64 56) < 2 ^ 36
  il : mL m.dmem (gOf m + BitVec.ofNat 64 24) < 2 ^ 37
  cH : mN m.dmem (gOf m + BitVec.ofNat 64 56) ≠ 0 → 2 ≤ mN m.dmem (gOf m + BitVec.ofNat 64 56) ∧
    mL m.dmem (gOf m + BitVec.ofNat 64 56) < mN m.dmem (gOf m + BitVec.ofNat 64 56)
  iH : mN m.dmem (gOf m + BitVec.ofNat 64 24) ≠ 0 → 2 ≤ mN m.dmem (gOf m + BitVec.ofNat 64 24) ∧
    mL m.dmem (gOf m + BitVec.ofNat 64 24) < mN m.dmem (gOf m + BitVec.ofNat 64 24)
  tNw : NoWrap F64Inv.T 128
  tG : Apart F64Inv.T 128 base size
  tW : Apart F64Inv.T 128 (W 536 m) (stack + 560)
  tS : Apart F64Inv.T 128 (gOf m) 96
  box : Dlog.boxOf m.dmem (gOf m) ≠ 0 → BoxL m.dmem (gOf m) (W 536 m) (Dlog.boxOf m.dmem (gOf m))
  cell : cD m < 2 ^ 28 → CellL m
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : ExecLogAt.Pre m where
  sp := h.sp
  al := h.al
  wMap := h.wMap
  wNw := h.wNw
  wG := h.wG
  df := h.df
  oMap := h.oMap
  oNw := h.oNw
  oG := h.oG
  oW := h.oW
  gp := h.gp
  aw := h.aw
  a88 := h.a88
  sMap := h.sMap
  sNw := h.sNw
  sG := h.sG
  sW := h.sW
  sO := h.sO
  ao := h.ao
  cl := h.cl
  il := h.il
  cH := h.cH
  iH := h.iH
  tAt := ImageFacts2.f64Inv_steps h.img
  tNw := h.tNw
  tG := h.tG
  tW := h.tW
  tS := h.tS
  box := h.box
  cell := h.cell

/-- **`execute::log_at`, `F64::inv`'s table from the image**: its contract under `PreImg`. -/
theorem execLogAtImg (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_log_at_8d4fe02a.offset) PreImg ExecLogAt.Post :=
  (execLogAt h hlibc).pre fun _ hm => hm.toOld

/-- **`execute::log_at`, its result slot still data memory, `F64::inv`'s table from the image.** -/
theorem execLogAtMImg (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_log_at_8d4fe02a.offset) PreImg ExecLogAt.PostM :=
  (execLogAtM h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.ExecLogAt
