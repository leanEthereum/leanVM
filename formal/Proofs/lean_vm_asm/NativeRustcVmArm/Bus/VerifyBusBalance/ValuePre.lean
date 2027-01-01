module

public import NativeRustcVmArm.Bus.VerifyBusBalance.FrameKeep

/-! The states around reading the bytecode's value and filling the bus's bytecode point. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

abbrev memoryLow (L : LayoutW) (pt : Array EW) := pt.extract 0 L.logMemory
abbrev bytecodeLow (L : LayoutW) (pt : Array EW) := pt.extract 0 L.logBytecode
abbrev busPointBuf (m0 : MachineData) := off m0.regs.X3.toBitVec lit% busBytecodePointOff
abbrev busPointValue (m0 : MachineData) := off m0.regs.X3.toBitVec lit% busBytecodeValueOff

/-- Read-only frame values needed by the claims, the bytecode point, and three sides. -/
structure ClaimInputs (m0 : MachineData) (L : LayoutW) (sp w pt tv : Array EW) (beta : EW)
    (d : Mem 64) : Prop where
  push : BusLayoutWAt d (loc m0 232) (pushL L)
  pull : BusLayoutWAt d (loc m0 1120) (pullL L)
  count : BusLayoutWAt d (loc m0 2008) (countL L)
  slotAt : NativeRustcVm.EWsAt d (loc m0 2896) sp.toList
  sp_size : sp.size = 4
  weights : NativeRustcVm.EWsAt d (loc m0 2992) w.toList
  w_size : w.size = 16
  betaAt : NativeRustcVm.EWAt d (loc m0 6968) beta
  tvAt : NativeRustcVm.EWsAt d (loc m0 3376) tv.toList
  tv_size : tv.size = 3
  pointAt : NativeRustcVm.EWsAt d (loc m0 3456) pt.toList
  pt_size : pt.size ≤ 63

/-- The three memory scalars and the two final counters. -/
structure ClaimScalars (m0 : MachineData) (mem : Array EW) (mf bf : EW) (d : Mem 64) : Prop where
  memAt : NativeRustcVm.EWsAt d (loc m0 6480) mem.toList
  mem_size : mem.size = 3
  mfAt : NativeRustcVm.EWAt d (loc m0 6920) mf
  bfAt : NativeRustcVm.EWAt d (loc m0 6944) bf

/-- All five column claims have been appended. The next block reads the bytecode's value. -/
structure AtValue [Labels] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW)
    (pub : Vector UInt64 4) (m0 : MachineData) (sp w pt tv mem : Array EW) (beta mf bf : EW)
    (s : TState) (m : MachineData) : Prop where
  fr : Fr m0 7088 verifyBusBalanceStack slots keep (outs m0) m
  run : (verifyBusBalance L pub).run s0 =
    (readScalar.run s).bind fun y ↦ some (resultOf L pub sp w beta pt tv mem mf bf y.1, y.2)
  inputs : ClaimInputs m0 L sp w pt tv beta m.dmem
  scalars : ClaimScalars m0 mem mf bf m.dmem
  x19 : m.regs.getXReg .X19 = m0.regs.X3
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x21 : m.regs.getXReg .X21 = m0.regs.X2
  x22 : (m.regs.getXReg .X22).toNat = pt.size
  x23 : (m.regs.getXReg .X23).toBitVec = loc m0 3456
  x24 : m.regs.getXReg .X24 = m0.regs.X0
  x26 : (m.regs.getXReg .X26).toNat = min L.logBytecode pt.size
  x27 : (m.regs.getXReg .X27).toNat = min L.logMemory pt.size
  x28 : (m.regs.getXReg .X28).toNat = L.logBytecode
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  cl : ClaimsWAt m.dmem m0.regs.X4.toBitVec (claimsOf L pt mem mf bf)

/-- The frame's word at `80 + 8 j`, for `j < 15`, holds the address of form `j + 3`, which
`b45` spills and `b53` empties the form through. -/
@[expose] def Spilled (m0 : MachineData) (d : Mem 64) : Prop :=
  ∀ j < 15, NativeRustcVm.WordAt d (loc m0 (80 + 8 * j))
    (UInt64.ofBitVec (off m0.regs.X3.toBitVec (lit% formBufBytes * (j + 3))))

theorem Spilled.of_keep {m0 : MachineData} {d d' : Mem 64} (h : Spilled m0 d)
    (hk : KeepIv [(80, 200)] m0 d d') : Spilled m0 d' := fun j hj ↦
  NativeRustcVm.Layout.WordAt.of_same (h j hj)
    (hk.sameIn (lo := 80) (hi := 200) (n := 8) (by simp) (by omega) (by omega)) le_rfl

/-- The sides start with the completed framework claims, the bytecode's point and value, the
public input's limbs and the three indices. -/
structure AtFinal [Labels] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW)
    (pub : Vector UInt64 4) (m0 : MachineData) (sp w pt tv mem : Array EW) (beta mf bf value : EW)
    (s : TState) (m : MachineData) : Prop where
  fr : Fr m0 7088 verifyBusBalanceStack slots keep (outs m0) m
  hr : (verifyBusBalance L pub).run s0 = some (resultOf L pub sp w beta pt tv mem mf bf value, s)
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  cl : ClaimsWAt m.dmem m0.regs.X4.toBitVec (claimsOf L pt mem mf bf)
  hbp : NativeRustcVm.BufEWAt m.dmem (busPointBuf m0) 67 (bytecodeLow L pt ++ sp).toList
  hbv : NativeRustcVm.EWAt m.dmem (busPointValue m0) value
  inputs : ClaimInputs m0 L sp w pt tv beta m.dmem
  scalars : ClaimScalars m0 mem mf bf m.dmem
  input : NativeRustcVm.EWsAt m.dmem (loc m0 6576) (inputLimbs pub (pt.getD 0 0)).toList
  ii : NativeRustcVm.EWAt m.dmem (loc m0 6648) (indexMle (pt.extract 0 1))
  mi : NativeRustcVm.EWAt m.dmem (loc m0 6672) (indexMle (memoryLow L pt))
  bi : NativeRustcVm.EWAt m.dmem (loc m0 6696) (indexMle (bytecodeLow L pt))
  valueAt : NativeRustcVm.EWAt m.dmem (loc m0 6552) value
  x0 : m.regs.X0 = gpowK (2 ^ L.logBytecode - 1)
  x19 : m.regs.getXReg .X19 = m0.regs.X3
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x22 : (m.regs.getXReg .X22).toNat = pt.size
  x23 : (m.regs.getXReg .X23).toBitVec = loc m0 3456
  x24 : (m.regs.getXReg .X24).toBitVec = off m0.regs.X3.toBitVec lit% busPointOff
  x26 : (m.regs.getXReg .X26).toBitVec = loc m0 4968
  x29 : (m.regs.getXReg .X29).toBitVec = off m0.regs.X3.toBitVec lit% (2 * formBufBytes)
  spill : Spilled m0 m.dmem

end

end NativeRustcVmArm.Bus.VerifyBusBalance
