module

public import NativeRustcVmArm.Bus.VerifyBusBalance.Common

/-! The states around reading the bytecode's value and filling the bus's bytecode point. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

abbrev memoryLow (L : LayoutW) (pt : Array EW) := pt.extract 0 L.logMemory
abbrev bytecodeLow (L : LayoutW) (pt : Array EW) := pt.extract 0 L.logBytecode
abbrev busPointBuf (m0 : MachineData) := off m0.regs.X2.toBitVec 144008
abbrev busPointValue (m0 : MachineData) := off m0.regs.X2.toBitVec 145624

/-- Read-only frame values needed by the claims, the bytecode point, and three sides. -/
structure ClaimInputs (m0 : MachineData) (L : LayoutW) (sp w pt tv : Array EW) (beta : EW)
    (d : Mem 64) : Prop where
  push : BusLayoutWAt d (loc m0 96) (pushL L)
  pull : BusLayoutWAt d (loc m0 1064) (pullL L)
  count : BusLayoutWAt d (loc m0 2032) (countL L)
  slotAt : NativeRustcVm.EWsAt d (loc m0 3000) sp.toList
  sp_size : sp.size = 4
  weights : NativeRustcVm.EWsAt d (loc m0 3096) w.toList
  w_size : w.size = 16
  betaAt : NativeRustcVm.EWAt d (loc m0 6952) beta
  tvAt : NativeRustcVm.EWsAt d (loc m0 3480) tv.toList
  tv_size : tv.size = 3
  pointAt : NativeRustcVm.EWsAt d (loc m0 3560) pt.toList
  pt_size : pt.size ≤ 63

/-- The three memory scalars and the two final counters. -/
structure ClaimScalars (m0 : MachineData) (mem : Array EW) (mf bf : EW) (d : Mem 64) : Prop where
  memAt : NativeRustcVm.EWsAt d (loc m0 6584) mem.toList
  mem_size : mem.size = 3
  mfAt : NativeRustcVm.EWAt d (loc m0 6904) mf
  bfAt : NativeRustcVm.EWAt d (loc m0 6928) bf

/-- All five column claims have been appended. The next block reads the bytecode's value. -/
structure AtValue [Labels] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (sp w pt tv mem : Array EW) (beta mf bf : EW) (s : TState) (m : MachineData) : Prop where
  fr : Fr m0 7072 verifyBusBalanceStack slots keep (outs m0) m
  run : (verifyBusBalance L).run s0 =
    (readScalar.run s).bind fun y ↦ some (resultOf L sp w beta pt tv mem mf bf y.1, y.2)
  inputs : ClaimInputs m0 L sp w pt tv beta m.dmem
  scalars : ClaimScalars m0 mem mf bf m.dmem
  x19 : m.regs.getXReg .X19 = m0.regs.X2
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x21 : (m.regs.getXReg .X21).toNat = pt.size
  x23 : (m.regs.getXReg .X23).toBitVec = loc m0 3560
  x22 : m.regs.getXReg .X22 = m0.regs.X0
  x25 : (m.regs.getXReg .X25).toNat = min L.logBytecode pt.size
  x26 : (m.regs.getXReg .X26).toNat = min L.logMemory pt.size
  x27 : (m.regs.getXReg .X27).toNat = L.logBytecode
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  cl : ClaimsWAt m.dmem m0.regs.X3.toBitVec (claimsOf L pt mem mf bf)

/-- The fourth phase starts with the completed framework claims, the bytecode's point and value,
and both indices. -/
structure AtFinal [Labels] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (sp w pt tv mem : Array EW) (beta mf bf value : EW) (s : TState) (m : MachineData) : Prop where
  fr : Fr m0 7072 verifyBusBalanceStack slots keep (outs m0) m
  hr : (verifyBusBalance L).run s0 = some (resultOf L sp w beta pt tv mem mf bf value, s)
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  cl : ClaimsWAt m.dmem m0.regs.X3.toBitVec (claimsOf L pt mem mf bf)
  hbp : NativeRustcVm.BufEWAt m.dmem (busPointBuf m0) 67 (bytecodeLow L pt ++ sp).toList
  hbv : NativeRustcVm.EWAt m.dmem (busPointValue m0) value
  inputs : ClaimInputs m0 L sp w pt tv beta m.dmem
  scalars : ClaimScalars m0 mem mf bf m.dmem
  mi : NativeRustcVm.EWAt m.dmem (loc m0 6680) (indexMle (memoryLow L pt))
  bi : NativeRustcVm.EWAt m.dmem (loc m0 6704) (indexMle (bytecodeLow L pt))
  valueAt : NativeRustcVm.EWAt m.dmem (loc m0 6656) value
  x0 : m.regs.X0 = gpowK (2 ^ L.logBytecode - 1)
  x19 : m.regs.getXReg .X19 = m0.regs.X2
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x21 : (m.regs.getXReg .X21).toNat = pt.size
  x23 : (m.regs.getXReg .X23).toBitVec = loc m0 3560
  x22 : (m.regs.getXReg .X22).toBitVec = off m0.regs.X2.toBitVec 142416
  x24 : m.regs.getXReg .X24 = 47472
  x25 : (m.regs.getXReg .X25).toBitVec = loc m0 5072
  x28 : m.regs.getXReg .X28 = 39560

end

end NativeRustcVmArm.Bus.VerifyBusBalance
