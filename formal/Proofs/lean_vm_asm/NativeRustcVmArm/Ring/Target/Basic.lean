module

public import NativeRustcVmArm.Ring.Frame
public import NativeRustcVmArm.Ring.Target.Exec
public import NativeRustcVmArm.Spec.Ring
public import NativeRustcVm.Ring.Math
public import NativeRustcVmArm.KeccakGkr.Common

namespace NativeRustcVmArm.Ring.Target

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring

@[expose] public section

abbrev oA (m : MachineData) := m.regs.X0.toBitVec
abbrev sA (m : MachineData) := m.regs.X1.toBitVec
abbrev fA (m : MachineData) := m.regs.X2.toBitVec
abbrev gA (m : MachineData) := m.regs.X3.toBitVec
abbrev fb (m : MachineData) := base m 1712
abbrev atF (m : MachineData) (o : Nat) := fb m + BitVec.ofNat 64 o

abbrev sl (m : MachineData) := arr m m.regs.X1 coeffCount
abbrev fl (m : MachineData) := arr m m.regs.X2 ringWidth
abbrev gl (m : MachineData) := arr m m.regs.X3 ringWidth
abbrev imgs (m : MachineData) := (sl m).map (fun x ↦ ringPsi x (gl m))
abbrev img (m : MachineData) (i : Nat) := ringPsi (NativeRustcVm.ewOf m.dmem (sA m + BitVec.ofNat 64 (24*i))) (gl m)
abbrev prod (m : MachineData) (p : Nat) := tTerm (imgs m) (fl m) p

def slots : List (Nat × XReg) :=
  [(1632, .X29), (1640, .X30), (1648, .X26), (1656, .X25), (1664, .X24), (1672, .X23),
    (1680, .X22), (1688, .X21), (1696, .X20), (1704, .X19)]

def keep : List XReg := [.X27, .X28]

/-- The caller's output is not written until the epilogue, so it may alias any input. -/
abbrev TFr (m0 m : MachineData) := Fr m0 1712 ringTargetStack slots keep (fun _ ↦ False) m

structure Inv (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  fr : TFr m0 m
  x19 : (m.regs.getXReg .X19).toBitVec = oA m0
  x20 : (m.regs.getXReg .X20).toBitVec = fA m0
  x21 : (m.regs.getXReg .X21).toBitVec = gA m0
  x22 : (m.regs.getXReg .X22).toBitVec = sA m0
  x23 : (m.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (24*i)
  x24 : (m.regs.getXReg .X24).toBitVec = atF m0 48
  pref : NativeRustcVm.EWsAt m.dmem (atF m0 48) ((imgs m0).toList.take i)

structure EvalCtx (m0 m : MachineData) : Prop where
  fr : TFr m0 m
  x19 : (m.regs.getXReg .X19).toBitVec = oA m0
  x20 : (m.regs.getXReg .X20).toBitVec = fA m0
  images : NativeRustcVm.EWsAt m.dmem (atF m0 48) (imgs m0).toList

abbrev envT (m0 m : MachineData) := Env.ofMachine m [(fb m0,1712)]

end

end NativeRustcVmArm.Ring.Target
