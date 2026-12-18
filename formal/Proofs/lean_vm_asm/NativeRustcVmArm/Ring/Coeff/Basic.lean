module

public import NativeRustcVmArm.Ring.Coeff.Exec
public import NativeRustcVmArm.Ring.Frame
public import NativeRustcVmArm.Spec.Ring
public import NativeRustcVm.Ring.Math
public import NativeRustcVmArm.KeccakGkr.Common

namespace NativeRustcVmArm.Ring.Coeff

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring

@[expose] public section

abbrev fA (m : MachineData) := m.regs.X0.toBitVec
abbrev gA (m : MachineData) := m.regs.X1.toBitVec
abbrev oA (m : MachineData) := m.regs.X2.toBitVec
abbrev fb (m : MachineData) := base m 288
abbrev atF (m : MachineData) (o : Nat) := fb m + BitVec.ofNat 64 o
abbrev rowA (m : MachineData) (p : Nat) := oA m + BitVec.ofNat 64 (192 * p)
abbrev fP (m : MachineData) (p : Nat) := fA m + BitVec.ofNat 64 (24 * p)
abbrev fE (m : MachineData) (p : Nat) := NativeRustcVm.ewOf m.dmem (fP m p)

abbrev fl (m : MachineData) := NativeRustcVm.ewsOf m.dmem (fA m) 8
abbrev gl (m : MachineData) := NativeRustcVm.ewsOf m.dmem (gA m) 8
abbrev rc (m : MachineData) (p : Nat) := rcAt (fl m) (gl m).toArray p
abbrev gG (m : MachineData) (p b : Nat) := (rc m p).2.getD b 0

def prods (m : MachineData) (p b : Nat) : List EW := (List.range b).map fun j ↦ fE m p * gG m p j

def slots : List (Nat × XReg) :=
  [(240, .X29), (248, .X30), (256, .X22), (264, .X21), (272, .X20), (280, .X19)]

def keep : List XReg := [.X23, .X24, .X25, .X26, .X27, .X28]

abbrev CFr (m0 m : MachineData) := Fr m0 288 ringCoefficientsStack slots keep (InRange (oA m0) 1536) m

structure Body (m0 : MachineData) (p : Nat) (m : MachineData) : Prop where
  fr : CFr m0 m
  lt : p < 8
  x19 : (m.regs.getXReg .X19).toBitVec = fP m0 p
  x20 : (m.regs.getXReg .X20).toBitVec = rowA m0 p + BitVec.ofNat 64 96
  x21 : (m.regs.getXReg .X21).toBitVec = fb m0
  x22 : (m.regs.getXReg .X22).toNat = 8 - p

abbrev GG (m0 : MachineData) (p j : Nat) (m : MachineData) :=
  ∀ b < 8, NativeRustcVm.EWAt m.dmem (atF m0 (24 * b)) (gG m0 (if b < j then p + 1 else p) b)

abbrev Produced (m0 : MachineData) (p j : Nat) (m : MachineData) :=
  NativeRustcVm.EWsAt m.dmem (oA m0) ((rc m0 p).1.toList ++ prods m0 p j)

structure Head (m0 : MachineData) (p : Nat) (m : MachineData) : Prop extends Body m0 p m where
  g : GG m0 p 0 m
  out : Produced m0 p 0 m

structure MulD (m0 : MachineData) (p b : Nat) (m : MachineData) : Prop extends Body m0 p m where
  g : GG m0 p 0 m
  out : Produced m0 p b m
  prod : NativeRustcVm.EWAt m.dmem (atF m0 216) (fE m0 p * gG m0 p b)

structure SqD (m0 : MachineData) (p b : Nat) (m : MachineData) : Prop extends Body m0 p m where
  g : GG m0 p b m
  out : Produced m0 p 8 m
  sq : NativeRustcVm.EWAt m.dmem (atF m0 192) (gG m0 (p + 1) b)

structure Done (m0 m : MachineData) : Prop where
  fr : CFr m0 m
  out : NativeRustcVm.EWsAt m.dmem (oA m0) (rc m0 8).1.toList

abbrev envB (m0 : MachineData) (p : Nat) (m : MachineData) :=
  Env.ofMachine m [(fb m0, 288), (rowA m0 p, 192)]

end

end NativeRustcVmArm.Ring.Coeff
