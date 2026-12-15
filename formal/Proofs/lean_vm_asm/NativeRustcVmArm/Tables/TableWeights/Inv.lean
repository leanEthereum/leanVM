module

public import NativeRustcVmArm.Tables.TableWeights.Exec
public import NativeRustcVmArm.Spec.Tables
public import NativeRustcVmArm.Tables.Common
public import NativeRustcVm.Tables.Weights

/-! The 368-byte frame keeps the six weights contiguous. Between multiplications, just one
new weight is in the return slot; the next block writes it back before selecting its factor. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVm (EWAt wordOf)
open NativeRustcVm.Transcript NativeRustcVm.Tables NativeVm.Model

@[expose] public section

abbrev fb (m0 : MachineData) := frameBase m0 F
abbrev rg (d : MachineData) (r : XReg) := (d.regs.getXReg r).toBitVec
abbrev fw (m0 d : MachineData) (o : Nat) := (wordOf d.dmem (off (fb m0) o)).toBitVec
abbrev out (m0 : MachineData) := rg m0 .X0
abbrev n (m0 : MachineData) := m0.regs.X5.toNat
abbrev ep (m0 : MachineData) := rg m0 .X2
abbrev pt (m0 : MachineData) := rg m0 .X4
abbrev heights (m0 : MachineData) := rg m0 .X1
abbrev hword (m0 : MachineData) (j : Nat) := (wordOf m0.dmem (off (heights m0) (8 * j))).toBitVec
abbrev endPt (m0 : MachineData) := off (pt m0) (24 * n m0)
abbrev H (m0 : MachineData) := heightsOf m0.dmem (heights m0)
abbrev E (m0 : MachineData) := slice m0 m0.regs.X2 m0.regs.X3
abbrev P (m0 : MachineData) := slice m0 m0.regs.X4 m0.regs.X5
abbrev W (m0 : MachineData) (c : Nat) := twPrefix (H m0) (E m0) (P m0) c
abbrev ch (m0 : MachineData) (c : Nat) : EW := (P m0).getD c 0
abbrev adj (m0 : MachineData) (c : Nat) : EW := 1 + (E m0).getD c 0
abbrev fac (m0 : MachineData) (c : Nat) : EW := adj m0 c + ch m0 c

def limb (x : EW) (l : Fin 3) : UInt64 :=
  match l.val with | 0 => x.c0 | 1 => x.c1 | _ => x.c2

/-- The expected values at the frame's fixed slots. The empty-point branch only needs the
first two, set by the prologue. -/
def fixed (m0 : MachineData) : List (Nat × BitVec 64) := [(16, out m0), (72, rg m0 .X3)]
def setup (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(24, hword m0 4), (32, hword m0 3), (40, hword m0 2), (48, hword m0 1),
    (56, hword m0 0), (64, endPt m0)]

structure Live (m0 d : MachineData) : Prop where
  frame : Frame m0 F slots d
  same : SameOutside m0.dmem d.dmem (InRange (stackBelow m0 tableWeightsStack) tableWeightsStack)
  fields : ∀ p ∈ fixed m0, fw m0 d p.1 = p.2

structure Cfg (m0 d : MachineData) : Prop where
  fields : ∀ p ∈ setup m0, fw m0 d p.1 = p.2
  x19 : rg d .X19 = off (fb m0) 80
  x29 : rg d .X29 = hword m0 5

structure Cursor (m0 : MachineData) (c p : Nat) (d : MachineData) : Prop where
  x20 : rg d .X20 = off (pt m0) (24 * p)
  x21 : rg d .X21 = off (ep m0) (24 * c + 16)
  x22 : rg d .X22 = BitVec.ofNat 64 c

/-- The equality adjustment's low limb has not yet been added to the challenge; its other two
limbs were added by the equality-point branch. -/
structure Adj (m0 : MachineData) (c : Nat) (d : MachineData) : Prop where
  x8 : rg d .X8 = (adj m0 c).c0.toBitVec
  x24 : rg d .X24 = (ch m0 c).c1.toBitVec
  x23 : rg d .X23 = (ch m0 c).c2.toBitVec
  x25 : rg d .X25 = (fac m0 c).c1.toBitVec
  x26 : rg d .X26 = (fac m0 c).c2.toBitVec

/-- Once the low limb of the challenge is read, the two complete factors are in saved registers. -/
structure Factors (m0 : MachineData) (c : Nat) (d : MachineData) : Prop where
  x27 : rg d .X27 = (ch m0 c).c0.toBitVec
  x24 : rg d .X24 = (ch m0 c).c1.toBitVec
  x23 : rg d .X23 = (ch m0 c).c2.toBitVec
  x28 : rg d .X28 = (fac m0 c).c0.toBitVec
  x25 : rg d .X25 = (fac m0 c).c1.toBitVec
  x26 : rg d .X26 = (fac m0 c).c2.toBitVec

/-- During a turn `done` weights have been written back; the others still have their old values. -/
def Weights (m0 : MachineData) (c done : Nat) (d : MachineData) : Prop :=
  ∀ j : Fin 6, EWAt d.dmem (off (fb m0) (weightOff j))
    ((W m0 (if j.val < done then c + 1 else c)).getD j 0)

structure Head (m0 : MachineData) (c : Nat) (d : MachineData) : Prop where
  lt : c < n m0
  live : Live m0 d
  cfg : Cfg m0 d
  cursor : Cursor m0 c c d
  weights : Weights m0 c 0 d

structure Turn (m0 : MachineData) (c j : Nat) (d : MachineData) : Prop where
  live : Live m0 d
  cfg : Cfg m0 d
  cursor : Cursor m0 c (c + 1) d
  factors : Factors m0 c d
  weights : Weights m0 c j d
  product : EWAt d.dmem (off (fb m0) productOff) ((W m0 (c + 1)).getD j 0)

abbrev Goal [Host] (m0 : MachineData) (st : MachineState) :=
  st.pc = retOf m0 ∧ TableWeightsPost m0 st.data

end
end NativeRustcVmArm.Tables.TableWeights
