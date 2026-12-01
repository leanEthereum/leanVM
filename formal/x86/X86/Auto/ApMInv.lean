module

public import X86.Auto.ApMKit
public import X86.Auto.ApMWalks
public import X86.Auto.ViewLoad
public import X86.Auto.ViewEntry
public import X86.Auto.EvArith
public import X86.Auto.Leaf
public meta import X86.Auto.ApMWalks
public meta import X86.Sym

/-!
# `apply_map`: the invariants and the entry

Turn `t` (0: the `g` stage, `[8, 16)`, one squaring per coefficient; 1: the `f` stage, `[0, 8)`, eight squarings) has
the cuts `A` (the turn's start: 23), `H` (the coefficient `j` = `(ghost 21 - ch) / 16 - o`, the accumulator (22, 23)
and the base (24, 25) after `j` coefficients: 39), `Mu` (back from `mul`, the product 40, 41: 48) and, in turn 1,
`Q` (the squaring counter 30, `k` of eight: 56) and `Z` (back from `try_map`: 82).
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

def oT (t : Nat) : Nat := if t = 0 then 8 else 0
def sqT (t : Nat) : Nat := if t = 0 then 1 else 8

theorem oT0 : oT 0 = 8 := rfl
theorem oT1 : oT 1 = 0 := rfl
theorem sqT0 : sqT 0 = 1 := rfl
theorem sqT1 : sqT 1 = 8 := rfl

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

def bT (m : MachineData) (t : Nat) : P := if t = 0 then vP m else mid m
omit [XHostV] [AllocModel] in
theorem bT0 : bT m 0 = vP m := rfl
omit [XHostV] [AllocModel] in
theorem bT1 : bT m 1 = mid m := rfl

def SG (m : MachineData) (t j : Nat) : P × P := stg m (oT t) (sqT t) (bT m t) j

def Keep (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = chA m ∧ g 19 = (vP m).1 ∧ g 20 = (vP m).2

/-- The coefficient index. -/
def jN (m : MachineData) (t : Nat) (g : Nat → BitVec 64) : Nat := ((g 21).toNat - (chA m).toNat) / 16 - oT t

omit [XHostV] [AllocModel] in
theorem jN1 (g : Nat → BitVec 64) : jN m 1 g = ((g 21).toNat - (chA m).toNat) / 16 := by
  unfold jN; rw [oT1]; rfl

/-- A turn's start. -/
def IA (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := Keep m g ∧ Wr m d.dmem

/-- The coefficient head: `j < 8` next. -/
def IH (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Wr m d.dmem ∧ (g 21).toNat = (chA m).toNat + 16 * (oT t + jN m t g) ∧ jN m t g < 8 ∧
    (g 22, g 23) = (SG m t (jN m t g)).1 ∧ (g 24, g 25) = (SG m t (jN m t g)).2

/-- Back from `mul`: the product. -/
def IM (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IH t m g d ∧ (g 40, g 41) = mulP (chP m (oT t + jN m t g)).1 (chP m (oT t + jN m t g)).2 (g 24) (g 25)

/-- Turn 1's flag word: its low bit is set. -/
def FlagOK (g : Nat → BitVec 64) : Prop := (g 32).getLsbD 0 = true

/-- Turn 1's squaring loop head: `k` of eight squarings done, the base squared `k` times, the product of `B_j`. -/
def IQ (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Wr m d.dmem ∧ (g 21).toNat = (chA m).toNat + 16 * (oT 1 + jN m 1 g) ∧ jN m 1 g < 8 ∧
    (g 22, g 23) = (SG m 1 (jN m 1 g)).1 ∧
    (g 40, g 41) = mulP (chP m (oT 1 + jN m 1 g)).1 (chP m (oT 1 + jN m 1 g)).2 (SG m 1 (jN m 1 g)).2.1
      (SG m 1 (jN m 1 g)).2.2 ∧
    (g 30).toNat < 8 ∧ (g 24, g 25) = sqn (g 30).toNat (SG m 1 (jN m 1 g)).2 ∧ FlagOK g

/-- Turn 1's start: the accumulator `Psi(value)`. -/
def IB (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IA m g d ∧ pxor (g 22, g 23) (g 40, g 41) = mid m

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

end

end

end X86.Auto.ApM
