module

public import X86.Pilot.NC4BodyWalks4

/-!
# `skip::sums`' fold body (`New_call_4`): the mixed points' turn, what it needs (stage 4)

`MIXED_POINTS` and `CHI_RUNS` at their labels (`BP4`); the loads a turn's row reads (`RowLoads`) and the row's value
over them (`RowEval`, the products' algebra); the end of `block_sums`' loops (367).
-/

namespace X86.Pilot.NC4BodyModel5

open X86.Sym X86.Pilot.NC4Model X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel3
open X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyWalks4

@[expose] public section

section
variable [XHostV]

def tab2 : BitVec 64 := (Labels.label lab2).toBitVec
def tab5 : BitVec 64 := (Labels.label lab5).toBitVec

/-- The two tables at their labels, apart from the stack, the slots and each other. -/
structure BP4 (m : MachineData) : Prop where
  mAt : BytesAt m.dmem tab2 mixB
  cAt : BytesAt m.dmem tab5 chiB
  mNw : NoWrap tab2 2080
  cNw : NoWrap tab5 80
  mK : Apart tab2 2080 (T0 m) 93896
  cK : Apart tab5 80 (T0 m) 93896
  mO : Apart tab2 2080 (outS m) (oN m)
  cO : Apart tab5 80 (outS m) (oN m)
  mc : Apart tab2 2080 tab5 80

/-- What turn `t`'s row reads: the two slots of each copy, the weights, the old row. -/
def RowLoads (m : MachineData) (j r z t : Nat) (ra : Nat → Nat → BitVec 64) (E : Env) : Prop :=
  (∀ q < 5, ∀ i < 8, E.load 0 (6752 + 10368 * q + 64 * (mpP t - 2 * mpL t) + 8 * i) 8 =
      sv m j (jsN r z q) (mpP t - 2 * mpL t) i ∧
    E.load 0 (6752 + 10368 * q + 64 * (mpP t - mpL t) + 8 * i) 8 = sv m j (jsN r z q) (mpP t - mpL t) i) ∧
  (∀ x < 5, ∀ h < 2, ∀ k < 2, ∀ e < 4, E.load 0 (288 + 128 * x + 64 * h + 32 * k + 8 * e) 8 =
    wdW m (jsN r z x + 1600 * h + (4 * k + e))) ∧
  ∀ w < 32, E.load 0 (58592 + 256 * t + 8 * w) 8 = ra t w

/-- **A turn's row**: the old row XOR the products. -/
def RowEval : Prop :=
  ∀ (m : MachineData) (j r z t : Nat) (ra : Nat → Nat → BitVec 64) (E : Env), t < 130 → RowLoads m j r z t ra E →
    ∀ w < 32, (rowS t w).eval E = ra t w ^^^ contribRow m j r z t w

/-- The end of `block_sums`' loops (367). -/
structure H367 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (ra : Nat → Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 367)
  kz : Kz c m i j ra st

end

end

end X86.Pilot.NC4BodyModel5
