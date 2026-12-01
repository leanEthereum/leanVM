module

public import X86.Pilot.CovDKit2

/-!
# `coverage::sorted_firsts`: phase one's comparison

`step197`: byte `t` of claims `order[r]` and `order[r - 1]`. Equal: the next byte; after all 64 the claims agree
(`eq_all`): `order[r]` dropped, phase two from `a = r`, `c = r + 1` (210), or at `r + 1 = n` the result `order[..r]`
(238). Differing (`eq_diff`): `order[r]` kept, phase one at `r + 1` (180), or at `r + 1 = n` the whole order (238).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup


@[expose] public section

/-- Phase two's start. -/
def σ197b : List (Nat × Sym) := [(55, ordAt (.bin .add .W64 (.var 54) (.lit 1))), (56, ordPrev)]

/-- The next byte. -/
def σ197c : List (Nat × Sym) := [(47, .bin .add .W64 (.var 57) (.bin .add .W64 (.var 59) (.lit 1))),
  (48, .bin .add .W64 (.var 58) (.bin .add .W64 (.var 59) (.lit 1)))]

/-- Phase one's next read. -/
def σ197e : List (Nat × Sym) := [(55, ordAt (.bin .add .W64 (.var 54) (.lit 1))),
  (56, .bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1))) (.lit 18446744073709551608))]

theorem firsts_eq (m0 : MachineData) : firsts m0 = CovModel.dedup (eqK m0) (sorted m0) := rfl

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The facts of phase one's comparison. -/
structure F197 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  db : DB m0 g d
  p1 : Ph1 m0 g d
  t : (g 59).toNat < 64

omit [XHostV] [AllocModel] in
theorem one_add (x : BitVec 64) (h : x.toNat + 1 < 2 ^ 64) : (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat =
    x.toNat + 1 := by
  rw [add_toNat (by rw [lit_toNat (by decide)]; omega), lit_toNat (by decide)]

end

end

end X86.Pilot.CovPass
