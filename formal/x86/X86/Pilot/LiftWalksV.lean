module

public import X86.Pilot.LiftWalks

/-!
# Pilot: `stack_open::basis::Terms::lift`'s pool task, the vector turns' splat (New_call_31)

`vOk` checks the `mul_unreduced` call of vector turn `k` (`LiftWalks.wV k`) writes within frame 192..352, where the
splat of `g` sits at 224..256: the turn's copies of `out` miss it, which `vSp` decides.
-/

namespace X86.Pilot.LiftWalks

open X86.Sym X86.Code.F.New_call_95ffed1d

@[expose] public section

/-- The splat's four words unwritten by vector turn `k`. -/
def vSp (k : Nat) : Bool :=
  match wV k with
  | some [lf] => (List.range 4).all fun j => loadSym lf.S.mem 0 (224 + 8 * j) 8 == .load 0 (224 + 8 * j) 8
  | _ => false

theorem v_sp : ∀ k < 8, vSp k = true := by decide +kernel

end

end X86.Pilot.LiftWalks
