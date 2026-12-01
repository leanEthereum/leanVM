module

public import X86.Pilot.ConstraintsProveBindDefs
import all X86.Pilot.ConstraintsProveWalksF
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: a table not joined (656 to 735)

Walk `w656`: `tau ≤ m` (the jump to 729, the panic and the fold refuted), the weight (table words 56 and 64) and `r`
(RCX, RDX) to `field::mul`: `E735` with the table unchanged but for its weight. `bindOk_of`: `BindOk` from `FoldOk`
and `TailOk`.
-/

namespace X86.Pilot.ConstraintsProveBind1

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveBindDefs
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveWalksF (S656)
open X86.Pilot.ConstraintsProveAccum2 (pair_lohi)
open X86.Pilot.ConstraintsProveAccumDefs (after_mul)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveInit (addB)
open X86.Pilot.ConstraintsProveSetupPre (n40)
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- Table `t` among the binds' tables at `t`. -/
theorem getD_bt (m : MachineData) (j : Nat) (s : RS) (r : V) {t : Nat} (ht : t < nA m) (hs : s.tabs.length = nA m) :
    ((nextOf m j s r).tabs.take t ++ (tabsAt m j s (nA m)).drop t).getD t tab0 = (tabsAt m j s (nA m)).getD t tab0 := by
  have hN : (nextOf m j s r).tabs.length = nA m := by
    rw [next_tabs m j s r hs, List.length_map, tabsAt_len m j s hs]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take, List.getElem?_drop,
    show t + (t - min t (nextOf m j s r).tabs.length) = t by omega]

theorem h8_ite (t a b : Nat) :
    ∀ i, 8 < (fun i => if i < t then 2 ^ a else 2 ^ b) i → 8 ∣ (fun i => if i < t then 2 ^ a else 2 ^ b) i :=
  fun i hr => by by_cases hi : i < t <;> simp only [hi, ↓reduceIte] at hr ⊢ <;> exact pow_dvd8 hr

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

end

end

end X86.Pilot.ConstraintsProveBind1
