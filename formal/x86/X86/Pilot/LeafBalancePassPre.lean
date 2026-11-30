module

public import X86.Pilot.LeafBalancePassPre4

/-!
# `prove_balance`: the pass's tasks' precondition (`passPre`)

`New_call_13`'s precondition (`NC13SpecY.PreY`: `PreX` and `EqPre`) at the entry of every range of the pass's
`dispatch`, from the cut at the call (`P1095`), the call's state and `TaskIn`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.NC13Model

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat}

/-- **The pass's tasks' precondition.** -/
theorem passPre (hK : 32 ≤ K) : PassPre C I k K Kc Kg D := by
  intro _ _ m hpre al be point ls lam j r L chi p st0 d1 h hcl s e m1 hse he hin
  obtain ⟨k1, k2, k3⟩ := pp_stack hin
  obtain ⟨e1, e2, e3⟩ := pp_env hpre hK h hcl hin
  obtain ⟨a1, a2, a3⟩ := pp_misc hpre hK h hcl hin hse he
  obtain ⟨t1, t2, t3, t4⟩ := pp_T hpre hK h hcl hin
  obtain ⟨o1, o2⟩ := pp_out hpre hK h hcl hin hse he
  have R := fun t (ht : t < 3) => pp_rows hpre hK h hcl hin ht
  have G := fun b task t j' (hg : Grp m1 b task t j') => pp_grp hpre hK h hcl hin hse he hg
  have hX : NC13Inv.PreX m1 :=
    { kLo := k1, kMap := k2, kNw := k3, df := hin.df, eMap := e1, eNw := e2, eAp := e3, rAl := a1, bNz := a2,
      sp := a3, rowsM := fun t ht => (R t ht).1, rMap := fun t ht => (R t ht).2.1, rNw := fun t ht => (R t ht).2.2.1,
      oMap := fun t ht => (R t ht).2.2.2.1, oNw := fun t ht => (R t ht).2.2.2.2, tMap := t1, tNw := t2, t0 := t3,
      t1 := t4, outMap := o1, outNw := o2, gMap := fun b task t j' hg => (G b task t j' hg).1,
      gNw := fun b task t j' hg => (G b task t j' hg).2, wAp := pp_wAp hpre hK h hcl hse he hin,
      gAp := pp_gAp hpre hK h hcl hse he hin, goAp := pp_goAp hpre hK h hcl hse he hin,
      eqOk := fun hne _ _ _ _ _ kk _ => pp_eqK hpre hK h hcl hin hne kk, zOut := pp_zOut hse he hin,
      zGrp := pp_zGrp hse he hin, zRd := pp_zRd hin, eqT := pp_eqT hpre hK h hcl hin hse he }
  exact ⟨hX, pp_eqPre hpre hK h hcl hin⟩

end

end

end X86.Pilot.LeafBalanceRound
