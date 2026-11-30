module

public import X86.Pilot.SOCS48e
public import X86.Pilot.SOCS52e
public import X86.Pilot.SOCS81b

/-!
# `stack_open::commit`: the steps after `add_scalars`' return

`Rest55`: the steps `S55` to `S81`; with `S48` and `S52` they give `SOCCuts.Rest`. `rest55`: all proved, from the
callees' contracts: `sample_vec`'s with `self`'s first word zero (`SVz.PostZ`), `eq_sums`', `add_scalar`'s, `free`'s.
-/

namespace X86.Pilot.SOCCuts

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The steps after `grind`'s return. -/
structure Rest55 (K k : Nat) : Prop where
  s55 : S55 K k
  s60 : S60 K k
  s70 : S70 K k
  s77 : S77 K k
  s81 : S81 K k

theorem Rest55.rest {K k : Nat} (h48 : S48 K k) (h52 : S52 K k) (h : Rest55 K k) : Rest K k :=
  ⟨h48, h52, h.s55, h.s60, h.s70, h.s77, h.s81⟩

/-- **The steps after `grind`'s return**, from the callees' contracts. -/
theorem rest55 {K KE k : Nat} (hp : Placed X86.Code.F.Stack_open_commit.code k) (hK : 1128 ≤ K)
    (hKE : KE ≤ K + 16) (hsv : Spec (Labels.label SOCS55.svL) SampleVec.Pre SVz.PostZ)
    (hes : Spec (Labels.label SOCS60.esL) (LeafBalanceCallees.EqSums.Pre KE) (LeafBalanceCallees.EqSums.Post KE))
    (has : Spec (Labels.label SOCS70.asL) AddScalar.Pre AddScalar.Post)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) : Rest55 K k :=
  ⟨SOCS55.s55 hp hK hsv, SOCS60.s60 hp hKE hes, SOCS70.s70 hp hK has, SOCS77.s77 hp hfree, SOCS81.s81 hp⟩

end

end

end X86.Pilot.SOCCuts
