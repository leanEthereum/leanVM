module

public import X86.Pilot.ExecScalarsMulStep5
public import X86.Pilot.ExecScalarsXorOk

/-!
# `cpu::execute::execute_scalars`: the `MUL` arm

`mulOk`: the arm from its steps: to the back-solve (`m0`), the back-solve (`MulBackOk`), the two reads (`m1`, `x2`;
each read's growth bound from the model's bound on the reads), `field::mul` (`m3`, the model's product by `MulLaw`),
`put` (`m5`), `bump_access_counts` and the row (`x4`, `x5`, the table 1).
-/

namespace X86.Pilot.ExecScalarsMulOk

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsMulDefs
open X86.Pilot.ExecScalarsXorStep2 X86.Pilot.ExecScalarsXorStep4 X86.Pilot.ExecScalarsXorOk
open X86.Pilot.ExecScalarsMulStep0 X86.Pilot.ExecScalarsMulStep1 X86.Pilot.ExecScalarsMulStep3
open X86.Pilot.ExecScalarsMulStep5
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

/-- **The `MUL` arm**, from the callees' contracts, the product's law and the back-solve. -/
theorem mulOk {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hrd : ReadSpec) (hput : PutSpec)
    (hbump : BumpSpec) (hfm : FMulSpec) (hlaw : MulLaw S) (hback : MulBackOk GR k) : MulOk GR k := by
  intro m s r st ⟨a, b, c, hop⟩ hA hok
  rw [hop] at hok
  obtain ⟨ha, hb, hc, mb, hbs, hu1, hu2, mw, hpt, rfl⟩ := mul_ok hok
  rw [hlaw] at hpt
  exact (m0 GR hp hop hA ha hb hc).bind fun _ h0 => (hback m s _ _ _ mb _ hA.jt h0 hbs).bind fun _ h1 =>
    (m1 GR hp hrd h1 (ufit_of h1.dec.1 hu1)).bind fun _ h2 =>
      (x2 GR hp hrd h2 (ufit_of h2.dec.1 hu2)).bind fun _ h3 => (m3 GR hp hfm hA.jt h3).bind fun _ h4 =>
        (m5 GR hp hput h4 hpt).bind fun _ h5 => (x4 GR hp hbump h5 (by decide)).bind fun _ h6 =>
          x5 GR hp h6 (by decide)

end

end X86.Pilot.ExecScalarsMulOk
