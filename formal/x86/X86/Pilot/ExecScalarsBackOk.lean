module

public import X86.Pilot.ExecScalarsBackStep5

/-!
# `cpu::execute::execute_scalars`: the `MUL` back-solve

`mulBack`: `MulBackOk` from `Mem::cell`'s, `F128::inv`'s, `field::mul`'s and `Mem::put`'s contracts and the model's
product and inverse laws, the steps `b1` to `b10` chained (each takes the rest as its continuation).
-/

namespace X86.Pilot.ExecScalarsBack

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec
open X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMulDefs X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCellCall
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

/-- **The `MUL` back-solve** (355 to 420). -/
theorem mulBack {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k)
    (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    (hinvS : Spec (Labels.label invL) F128Inv.Pre F128Inv.Post) (hfm : FMulSpec) (hput : PutSpec)
    (hlaw : MulLaw S) (hinv : InvLaw S) : MulBackOk GR k := by
  intro m s ca cb cc mb st hj hA hbs
  have tail : ∀ {kn : W2} {tg : Nat} st', C403 GR k m s ca cb cc kn tg st' →
      Eventually stepX (MAt GR k m s ca cb cc 420 mb) st' := fun _ h =>
    b7 hp hinvS hj h fun _ h => b8 hp hfm hj h fun _ h => b9 hp hput hlaw hinv hbs h fun _ h => b10 hp h
  exact b1 hp hcell hj hA fun _ h1 => b2 hp hcell hj hbs h1 fun _ h2 => b3 hp hcell hj h2 fun _ h3 =>
    b4 hp hcell hj hbs h3 (fun _ h9 => b5 hp hcell hj h9 fun _ hk => b6b hp hcell hj hbs hk tail)
      (fun _ hk => b6a hp hcell hj hbs hk tail)

end

end X86.Pilot.ExecScalarsBack
