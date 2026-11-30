/-
  Rv64mc.Proof.Bus.OnStackF

  `ColumnClaim::on_stack`'s functional total contract (`FnT`): from `OnStackT.PreT` and the windowed partial
  precondition's values (`OnStack.Pre`, `OnStackW.Bound`, sealed as `PreS`), it returns with `OnStackT.PostT` and
  `Model.onStackRust`'s answer at `sret` (`OnStack.Post`, sealed as `PostS`), or the run ends with `a0 = 2`. It is
  the total contract `OnStackT.specT` and the partial one `OnStackW.okW` combined (`ofW`, over `HoldsT.of_holdsW`,
  which hands the partial contract the total one's `Windows`). The sealed parts keep a caller's executor from
  splitting them.

  ## Main definitions

  * `PreS`, `PostS`, `PreF`, `PostF`, `FnT`

  ## Main results

  * `HoldsT.of_holdsW`, `preS`, `postS`, `ofW`
-/

import Rv64mc.Proof.Bus.OnStackW
import Rv64mc.Core.HoldsTOfHolds

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **A total contract and a windowed partial one give a total contract with both postconditions**: as
    `HoldsT.of_holds`, the partial contract's `Windows` at the stack pointer taken from the total one's. -/
theorem HoldsT.of_holdsW {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat}
    {Pre Pre' : (Reg → Word) → MachineState → Prop}
    {Post Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out Out' : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (ht : HoldsT env p f need Pre Post Out Stop)
    (hp : Holds env p f need (fun regs m => Pre' regs m ∧ Windows env (regs .x2) m) Post' Out') :
    HoldsT env p f need (fun regs m => Pre regs m ∧ Pre' regs m)
      (fun regs m r' m' => Post regs m r' m' ∧ Post' regs m r' m') Out Stop :=
  (ht.contract.and_contract hp.contract
      (fun _ _ _ _ h => ⟨[], Isa.step_ok_of_ext_not_ok (fun _ _ _ _ h => by cases h) h⟩)
      (fun _ _ => WinOk.nil) fun _ _ _ _ _ h => h).mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hw⟩ =>
      ⟨⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩, ⟨he, hs, hst, hn, ⟨hP', he.2 ▸ hw⟩, hal⟩⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨⟨ha, hf, hs, hq⟩, hc⟩, ⟨_, _, _, hq'⟩⟩ => ⟨⟨ha, hf, hs, hq, hq'⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc

namespace Rv64mc.Proof.Bus.OnStackF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Bus Rv64mc.Spec.Bus.OnStack

/-- The values `on_stack` reads, sealed: `OnStack.Pre` and every placement's `variables` at most `stack_log`. -/
@[irreducible] def PreS (env : Env) (l : Model.LayoutRust) (c : LeanVM.Protocol.Verifier.ColumnClaim)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  Pre env l c regs m ∧ OnStackW.Bound l

theorem preS {env : Env} {l : Model.LayoutRust} {c : LeanVM.Protocol.Verifier.ColumnClaim} {regs : Reg → Word}
    {m : MachineState} : PreS env l c regs m ↔ Pre env l c regs m ∧ OnStackW.Bound l := by
  unfold PreS; rfl

/-- `Model.onStackRust`'s answer at `sret`, sealed. -/
@[irreducible] def PostS (env : Env) (l : Model.LayoutRust) (c : LeanVM.Protocol.Verifier.ColumnClaim)
    (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Post env l c regs m r' m'

theorem postS {env : Env} {l : Model.LayoutRust} {c : LeanVM.Protocol.Verifier.ColumnClaim} {regs r' : Reg → Word}
    {m m' : MachineState} :
    PostS env l c regs m r' m' ↔ OptStackClaimAt env m m' (regs .x10) (Model.onStackRust l c) := by
  unfold PostS; rfl

/-- The functional precondition: `OnStackT.PreT` and `PreS`. -/
def PreF (env : Env) (l : Model.LayoutRust) (c : LeanVM.Protocol.Verifier.ColumnClaim) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  OnStackT.PreT env regs m ∧ PreS env l c regs m

/-- The functional postcondition: `OnStackT.PostT` and `PostS`. -/
def PostF (env : Env) (l : Model.LayoutRust) (c : LeanVM.Protocol.Verifier.ColumnClaim) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  OnStackT.PostT env regs m r' m' ∧ PostS env l c regs m r' m'

/-- **`on_stack`'s functional total contract**, for every layout and claim. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l c, HoldsT env p i need (PreF env l c) (PostF env l c) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize)
    AbortStop

/-- **The functional total contract** from the total one and the windowed partial proof. -/
theorem ofW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (ht : OnStackT.specT env p i need)
    (hp : ∀ l c, Holds env p i need (OnStackW.PreW env l c) (Post env l c)
      (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize)) : FnT env p i need := fun l c =>
  Multilinear.OwnSliceT.mono_pre (HoldsT.of_holdsW (Pre' := PreF env l c) (Post' := PostS env l c) ht
    ((hp l c).mono (fun _ _ h => ⟨(preS.mp h.1.2).1, OnStackW.extraW.mpr ⟨h.1.1, (preS.mp h.1.2).2, h.2⟩⟩)
      (fun _ _ _ _ _ h => by unfold PostS; exact h) fun _ _ _ _ h => h)) fun _ _ h => ⟨h.1, h⟩

end Rv64mc.Proof.Bus.OnStackF
