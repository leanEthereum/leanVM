/-
  Rv64mc.Table.BoolB2c5

  `MainSpecB`'s second contracts of wave 8's track B2c at the image, batch 5, at a plain `env` with `alloc`'s
  `hnext`:

  * `fromElemVecFormB`, `fromElemVecFormW`: `<Vec<Form> as SpecFromElem>::from_elem` (160) with no abort,
    `FromElemVecFormFreshT.PostT` (what `verify_bus_balance` uses) under `Fits` of `FromElemVecFormB.fevBudget` (read
    at entry: the result's block of `n` headers and one clone of the element per slot), and its heap use that budget;
    over `BoolB1a.allocW`, `BoolB1e18.cloneFormsW` (given `Vec<Form>::clone`'s two bounds' words in the static data),
    `RuntimeT.dropVecForm` and `RuntimeT.handleError`.
  * `sumChainAnyW`: `<E>::sum::<Chain<..>>` (34) over empty or well-formed iterators (`BusBalT.sumChainAny`, total
    with no stopping set and no allocation), keeping `NEXT` (`HoldsT.within` at budget `0`); with no `hnext`.

  ## Main results

  * `fromElemVecFormB`, `fromElemVecFormW`, `sumChainAnyW`
-/

import Rv64mc.Table.BoolB1e18
import Rv64mc.Proof.Layout.FromElemVecFormB
import Rv64mc.Proof.Bus.BusBalT.SideESum

namespace Rv64mc.Table.BoolB2c5

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hdc : DataRef.InData env
    [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
      (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
include hnext hdc

/-- `<Vec<Form> as SpecFromElem>::from_elem` with no abort. -/
theorem fromElemVecFormB :
    FromElemVecFormB.SpecB env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal :=
  FromElemVecFormB.total env _ _ Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.link
    Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.tmpl_eq
    Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.wf (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (BoolB1e18.cloneFormsW env hnext hdc) (RuntimeT.dropVecForm env)
    (RuntimeT.handleError env)

/-- Its heap use: `NEXT` at most `fevBudget` higher. -/
theorem fromElemVecFormW :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (FromElemVecFormB.PreB env)
      (fun regs m r' m' => FromElemVecFormFreshT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FromElemVecFormB.fevBudget regs m)
      Spec.Runtime.SretVecOut :=
  FromElemVecFormB.within (fromElemVecFormB env hnext hdc) fun hE => fromElemVecFormB (env.lowerHeap hE) hnext hdc

end

/-- **`<E>::sum::<Chain<..>>` keeps `NEXT`** (function 34). -/
theorem sumChainAnyW (env : Env) :
    HoldsT env (liftProg fns) Idx.Verifier.Field.E.SumChainIntoIterEIntoIterE 0 Proof.Bus.BusBalT.SumPreAny
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ => Proof.Bus.BusBalT.SumPreAny) (B := fun _ _ => 0)
    (Proof.Bus.BusBalT.sumChainAny Verifier.Field.E.SumChainIntoIterEIntoIterE.tmpl_eq)
    (fun hE => Proof.Bus.BusBalT.sumChainAny (env := env.lowerHeap hE)
      Verifier.Field.E.SumChainIntoIterEIntoIterE.tmpl_eq)
    fun _ _ _ _ _ h _ => h.1.2.2.2.2.1

end Rv64mc.Table.BoolB2c5

/-- info: 'Rv64mc.Table.BoolB2c5.fromElemVecFormB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c5.fromElemVecFormB

/-- info: 'Rv64mc.Table.BoolB2c5.fromElemVecFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c5.fromElemVecFormW

/-- info: 'Rv64mc.Table.BoolB2c5.sumChainAnyW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c5.sumChainAnyW
