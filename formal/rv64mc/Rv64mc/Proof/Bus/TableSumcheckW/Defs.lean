/-
  Rv64mc.Proof.Bus.TableSumcheckW.Defs

  The functional total contract of `table_sumcheck` (index 54, `FnT`): `TableSumcheckT.PreT` with the corrected spec's
  `TableSumcheck.PreR` (the arguments' values, the transcript at `t`, the proof safe, the slot and the transcript in a
  caller's frame) to `TableSumcheckT.PostT` with `TableSumcheck.Post` (the mirror's `tableSumcheckRust`: `Ok` of its
  rows with the transcript at its last state where it returns, `Err` where it fails), writing at most
  `TableSumcheckT.Out`, or `a0 = 2`. `G` is the mirror's whole run from the entry's state `t`; the functional parts
  carry it at each cut as the rest of the run (`TableSumcheckW.Run`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `G`

  ## Main results

  * `ofT`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.Base
import Rv64mc.Proof.Bus.TableSumcheckW.Run
import Rv64mc.Spec.Bus.BusR
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bus.TableSumcheckW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (PreT PostT Out)
open Rv64mc.Spec.Bus

/-- The functional precondition: `PreT` and the corrected spec's `PreR`. -/
def PreF (env : Env) (tables : List Model.TableRust) (heights : List Nat) (forms : List (List Form))
    (cps fps eqp : List E) (target : E) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ TableSumcheck.PreR env tables heights forms cps fps eqp target t regs m

/-- The functional postcondition: `PostT` and the spec's `Post`. -/
def PostF (env : Env) (tables : List Model.TableRust) (heights : List Nat) (forms : List (List Form))
    (cps fps eqp : List E) (target : E) (t : Model.TState) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ TableSumcheck.Post env tables heights forms cps fps eqp target t regs m r' m'

/-- **The functional total contract of `table_sumcheck`.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ tables heights forms cps fps eqp target t,
    HoldsT env p i need (PreF env tables heights forms cps fps eqp target t)
      (PostF env tables heights forms cps fps eqp target t) Out AbortStop

/-- **Its windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ tables heights forms cps fps eqp target t,
    HoldsW env p i need (PreF env tables heights forms cps fps eqp target t)
      (PostF env tables heights forms cps fps eqp target t) Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun tables heights forms cps fps eqp target t => (h tables heights forms cps fps eqp target t).holds_abort_code

/-- The mirror's whole run from the entry's state. -/
def G (tables : List Model.TableRust) (heights : List Nat) (forms : List (List Form)) (cps fps eqp : List E)
    (target : E) (t : Model.TState) : Option (List (List E × List E) × Model.TState) :=
  (Model.tableSumcheckRust tables heights forms cps fps eqp target).run t

end Rv64mc.Proof.Bus.TableSumcheckW

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.ofT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.ofT
