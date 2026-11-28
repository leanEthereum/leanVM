/-
  Rv64mc.Proof.Layout.ConstantB

  `constant` (162) never aborts where the heap at entry holds `Form::term`'s budget (`specB`): its one call is
  `Form::term` of the empty monomial on its stack, under `term`'s second contract (`TermB`). The proof is
  `ConstantT.total`'s.

  ## Main definitions

  * `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.ConstantT
import Rv64mc.Proof.Layout.TermB

namespace Rv64mc.Proof.Layout.ConstantB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Layout Rv64mc.Spec.Layout.Constant
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.ConstantT (SretWin)
open Rv64mc.Proof.Layout.TermB (termBudget)
open Rv64mc.Gen.Verifier.Layout.Constant (Link tmpl)

/-- The precondition with no abort: the total one and `Fits` of `Form::term`'s budget. -/
def PreB (env : Env) (value : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  (Pre env value regs m ∧ SretWin env regs m) ∧ Fits env termBudget regs m

/-- **`constant` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop :=
  ∀ value, HoldsT env p i need (PreB env value) (Post env (Model.constantRust value)) Term.Out

set_option rv_sym.heap true in
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hterm : TermB.specB env p L.term.idx) : specB env p i := by
  intro value
  rv_autoT hp with [hL] using [hterm [] value (env.next m) 8#64 0]

/-- `PreB` at the heap end `hE = NEXT + 47`: the result's slot `Owned`, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {value : E} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    {hE : Word} (h : HoldsT.pre env need (PreB env value) ret top regs m)
    (hle : (env.next m).toNat + termBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) value regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hP, hw, ha⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨hP, Multilinear.OwnSliceB.inWin_lower hw hP.2.2 hlim hn hge, ha⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`constant`'s heap use**: `NEXT` at most `47` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} (h : specB env p i)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i) (value : E) :
    HoldsT env p i need (PreB env value)
      (fun regs m r' m' => Post env (Model.constantRust value) regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + termBudget regs m) Term.Out :=
  HoldsT.within (Pre := fun e => PreB e value) (h value) (fun hE => hl hE value) fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.ConstantB

/-- info: 'Rv64mc.Proof.Layout.ConstantB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ConstantB.total
