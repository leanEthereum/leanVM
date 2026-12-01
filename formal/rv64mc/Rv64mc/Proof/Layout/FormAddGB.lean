/-
  Rv64mc.Proof.Layout.FormAddGB

  `<Form as Add>::add` with no abort and its heap use (`FormAddB`), its ghost values chosen by the state as
  `FormAddG` does for the functional contract: the precondition says that some `f`, `os` (and regions) satisfy
  `FormAddG.Extra` and the heap holds `asBudget f os`; the postcondition gives, for every such pair, the result
  holding `addRust f ⟨os⟩` and `NEXT` at most `asBudget f os` higher. Both are sealed (`AddScaledF.Hide`).

  ## Main definitions

  * `PreGB`, `PostGB`, `SpecGB`

  ## Main results

  * `specGB_of`
-/

import Rv64mc.Proof.Layout.FormAddG
import Rv64mc.Proof.Layout.FormAddB

namespace Rv64mc.Proof.Layout.FormAddGB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (OthV Hide hide_iff)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost)
open Rv64mc.Proof.Layout.FormAddG (Extra selfV_unique othV_unique)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- **The precondition**: `FormAddT.PreT`, and some values `Extra` whose budget the heap holds. -/
def PreGB (env : Env) (lo : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  APre env regs m ∧
    Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m ∧ Fits env (fun _ _ => asBudget f os) regs m)

/-- **The postcondition**: `FormAddT.PostT`, and for all values `Extra` the result holding `addRust f ⟨os⟩` and
    `NEXT` at most `asBudget f os` higher. -/
def PostGB (env : Env) (lo : Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  APost env regs m r' m' ∧
    Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m →
      SelfV env lo (regs .x10) m' (Model.addRust f ⟨os⟩).terms ∧
        (env.next m').toNat ≤ (env.next m).toNat + asBudget f os)

/-- **`<Form as Add>::add` with no abort and its heap use, its ghosts chosen by the state.** -/
def SpecGB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ lo, HoldsT env p i need (PreGB env lo) (PostGB env lo) FormAddT.OutT

theorem specGB_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ∀ f os lo lo2 hi2, HoldsT env p i need (FormAddB.PreB env f os lo lo2 hi2)
      (fun regs m r' m' => FormAddF.PostF env f os lo regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + asBudget f os) FormAddT.OutT) :
    SpecGB env p i need := by
  intro lo
  have hg := FormAddG.HoldsT.exists_ghost (env := env) (p := p) (i := i) (need := need)
    (P := fun (g : Form × List (List Nat × E) × Word × Word) => FormAddB.PreB env g.1 g.2.1 lo g.2.2.1 g.2.2.2)
    (R := fun g regs m r' m' => FormAddF.PostF env g.1 g.2.1 lo regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + asBudget g.1 g.2.1)
    (Out := FormAddT.OutT) (Stop := fun _ _ _ _ => False)
    fun g => h g.1 g.2.1 lo g.2.2.1 g.2.2.2
  refine Isa.TContract.mono hg (fun _ _ regs m ⟨⟨he, hs, hst, hn, ⟨hA, hX⟩, hal⟩, hw⟩ => ?_) ?_
    fun _ _ _ _ _ _ _ h => h
  · obtain ⟨f, os, lo2, hi2, ⟨hS, hlo, hO, hl⟩, hf⟩ := hide_iff.1 hX
    refine ⟨⟨he, hs, hst, hn, ⟨(f, os, lo2, hi2), ⟨?_, hS, hlo, hO, hl⟩, hf⟩, hal⟩, hw⟩
    unfold APre at hA; exact hA
  · intro _ _ regs m r' m' _ ⟨⟨ha, hf, hs, ⟨g, hP, ⟨hT, hV⟩, hN⟩⟩, hc⟩
    refine ⟨⟨ha, hf, hs, ?_, hide_iff.2 fun f os lo2 hi2 hX => ?_⟩, hc⟩
    · unfold APost; exact hT
    · obtain ⟨hS, -, hO, hl⟩ := hX
      obtain ⟨⟨-, hS0, -, hO0, hl0⟩, -⟩ := hP
      have ef : f = g.1 := by
        cases f; cases hf' : g.1
        rw [hf'] at hS0
        congr 1
        exact selfV_unique hS hS0
      have eo : os = g.2.1 := othV_unique hO hO0 (by omega)
      rw [ef, eo]; exact ⟨hV, hN⟩

end Rv64mc.Proof.Layout.FormAddGB
