/-
  Rv64mc.Proof.Layout.JumpConstraintsB

  `jump_constraints` (148) never aborts on at least fourteen columns where the heap at entry holds its 32-byte block
  and `alloc`'s rounding (`SpecB`): it reads `columns[5]`, `columns[12]`, `columns[13]` (`V_COND`, `W`, `B`), so the
  bounds checks pass, and `alloc` is called under `Fits` (`AllocB`), so its block is not null and
  `panic_nounwind_fmt` is reached on no path. The proof is `JumpConstraintsT.total`'s, with `alloc` through
  `AllocSpecB`. The columns are `Placed` (for `HoldsT.within`).

  ## Main definitions

  * `jcBudget`, `PreB`, `SpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.JumpConstraintsT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Layout.JumpConstraintsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.AllocB (AllocSpecB allocBudget)
open Rv64mc.Proof.Layout.JumpConstraintsT (PreT PostT)
open Rv64mc.Gen.Verifier.Layout.JumpConstraints (Link tmpl)

/-- `jump_constraints`' budget: the block of two `E`s and `alloc`'s rounding. -/
def jcBudget (_regs : Reg → Word) (_m : MachineState) : Nat := 39

/-- The precondition with no abort: `PreT`, at least fourteen columns, the columns `Placed`, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ 14 ≤ (regs .x12).toNat ∧ Placed env m (regs .x11) (16 * (regs .x12).toNat) ∧
    Fits env jcBudget regs m

/-- **`jump_constraints` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) SretVecOut

set_option rv_sym.heap true in
/-- The steps from the entry, under the precondition without the columns' `Placed` (with it, the closer times
    out). -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needA needM needF needP : Nat} (hnA : 80 + needA ≤ need) (hnM : 80 + needM ≤ need)
    (hnF : 80 + needF ≤ need) (hnP : 80 + needP ≤ need)
    (hal : AllocSpecB env p L.alloc.idx needA) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpf : Aborts env p L.panicNounwindFmt.idx needF) (hpb : Aborts env p L.panicBoundsCheck.idx needP) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ 14 ≤ (regs .x12).toNat ∧ Fits env jcBudget regs m)
      (PostT env) SretVecOut := by
  rv_autoT hp with [hL] using [hal, hmul, hpf, hpb]
  all_goals simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
  all_goals rv_closeT

/-- **`jump_constraints` with no abort**, with 80 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM needF needP : Nat} (hnA : 80 + needA ≤ need) (hnM : 80 + needM ≤ need)
    (hnF : 80 + needF ≤ need) (hnP : 80 + needP ≤ need)
    (hal : AllocSpecB env p L.alloc.idx needA) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpf : Aborts env p L.panicNounwindFmt.idx needF) (hpb : Aborts env p L.panicBoundsCheck.idx needP) :
    SpecB env p i need :=
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnM hnF hnP hal hmul hpf hpb)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hP, hl, _, hf⟩, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP, hl, hf⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `PreB` at the heap end `hE = NEXT + 39`: the result's slot `Owned` (below `NEXT` or above the stack pointer),
    the columns `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + jcBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, hsl⟩, h14, hpl, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw ?_ hn hge, ha, ?_⟩, h14, hpl, ?_⟩
  · rcases hp.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · rcases hsl with h0 | ⟨hw', ha'⟩
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw' hpl hn hge, ha'⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`jump_constraints`' heap use**: `NEXT` at most `39` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + jcBudget regs m)
      SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.JumpConstraintsB

/-- info: 'Rv64mc.Proof.Layout.JumpConstraintsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.JumpConstraintsB.total
