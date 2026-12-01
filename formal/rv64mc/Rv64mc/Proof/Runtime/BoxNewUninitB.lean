/-
  Rv64mc.Proof.Runtime.BoxNewUninitB

  `Box::<T>::new_uninit`, `T` of 80 bytes, never aborts where the heap holds its block (`BoxNewUninitSpecB`): under
  `Fits` of `87` bytes (the block and `alloc`'s rounding), `BoxNewUninitT`'s block. `alloc` is called under `Fits`
  (`AllocB`), and its block starts at or above `NEXT`, so above the heap window's start: the null check's
  `panic_nounwind_fmt` is reached on no path. With `BoxNewUninitT.total`, `HoldsT.budget` gives the contract whose
  abort is only on a heap that cannot hold `87` bytes (`budgetT`).

  ## Main definitions

  * `boxBudget`, `BoxNewUninitSpecB`

  ## Main results

  * `total`, `budgetT`
-/

import Rv64mc.Proof.Runtime.BoxNewUninitT
import Rv64mc.Proof.Runtime.AllocB

namespace Rv64mc.Proof.Runtime.BoxNewUninitB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.AllocB (AllocSpecB allocBudget)
open Rv64mc.Gen.Alloc.Boxed.BoxNewUninit (Link tmpl)

/-- The budget: the 80-byte block and `alloc`'s rounding. -/
def boxBudget (_regs : Reg → Word) (_m : MachineState) : Nat := 87

/-- **`Box::<T>::new_uninit` under `Fits`**: `BoxNewUninitSpecT`'s block, no abort. -/
def BoxNewUninitSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Fits env boxBudget)
    (fun _ m r' m' => (r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80)

/-- **`Box::<T>::new_uninit` never aborts where the heap holds its block.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hn : 16 + needA ≤ need) (hal : AllocSpecB env p L.alloc.idx needA)
    (hpanic : Aborts env p L.panicNounwindFmt.idx needA) : BoxNewUninitSpecB env p i need := by
  rv_autoT hp with [hL] using [hal, hpanic]
  · decide
  all_goals
    have hb8 : env.stackLimit.toNat ≤ (top + 0xfffffffffffffff8#64).toNat := by
      rw [BitVec.toNat_add]; have := top.isLt; simp only [BitVec.toNat_ofNat]; omega
    have hnx := Env.next_setMem_stack (env := env) (m := m) (v := ret) hb8
  · -- `alloc`'s `Fits`
    rw [hnx]; unfold boxBudget at hpre_6; unfold allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, show (80#64 : Word).toNat = 80 by decide]
    omega
  · -- the null check: the block is at or above `NEXT`
    have := hpre_8.next_ge
    rw [hnx, hc] at hret1_16
    exact absurd hret1_16 (by simp only [BitVec.toNat_ofNat]; omega)
  · rw [hnx] at hret1_16
    rw [show (80#64 : Word).toNat = 80 by decide] at hret1_18
    exact ⟨hret1_16, Nat.le_of_eq hret1_18⟩

/-- **`Box::<T>::new_uninit` aborts only on a heap that cannot hold `87` bytes**, from its total contract. -/
theorem budgetT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (ht : BoxNewUninitT.BoxNewUninitSpecT env 80 p i need) (hb : BoxNewUninitSpecB env p i need) :
    HoldsT env p i need (fun _ _ => True) (fun _ m r' m' => (r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80)
      (Stop := BudgetStop env boxBudget) :=
  HoldsT.budget ht (Isa.TContract.mono hb (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨_, h5⟩, h6⟩, hw⟩ =>
    ⟨⟨h1, h2, h3, h4, h5, h6⟩, hw⟩) (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h)

end Rv64mc.Proof.Runtime.BoxNewUninitB

/-- info: 'Rv64mc.Proof.Runtime.BoxNewUninitB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.BoxNewUninitB.total
