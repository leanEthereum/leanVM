/-
  Rv64mc.Proof.Runtime.AllocB

  The bump allocator's `alloc` under `Fits` (`AllocSpecB`): where the heap at entry holds the size asked for and `7`
  bytes of rounding, it returns `AllocSpec`'s block and never aborts. Unlike `AllocSpecT`, it holds at every
  environment whose heap ends at most at `HEAP_END` (`0x78000000`, the constant the code compares with), which
  `Windows` gives: the block ends within the lower end, so below `HEAP_END`, and the code takes the branch that
  stores it. So `HoldsT.within` applies to it and to every caller.

  ## Main definitions

  * `allocBudget`, `AllocSpecB`

  ## Main results

  * `total`, `AllocStop.budget`
-/

import Rv64mc.Proof.Runtime.AllocT
import Rv64mc.Core.HoldsB

namespace Rv64mc.Proof.Runtime.AllocB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.AllocT (AllocStop roundUp_toNat)
open Rv64mc.Gen.VerifierRv64.Bump.AsGlobalAlloc.Alloc (Link tmpl)

variable {env : Env}

/-- `alloc`'s budget: the size asked for, and up to `7` bytes rounding `NEXT` up to a multiple of `8`. -/
def allocBudget (regs : Reg → Word) (_m : MachineState) : Nat := (regs .x10).toNat + 7

/-- **`alloc` under `Fits`**: `AllocSpec`'s block, no abort. -/
def AllocSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m) (AllocPost env)

/-- `AllocStop` is a `BudgetStop` of `allocBudget`. -/
theorem AllocStop.budget {regs r' : Reg → Word} {m m' : MachineState} (h : AllocStop env regs m r' m') :
    BudgetStop env allocBudget regs m r' m' :=
  ⟨h.1, by have := h.2; unfold allocBudget; omega⟩

/-- **`alloc` never aborts where the heap holds the block**, at any heap end at most `HEAP_END`. -/
theorem total (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hnext : L.d_NEXT.addr = env.nextAddr) (hhalt : Runtime.Aborts env p L.halt.idx 0) : AllocSpecB env p i 0 := by
  have hd : L.d_NEXT.hi + L.d_NEXT.lo = env.nextAddr := hL.d_NEXT.trans hnext
  rv_autoT hp with [hL, hd] using [hhalt]
  all_goals
    have hhe := (‹Windows env _ _›).heapEnd_le
    have hN : (m.getMem env.nextAddr).toNat ≤ 0x78000000 := by
      have := hpre_5; unfold Env.next at this; omega
    have hS := roundUp_toNat (Nat.lt_of_le_of_lt hN (by decide))
    simp only [hd, BinOp.eval] at hc ⊢
    generalize ((if (m.getMem env.nextAddr &&& 7#64).ult 1#64 = true then (1 : Word) else 0) +
      18446744073709551615#64 &&& 8#64 - (m.getMem env.nextAddr &&& 7#64)) + m.getMem env.nextAddr = S at hS hc ⊢
    have hE : (S + regs .x10).toNat = S.toNat + (regs .x10).toNat := by
      rw [BitVec.toNat_add]
      omega
    have hx : (2013265920#64 : Word).toNat = 0x78000000 := by decide
    simp only [BitVec.le_def, BitVec.lt_def, hx] at hc
    have hfit := ‹Fits env allocBudget regs m›
    simp only [Fits, allocBudget, Env.next] at hfit
  all_goals first
    | exact Alloc.frame_setNext (by show (m.getMem env.nextAddr).toNat ≤ _; omega) (by omega)
    | exact Alloc.static_setNext hpre_4
    | (show (m.getMem env.nextAddr).toNat ≤ _; omega)
    | omega
    | (rw [Alloc.next_setNext]; omega)

end Rv64mc.Proof.Runtime.AllocB

/-- info: 'Rv64mc.Proof.Runtime.AllocB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.AllocB.total
