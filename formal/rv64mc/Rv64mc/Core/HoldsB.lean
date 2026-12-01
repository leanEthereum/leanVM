/-
  Rv64mc.Core.HoldsB

  The vocabulary of `MainSpecB`'s second contracts: a function's total contract with its stopping set narrowed from
  `AbortStop` (any abort) to the aborts that are not ruled out where it is called.

  * A contract whose precondition rules every abort out has no stopping set (`HoldsT`'s default). An allocating one
    asks in its precondition that the heap at entry holds its budget `B` (`Fits env B`): `NEXT + B ≤ heapEnd`.
  * **Its heap use is free** (`HoldsT.within`): a contract that holds at every environment whose heap ends lower
    (`Env.lowerHeap`) returns with `NEXT` at most `NEXT + B` of the entry. At the environment whose heap ends at
    `NEXT + B`, the memory frame's `NEXT ≤ heapEnd` is that bound, and both contracts describe the same runs, since
    the machine does not depend on the environment. A function that does not allocate has `B = 0`: `NEXT` is kept.
    So no proof states or proves a bound on `NEXT` for its own sake; a caller gets each callee's from the callee's
    family of contracts, which a `Table` theorem over every `env` (with environment facts that do not mention
    `heapEnd`) gives.
  * `BudgetStop env B`: the abort only when the heap at entry cannot hold `B`, the stopping set of a function whose
    budget its callers have not checked. From its total contract and its contract under `Fits` (`HoldsT.budget`).
    It weakens to `AbortStop` (`BudgetStop.abort`).

  ## Main definitions

  * `Env.lowerHeap`, `Fits`, `BudgetStop`

  ## Main results

  * `HoldsT.within`, `HoldsT.budget`, `BudgetStop.abort`, `Windows.lowerHeap`, `Env.lowerHeap_heapEnd`
-/

import Rv64mc.Core.AbortStop
import Rv64mc.Total.Combine
import Rv64mc.Total.ToContract

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- `env` with its heap ending at `h`, if that is no higher than its end. -/
def Env.lowerHeap (env : Env) (h : Word) : Env :=
  { env with
    heapEnd := if h.toNat ≤ env.heapEnd.toNat then h else env.heapEnd
    layout := by
      have := env.layout
      split <;> exact ⟨by omega, this.2⟩ }

theorem Env.lowerHeap_heapEnd {env : Env} {h : Word} (hh : h.toNat ≤ env.heapEnd.toNat) :
    (env.lowerHeap h).heapEnd = h := by
  simp only [Env.lowerHeap, hh, ↓reduceIte]

theorem Env.lowerHeap_heapEnd_le (env : Env) (h : Word) : (env.lowerHeap h).heapEnd.toNat ≤ env.heapEnd.toNat := by
  show (if h.toNat ≤ env.heapEnd.toNat then h else env.heapEnd).toNat ≤ _
  split <;> omega

/-- `Windows` at a lower heap end. -/
theorem Windows.lowerHeap {env : Env} {top : Word} {m : MachineState} (h : Windows env top m) (hE : Word) :
    Windows (env.lowerHeap hE) top m :=
  { h with heapEnd_le := by have := env.lowerHeap_heapEnd_le hE; have := h.heapEnd_le; omega }

/-- **The heap at entry holds `B` bytes**: `NEXT + B` at most the heap's end. -/
def Fits (env : Env) (B : (Reg → Word) → MachineState → Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  (env.next m).toNat + B regs m ≤ env.heapEnd.toNat

/-- **The abort, only when the heap at entry cannot hold `B` bytes.** -/
def BudgetStop (env : Env) (B : (Reg → Word) → MachineState → Nat) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = 2 ∧ env.heapEnd.toNat < (env.next m).toNat + B regs m

theorem BudgetStop.abort {env : Env} {B : (Reg → Word) → MachineState → Nat} {regs r' : Reg → Word}
    {m m' : MachineState} (h : BudgetStop env B regs m r' m') : AbortStop regs m r' m' :=
  h.1

namespace HoldsT

variable {env : Env} {p : Lprog (Op Reg) Reg} {f : Nat} {need : Nat}

/-- **A contract's heap use, from its contracts at lower heap ends**: a function whose contract holds at every
    `env.lowerHeap hE`, with no stopping set and a precondition that holds there when the entry's holds at `env` and
    `NEXT + B = hE`, returns with `NEXT` at most `NEXT + B` of the entry. -/
theorem within {Pre : Env → (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Post' : Word → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out' : Word → (Reg → Word) → MachineState → Word → Prop} {B : (Reg → Word) → MachineState → Nat}
    (h : HoldsT env p f need (Pre env) Post Out Stop)
    (hl : ∀ hE : Word, HoldsT (env.lowerHeap hE) p f need (Pre (env.lowerHeap hE)) (Post' hE) (Out' hE))
    (hpre : ∀ hE ret top regs m, HoldsT.pre env need (Pre env) ret top regs m →
      (env.next m).toNat + B regs m = hE.toNat → Pre (env.lowerHeap hE) regs m) :
    HoldsT env p f need (Pre env)
      (fun regs m r' m' => Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + B regs m) Out Stop := by
  intro Q ret top rest regs m ⟨⟨he, hs, hst, hn, hp, hal⟩, hw⟩ hstop hk
  by_cases hfit : (env.next m).toNat + B regs m ≤ env.heapEnd.toNat
  · have hlt := env.heapEnd.isLt
    have hEn : (BitVec.ofNat 64 ((env.next m).toNat + B regs m)).toNat = (env.next m).toNat + B regs m := by
      rw [BitVec.toNat_ofNat]; omega
    have hE := Env.lowerHeap_heapEnd (env := env) (h := BitVec.ofNat 64 ((env.next m).toNat + B regs m))
      (by omega)
    have hpart := (hl (BitVec.ofNat 64 ((env.next m).toNat + B regs m))).contract.contract (c' := stmtCtx)
      (fun _ _ _ => rfl) (fun _ _ => WinOk.nil) fun _ _ _ _ _ _ _ h => h
    have hP' := hpre _ _ _ _ _ ⟨⟨he, hs, hst, hn, hp, hal⟩, hw⟩ hEn.symm
    refine (h.contract.and_contract hpart (fun _ _ es _ h => ⟨es, h⟩) (fun _ _ => WinOk.nil)
      fun _ _ _ _ _ h => h) Q ret top rest regs m
      ⟨⟨⟨he, hs, hst, hn, hp, hal⟩, hw⟩, ⟨⟨he, hs, hst, ?_, hP', hal⟩, hw.lowerHeap _⟩⟩ hstop
      fun r' m' ⟨⟨⟨ha, hf, hs', hq⟩, hc⟩, ⟨⟨_, hf', _, _⟩, _⟩⟩ => hk r' m' ⟨⟨ha, hf, hs', hq, ?_⟩, hc⟩
    · show (env.next m).toNat ≤ (env.lowerHeap _).heapEnd.toNat
      rw [hE, hEn]; omega
    · have := hf'.2.1
      change (env.next m').toNat ≤ (env.lowerHeap _).heapEnd.toNat at this
      rw [hE, hEn] at this
      exact this
  · exact h Q ret top rest regs m ⟨⟨he, hs, hst, hn, hp, hal⟩, hw⟩ hstop
      fun r' m' ⟨⟨ha, hf, hs', hq⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs', hq, by have := hf.2.1; omega⟩, hc⟩

/-- **The budgeted stopping set**: a function's total contract (any abort) and its contract under `Fits env B` (no
    abort) give its contract with the abort only when the heap at entry cannot hold `B`. -/
theorem budget {Pre : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop} {B : (Reg → Word) → MachineState → Nat}
    (ht : HoldsT env p f need Pre Post Out AbortStop)
    (hf : HoldsT env p f need (fun regs m => Pre regs m ∧ Fits env B regs m) Post Out) :
    HoldsT env p f need Pre Post Out (BudgetStop env B) := by
  intro Q ret top rest regs m ⟨⟨he, hs, hst, hn, hp, hal⟩, hw⟩ hstop hk
  by_cases hfit : Fits env B regs m
  · exact hf Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hp, hfit⟩, hal⟩, hw⟩ (fun _ _ _ _ h => h.elim) hk
  · refine ht Q ret top rest regs m ⟨⟨he, hs, hst, hn, hp, hal⟩, hw⟩
      (fun fr st r' m' ha hacc => hstop fr st r' m' ⟨ha, ?_⟩ hacc) hk
    unfold Fits at hfit
    omega

end HoldsT

end Rv64mc

/-- info: 'Rv64mc.HoldsT.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.HoldsT.within

/-- info: 'Rv64mc.HoldsT.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.HoldsT.budget
