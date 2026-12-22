module

public import ProverAsm.Bus.X64.Products.Slots.Effect

/-!
# A slot job's closure, in the trampoline's terms

The four `drain_into_slots` trampolines of `prove_products_with` (`SlotJobSpec`) each call one
closure per task: RDI a buffer of `24·k` bytes in the trampoline's frame, RSI the closure's
environment `y.env`, RDX the task. `SlotTaskSpec` is that closure's contract in the shape the
trampoline's proof uses: from `TaskPre` with the buffer and the task's other outputs `outs i`, the
task's values `val i` at the buffer and `Q i` of the memory after (`TaskPost`). Each job's closure
contract (`RmsSpec`, `FamsSpec`, `VMessageSpec`, `VFoldSpec`) gives it.

`OutsOk` ties the closure's other outputs to the job's effect: the bytes `Q i` states are `out i`'s,
`out i` writes only them (`OutLocal`, `loc`), and they lie in the job's `W`, not wrapping, pairwise apart and
nonempty.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters ProverAsm.Statement.Bus

@[expose] public section

/-- **The closure's contract on the slot job's tasks**: with `S` bytes of stack, on task `i` (RDX)
below `tasks`, RSI the environment, RDI the buffer of the task's `24·k`-byte value. -/
def SlotTaskSpec [Host] (S : Nat) (cl : Label) (y : SlotView) (tasks : Nat) (P : DataMem → Prop)
    (inputs : BitVec 64 → Prop) (val : Nat → List E) (outs : Nat → List (BitVec 64 × Nat))
    (Q : Nat → DataMem → Prop) : Prop :=
  ∀ i < tasks, SpecOrStop (Kraken.label! cl)
    (fun m ↦ TaskPre S inputs P ((reg m .rdi, 24 * y.k) :: outs i) m ∧ reg m .rsi = y.env ∧
      (reg m .rdx).toNat = i)
    (fun m m' ↦ TaskPost S ((reg m .rdi, 24 * y.k) :: outs i)
      (fun d ↦ EsAt d (reg m .rdi) (val i) ∧ Q i d) m m')

/-- The tasks' outputs: `out i` writes only the regions `outs i`, the bytes there that `Q i` states;
the regions are in `W`, nonempty, not wrapping and pairwise apart; each value is `k` scalars. -/
structure OutsOk (y : SlotView) (tasks : Nat) (W : BitVec 64 → Prop) (val : Nat → List E)
    (out : Nat → DataMem → DataMem) (outs : Nat → List (BitVec 64 × Nat))
    (Q : Nat → DataMem → Prop) : Prop where
  loc : OutLocal out fun i p ↦ InRegions (outs i) p
  inW : ∀ i < tasks, ∀ p, InRegions (outs i) p → W p
  pos : ∀ i < tasks, ∀ r ∈ outs i, 0 < r.2
  noWrap : ∀ i < tasks, ∀ r ∈ outs i, NoWrap r.1 r.2
  apart : ∀ i < tasks, (outs i).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  post : ∀ i < tasks, ∀ d d', Q i d' → ∀ p, InRegions (outs i) p → d'.get? p = (out i d).get? p
  len : ∀ i < tasks, (val i).length = y.k

/-- No output, as the message jobs have. -/
theorem outsOk_none (y : SlotView) (tasks : Nat) (W : BitVec 64 → Prop) (val : Nat → List E)
    (hlen : ∀ i < tasks, (val i).length = y.k) :
    OutsOk y tasks W val (fun _ d ↦ d) (fun _ ↦ []) (fun _ _ ↦ True) where
  loc := ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil,
    fun _ _ _ h ↦ h⟩
  inW _ _ _ h := absurd h.choose_spec.1 List.not_mem_nil
  pos _ _ _ h := absurd h List.not_mem_nil
  noWrap _ _ _ h := absurd h List.not_mem_nil
  apart _ _ := List.Pairwise.nil
  post _ _ _ _ _ _ h := absurd h.choose_spec.1 List.not_mem_nil
  len := hlen

end

end ProverAsm.Bus.X64.Products
