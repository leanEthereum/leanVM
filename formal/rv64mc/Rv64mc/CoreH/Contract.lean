/-
  Rv64mc.CoreH.Contract

  A heap-using function's two contracts in `heap-framework.md` 5.4's shape, over `HoldsTH`.

  * **`ContractH`, no abort**: for every ghost live set `live`, owned blocks `own` and top bound `τ`, from `Pre`,
    `HeapPre` (the ghost allocator in memory, `own` in use, the top at most `τ`) and `Room` for the peak `P`, the call
    returns with `HeapPost` at drift `D` (some ghost allocator in memory whose live set is a `PostRel` of `live`, and
    `Post` of it) and writes only `HeapW`: its stack, `Out`, the allocator's static and the heap outside the blocks it
    must keep (`Prot live own`).
  * **`ContractTH`, total**: the same without `Room`, allowed to stop with `HeapStop` (`ABORT` only without room).
    Sort-loop regions (`Bytecode::new`) get only `ContractH` (review F1, R2-4): `main` enters `Bytecode::new` on the
    fresh heap, where `Room` holds.

  `Post live own τ regs m r' m' live'` is the function's relation to its result; a contract that returns or regrows a
  buffer says there that the buffer is fresh or recycled (`b ∉ live ∨ b ∈ own`, review F1, R2-1), so that a caller can
  hand it to a later call (`HeapPost.trans`'s side condition).

  ## Main definitions

  * `HeapW`, `ContractH`, `ContractTH`

  ## Main results

  * `HeapW.stack`, `HeapW.out`, `HeapW.static`: what the write set contains
  * `HeapW.keeps`: a word outside the heap, the allocator's static, the stack and `Out` is kept
  * `HeapW.static_apart`: the write set misses the static data where `Out` does
-/

import Rv64mc.CoreH.HoldsT
import Rv64mc.Heap.Ghost

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- **A heap contract's write set**: its stack below the entry `sp`, `Out`, the allocator's static, and the heap
outside the blocks in use at entry that it does not own (`MayWriteH`). -/
def HeapW (env : EnvH) (live own : List Hole) (Out : (Reg → Word) → MachineState → Word → Prop)
    (regs : Reg → Word) (m : MachineState) : Word → Prop :=
  MayWriteH env.stackLimit env.alloc live own (regs .x2) (Out regs m)

/-- **The no-abort contract** of a function with peak `P` and drift `D`. -/
def ContractH (env : EnvH) (p : Lprog (Op Reg) Reg) (f need : Nat) (Pre : (Reg → Word) → MachineState → Prop)
    (Post : List Hole → List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → List Hole →
      Prop)
    (Out : (Reg → Word) → MachineState → Word → Prop) (P D : (Reg → Word) → MachineState → Nat) : Prop :=
  ∀ live own τ, HoldsTH env p f need
    (fun regs m => Pre regs m ∧ HeapPre env.alloc live own τ m ∧ Room env.alloc τ (P regs m))
    (fun regs m r' m' => HeapPost env.alloc live own τ (D regs m) (Post live own τ regs m r' m') m')
    (HeapW env live own Out)

/-- **The total contract**: `ContractH` without `Room`, stopping with `HeapStop` (`ABORT` only without room). -/
def ContractTH (env : EnvH) (p : Lprog (Op Reg) Reg) (f need : Nat) (Pre : (Reg → Word) → MachineState → Prop)
    (Post : List Hole → List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → List Hole →
      Prop)
    (Out : (Reg → Word) → MachineState → Word → Prop) (P D : (Reg → Word) → MachineState → Nat) : Prop :=
  ∀ live own τ, HoldsTH env p f need
    (fun regs m => Pre regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m r' m' => HeapPost env.alloc live own τ (D regs m) (Post live own τ regs m r' m') m')
    (HeapW env live own Out) (fun regs m r' m' => HeapStop env.alloc τ (P regs m) regs m r' m')

namespace HeapW

variable {env : EnvH} {live own : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
  {regs : Reg → Word} {m : MachineState} {a : Word}

theorem stack (hlo : env.stackLimit.toNat ≤ a.toNat) (hhi : a.toNat < (regs .x2).toNat) :
    HeapW env live own Out regs m a :=
  Or.inl ⟨hlo, hhi⟩

theorem out (h : Out regs m a) : HeapW env live own Out regs m a := Or.inr (Or.inl h)

theorem static (hlo : env.alloc.heap ≤ a.toNat) (hhi : a.toNat < env.alloc.heap + env.alloc.statSize) :
    HeapW env live own Out regs m a :=
  Or.inr (Or.inr (Or.inl ⟨hlo, hhi⟩))

/-- A free byte of the heap, in no block in use at entry. -/
theorem free (hlo : env.alloc.bottom ≤ a.toNat) (hhi : a.toNat < env.alloc.top)
    (hf : ∀ b ∈ live, ¬ b.Mem a.toNat) : HeapW env live own Out regs m a :=
  Or.inr (Or.inr (Or.inr ⟨hlo, hhi, fun ⟨b, hb, _, hm⟩ => hf b hb hm⟩))

/-- A byte of an owned block. -/
theorem owned (hlo : env.alloc.bottom ≤ a.toNat) (hhi : a.toNat < env.alloc.top)
    (hf : ∀ b ∈ live, b.Mem a.toNat → b ∈ own) : HeapW env live own Out regs m a :=
  Or.inr (Or.inr (Or.inr ⟨hlo, hhi, fun ⟨b, hb, hbo, hm⟩ => hbo (hf b hb hm)⟩))

/-- **What a heap contract's frame keeps outside the heap**: the caller's stack, the static data, the input. -/
theorem keeps {m' : MachineState} (h : FrameW (HeapW env live own Out regs m) m m')
    (hs : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat)) (ho : ¬ Out regs m a)
    (hh : a.toNat < env.alloc.bottom ∨ env.alloc.top ≤ a.toNat)
    (hst : a.toNat < env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat) :
    m'.getMem a = m.getMem a :=
  FrameH.keeps h hs ho hh hst

/-- **The write set misses the static data** where `Out` does. -/
theorem static_apart (hO : ∀ a, Out regs m a → a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat)
    (hw : HeapW env live own Out regs m a) : a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat := by
  have hl := env.layout
  have ho := env.alloc_ok.2.2.2.2
  rcases hw with h | h | h | h
  · omega
  · exact hO a h
  · omega
  · omega

end HeapW

end Rv64mc
