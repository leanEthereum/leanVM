/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Keep

  **What a form's clone keeps** (`Wf top lv`): the frame's slots and saved registers, the header, every element
  already in the vector and the source slice, since each lies above the frame's scratch slots or inside a block of
  `lv` (`ouMem_frame`).

  ## Main results

  * `not_wf_block`, `not_wf_above`, `not_wf_slot`
  * `Fx.mem_lv`, `ouMem_frame`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Basic

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier

variable {env : EnvH} {top : Word} {lv : List Hole}

/-- A word inside a block of `lv` in the heap is outside `Wf top lv`. -/
theorem not_wf_block (hsl : env.stackLimit.toNat + 176 ≤ top.toNat) {b : Hole} (hb : b ∈ lv)
    (hlo : env.alloc.bottom ≤ b.addr) (hhi : b.stop ≤ env.alloc.top)
    {y : Word} (hy : b.Mem y.toNat) : ¬ Wf env top lv y := by
  have := env.layout
  have := env.stat_le_stack
  have := env.alloc_ok.2.2.1
  simp only [Hole.Mem, Hole.stop] at hy hhi
  rintro (h | h | h | ⟨-, -, h⟩)
  · omega
  · omega
  · omega
  · exact h b hb ⟨hy.1, by simp only [Hole.stop]; omega⟩

/-- A word at or above the entry's stack top is outside `Wf top lv`, below the stack's end. -/
theorem not_wf_above (hsl : env.stackLimit.toNat ≤ top.toNat) {y : Word} (hy : top.toNat ≤ y.toNat) :
    ¬ Wf env top lv y := by
  have := env.layout
  have := env.stat_le_stack
  rintro (h | h | h | h) <;> omega

/-- A frame slot `top - c`, `c` in `[8, 104]` or `[144, 168]`, is outside `Wf top lv`. -/
theorem not_wf_slot (hsl : env.stackLimit.toNat + 176 ≤ top.toNat) {y : Word} {c : Nat}
    (hy : y.toNat = top.toNat - c) (hc : (8 ≤ c ∧ c ≤ 104) ∨ (144 ≤ c ∧ c ≤ 168)) : ¬ Wf env top lv y := by
  have := env.layout
  have := env.stat_le_stack
  rintro (h | h | h | h) <;> omega

/-- **A form's clone writes inside the contract's write set**, where `lv` holds every block in use at entry that
the call does not own. -/
theorem wf_heapW {env : EnvH} {top : Word} {lv live own : List Hole} {R0 : Reg → Word} {m0 : MachineState}
    {Out : (Reg → Word) → MachineState → Word → Prop} (hsp : R0 .x2 = top)
    (hsl : env.stackLimit.toNat + 176 ≤ top.toNat) (hlv : ∀ b ∈ live, b ∉ own → b ∈ lv) {y : Word}
    (h : Wf env top lv y) : HeapW env live own Out R0 m0 y := by
  rcases h with h | h | h | ⟨h1, h2, h3⟩
  · exact HeapW.stack h.1 (by rw [hsp]; omega)
  · exact HeapW.stack (by omega) (by rw [hsp]; omega)
  · exact HeapW.static h.1 h.2
  · exact HeapW.owned h1 h2 fun b hb hm => by
      by_contra hbo
      exact h3 b (hlv b hb hbo) hm

end Rv64mc.ProofF.Layout.SpecExtend
