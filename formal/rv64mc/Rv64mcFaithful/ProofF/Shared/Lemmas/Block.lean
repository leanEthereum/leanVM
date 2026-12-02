/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Block

  **A block in use lies in the heap, 8-aligned**: what `AllocAt`'s canonical form (`Canon.block`) says of every block
  in use, in the form the slice and iterator bridges ask of a `Vec`'s buffer.

  ## Main results

  * `allocAt_block`
-/

import Rv64mc.Heap.Frame

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff

/-- **A block in use** lies inside the heap `[ae.bottom, ae.top)`, its address 8-aligned. -/
theorem allocAt_block {ae : AllocEnv} {m : MachineState} {h : LHeap} {lv : List Hole} (hat : AllocAt ae m h lv)
    {b : Hole} (hb : b ∈ lv) : ae.bottom ≤ b.addr ∧ b.addr + b.size ≤ ae.top ∧ b.addr % 8 = 0 := by
  obtain ⟨-, h8, -, hlo, hhi⟩ := hat.1.2.2.1.block b hb
  have e1 := hat.1.1
  have e2 := hat.1.2.1
  simp only [Hole.stop] at hhi
  exact ⟨e1 ▸ hlo, e2 ▸ hhi, Nat.mod_eq_zero_of_dvd h8⟩

end Rv64mc.ProofF.Shared
