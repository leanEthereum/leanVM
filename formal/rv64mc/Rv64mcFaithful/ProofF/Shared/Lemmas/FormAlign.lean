/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.FormAlign

  **The heap conjunct of track B's `FormEvalPre`** (`Layout/FormEval/Defs.lean`) from a live set. `FormEvalPre`
  asks of a `Form`'s blocks `bs` that each lies in the heap and is 8-aligned. Every track L post names the result's
  blocks and puts them in the live set of `HeapPost`'s `AllocAt` (`live' ~ bufs ++ live.diff own`), and `Canon.block`
  gives each live block's place and alignment (`formEvalHeap`, `formEvalHeap_of_perm`). The conjunct speaks of
  blocks, not of a buffer's pointer: an empty `Form` owns no block, so its dangling pointer is never constrained.

  B's `FormAtH` and `TermAtH` are a pending copy of track L's (`Shared/Repr/Layout.lean`), word for word
  (`formAtH_iff`), so an L post's `FormAtH` is B's.

  Moved from `Layout/FormAlign.lean`; the names keep its namespace, `Rv64mc.ProofF.Layout.FormAlign`.

  ## Main results

  * `formEvalHeap`: the conjunct from `AllocAt` and `bs ⊆ live`
  * `formEvalHeap_of_perm`: the conjunct for the blocks an L post names
  * `formAtH_iff`
-/

import Rv64mcFaithful.ProofF.Layout.FormEval.Defs
import Rv64mcFaithful.ProofF.Shared.Repr.Layout

namespace Rv64mc.ProofF.Layout.FormAlign

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier

/-- **`FormEvalPre`'s heap conjunct**, exactly as it states it, for blocks in use in the allocator in memory. -/
theorem formEvalHeap {env : EnvH} {m : MachineState} {g : LHeap} {live bs : List Hole}
    (hA : AllocAt env.alloc m g live) (hb : ∀ b ∈ bs, b ∈ live) :
    ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 := by
  obtain ⟨⟨hbot, htop, hC, -⟩, -⟩ := hA
  intro b hm
  obtain ⟨-, h8, -, hlo, hhi⟩ := hC.block b (hb b hm)
  exact ⟨by rw [← hbot]; exact hlo, by rw [← htop]; exact hhi, Nat.mod_eq_zero_of_dvd h8⟩

/-- **The conjunct for the blocks an L post names**: `bufs` in a live set `live' ~ bufs ++ rest` of the allocator in
memory (`HeapPost`'s). -/
theorem formEvalHeap_of_perm {env : EnvH} {m : MachineState} {g : LHeap} {live' bufs rest : List Hole}
    (hA : AllocAt env.alloc m g live') (hp : live'.Perm (bufs ++ rest)) :
    ∀ b ∈ bufs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
  formEvalHeap hA fun _ hb => hp.mem_iff.2 (List.mem_append_left _ hb)

/-- **B's pending `FormAtH` is L's.** -/
theorem formAtH_iff {m : MachineState} {a : Word} {f : Form} {bs : List Hole} :
    FormEval.FormAtH m a f bs ↔ Shared.FormAtH m a f bs := Iff.rfl

/--
info: 'Rv64mc.ProofF.Layout.FormAlign.formEvalHeap' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms formEvalHeap

/--
info: 'Rv64mc.ProofF.Layout.FormAlign.formEvalHeap_of_perm' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms formEvalHeap_of_perm

end Rv64mc.ProofF.Layout.FormAlign
