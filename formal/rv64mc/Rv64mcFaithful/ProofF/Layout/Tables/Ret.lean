/-
  Rv64mcFaithful.ProofF.Layout.Tables.Ret

  **The return of `tables`** (`GRet`, label 2820): from `CR` at a bound within `tablesP`, the `ret` to the
  contract's continuation with `TablesPost` under `HeapPost` at `tablesP`.

  ## Main results

  * `gRet`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Parts
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model

set_option rv_sym.heap true in
theorem gRet : GRet := by
  intro V L need hO D hD r M g lv hC
  obtain ⟨bs, h2, hregs, hheap, hvec, hfr, hst, hcode⟩ := hC
  have hp := hO.fx.hp
  have hk := hO.hk
  unfold At
  rv_introT h2
  rv_symTH hp
  · exact (hregs _ (by simp)).trans hO.pre.1.1.1
  have htop : V.sp + 1536#64 = V.top := by
    simp only [Ent.sp, BitVec.add_assoc]; exact BitVec.add_zero _
  obtain ⟨hA, hperm, hB, -⟩ := hheap
  refine hk _ _ ⟨⟨⟨htop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => hfr a fun hw => ha ?_,
    hst, g, lv, hA, ⟨fun b hb _ => hperm.symm.subset (List.mem_append_right _ hb), fun b hb hbl => ?_⟩,
    bs, hvec, fun b hb => (hB b hb).1, hperm⟩, hcode⟩
  all_goals try exact hregs _ (by simp)
  · rcases hw with hw | hw
    · exact hw.heapW (fun b hb _ => hb) (by rw [hO.fx.hsp])
    · exact .inr (.inl hw)
  · rcases List.mem_append.1 (hperm.subset hb) with h | h
    · have := (hB b h).2; unfold tablesP at hD ⊢; omega
    · exact absurd h hbl

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gRet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gRet
