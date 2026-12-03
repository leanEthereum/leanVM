/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.Ret

  **The return of `flushes_arith`** (`GRet`, label 880): from `CR` at a bound within `flushesArithP`, the `ret` to
  the contract's continuation with `FlushesArithPost` under `HeapPost` at `flushesArithP`.

  ## Main results

  * `gRet`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.Parts
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model

set_option rv_sym.heap true in
theorem gRet : GRet := by
  intro V L need hO D hD r M g lv hC
  obtain ⟨bs, h2, h1, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, hheap, hvec, hfr, hst, hcode⟩ := hC
  have hp := hO.fx.hp
  have hk := hO.hk
  unfold At
  rv_introT h2
  rv_symTH hp
  have htop : V.sp + 416#64 = V.top := by
    simp only [Ent.sp, BitVec.add_assoc]; exact BitVec.add_zero _
  obtain ⟨hA, hperm, hB, -⟩ := hheap
  refine hk _ _ ⟨⟨⟨htop, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩,
    fun a ha => hfr a fun hw => ha ?_,
    hst, g, lv, hA, ⟨fun b hb _ => hperm.symm.subset (List.mem_append_right _ hb), fun b hb hbl => ?_⟩,
    bs, hvec, hperm, fun b hb => (hB b hb).1⟩, hcode⟩
  · rcases hw with hw | hw
    · exact hw.heapW (fun b hb _ => hb) (by rw [hO.fx.hsp])
    · exact .inr (.inl hw)
  · rcases List.mem_append.1 (hperm.subset hb) with h | h
    · have := (hB b h).2; simp only [Ent.P, Ent.op, Ent.mul] at hD; omega
    · exact absurd h hbl

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.gRet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.gRet
