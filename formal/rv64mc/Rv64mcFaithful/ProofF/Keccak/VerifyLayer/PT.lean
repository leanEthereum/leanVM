/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PT

  **V-T of `verify_layer`**: `E::sum(mu)`'s entry (`GT0`, labels 459 to 464).
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelB
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending

theorem gT0 : GT0 := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, bS, sptr, hB, hTr, hIo, h21, h258, hio⟩ := hC
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hst := hO.pre.1.2.1
  have h2 := hB.1
  unfold At
  rv_introT h2
  rv_symTH hp stop [930]
  · exact (sl_win hO (off := 600) (by decide) (by decide)).1
  · exact (sl_win hO (off := 600) (by decide) (by decide)).2
  · refine hk _ _ ⟨product, t1, pcap, pptr, bP, bS, sptr, by decide, ⟨rfl, hB.2⟩, hTr, hIo, ?_, ?_, hio, ?_⟩
    · show r .x21 + 8#64 = _; rw [h21]
    · show r .x21 + 8#64 + M.getMem (V.sp + 600#64) <<< 4 = _
      rw [show M.getMem (V.sp + 600#64) = 16#64 from h258, h21, BitVec.add_assoc]; rfl
    · show LimbsIn 0#64 0#64 (Model.sumRust (V.c.mu.take 0))
      simp only [LimbsIn, Model.sumRust, List.take_zero, List.map_nil]
      constructor <;> decide

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gT0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gT0
