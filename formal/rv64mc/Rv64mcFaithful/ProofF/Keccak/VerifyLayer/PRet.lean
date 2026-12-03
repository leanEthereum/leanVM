/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PRet

  **The epilogue of `verify_layer`** (`GRet`, labels 1572 to 1586): the callee-saved registers reloaded from their
  slots (`Saved`), `sp` back to `top`, and the return to the contract's continuation with `C1572`'s `HeapPost`.

  ## Main results

  * `gRet_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelB

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap

/-- A slot of the frame at an 8-aligned offset is 8-aligned. -/
theorem slot_al {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) {k : Nat}
    (hk : k + 8 ≤ 0x4e0) (h8 : k % 8 = 0) : (V.sp + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  rw [(hO.slot hk).2]; have := hO.fr; omega

set_option rv_sym.heap true in
theorem gRet_proof : GRet := by
  intro V L need r M hO hC
  obtain ⟨h2, hsv, hfr, hst, hcode, hpost⟩ := hC
  have hp := hO.hp
  have hk := hO.hk
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp
  iterate 13
    · exact (hO.slot (off := _) (w := 8) (by decide)).1
    · exact slot_al hO (by decide) (by decide)
  · exact (hsv 0 (by decide)).trans hO.pre.1.1.1
  · show V.sp + 1248#64 = V.top
    have := hO.fr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, this.1]; omega
  · have := hO.fr
    refine ⟨?_, hsv 1 (by decide), hsv 2 (by decide), hsv 3 (by decide), hsv 4 (by decide), hsv 5 (by decide),
      hsv 6 (by decide), hsv 7 (by decide), hsv 8 (by decide), hsv 9 (by decide), hsv 10 (by decide),
      hsv 11 (by decide), hsv 12 (by decide)⟩
    show V.sp + 1248#64 = V.top
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, this.1]; omega
  · exact fun a h => h
  · exact hpost

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gRet_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gRet_proof
