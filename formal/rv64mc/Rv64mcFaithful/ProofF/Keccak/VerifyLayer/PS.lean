/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PS

  **V-S of `verify_layer`**: `iota`'s bit loop (`GS0`, labels 446 to 458): one position of the round constant, its
  weight added where the bit is set.

  ## Main results

  * `gS0`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelB
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunCount

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.ProofF.BytecodeNew.Members (ofNat_le ofNat_lt)

theorem gS0 : GS0 := by
  intro V L need seg z r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, bS, sptr, hseg, hz, hB, hTr, hIo, h25, h16, h15, h26, h23, h248, h250,
    h260, hwt, h11, h10, h21, h12, hacc⟩ := hC
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hcl, hcb, -⟩, hva⟩ := hO.vl
  obtain ⟨bm, bp, bw, -, -, -, hwv, hbs⟩ := hcl
  have hbv : ∀ b ∈ bw, b ∈ V.live := fun b hb => hcb b (by rw [hbs]; simp [hb])
  have hzl : z < V.c.weights.length := by have := hva.2.2.2.2.2.2.2.2.2.2; omega
  have rd := claim_vec_rd hO hB (off := 48) (by decide) (show EVecAtH V.m (V.ca + BitVec.ofNat 64 48) _ bw from hwv)
    hbv (z := z) hzl
  dsimp only at rd
  obtain ⟨e0, e8, hal, hlo, hhi, v0, v1⟩ := rd
  have hx12 : r .x12 = M.getMem (V.ca + BitVec.ofNat 64 (48 + 8)) + BitVec.ofNat 64 (16 * z + 8) := h12
  have hm8 : r .x12 + 0xfffffffffffffff8#64 = M.getMem (V.ca + BitVec.ofNat 64 (48 + 8)) +
      BitVec.ofNat 64 (16 * z) := by
    rw [hx12]; apply BitVec.eq_of_toNat_eq
    rw [Heap.toNat_neg (k := 8) rfl (by rw [e8]; omega), e8, e0]; omega
  have hgd : V.c.weights.getD z 0 = V.c.weights[z] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hzl, Option.getD_some]
  have v0' : M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) +
      BitVec.ofNat 64 (16 * z + 8) + 0xfffffffffffffff8#64) = (Model.limbs (V.c.weights.getD z 0)).1 := by
    rw [hgd, ← v0]; exact congrArg M.getMem (by rw [← hx12]; exact hm8)
  have v1' : M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) +
      BitVec.ofNat 64 (16 * z + 8)) = (Model.limbs (V.c.weights.getD z 0)).2 := by rw [hgd]; exact v1
  have hx10 : BitVec.ofNat 64 z + 1#64 = BitVec.ofNat 64 (z + 1) := BitVec.ofNat_add_ofNat ..
  have hx12' : M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) +
      BitVec.ofNat 64 (16 * z + 8) + 16#64 =
      M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) +
      BitVec.ofNat 64 (16 * (z + 1) + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  have hend : BitVec.ofNat 64 z + 1#64 = 64#64 ↔ z + 1 = 64 := by
    rw [hx10]; constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  have hacc0 := rcAcc_succ V.c.weights (rc V.shape V.step seg) z
  have h2 := hB.1
  have hR := And.intro h2 h12
  unfold At
  rv_introT hR
  rv_symTH hp stop [898, 722, 3502]
  rotate_left 2
  · rw [h23, h10] at hc
    exact absurd ((ofNat_le (by omega) (by omega)).1 hc) (by omega)
  all_goals rv_symTH hp stop [898, 722]
  all_goals rw [h10, h11] at hc_1; rw [h10, h26] at hc
  -- bit clear, past the bits
  · have hb : Model.bit64 (rc V.shape V.step seg) z = false := (bit_test _ hz).1 hc_1
    have he := hend.1 hc
    refine hk2 _ _ ⟨product, t1, pcap, pptr, bP, bS, sptr, hseg, ⟨rfl, hB.2⟩, hTr, hIo, h25, h16, h26, h23, h248,
      h250, h260, hwt, ?_, h21⟩
    rw [hb] at hacc0; simp only [Bool.false_eq_true, ite_false] at hacc0
    obtain rfl : z = 63 := by omega
    change LimbsIn (r .x27) (r .x8) (rcAcc V.c.weights (rc V.shape V.step seg) (63 + 1))
    unfold LimbsIn; rw [hacc0]; exact hacc
  -- bit clear, the next position
  · have hb : Model.bit64 (rc V.shape V.step seg) z = false := (bit_test _ hz).1 hc_1
    have he : z + 1 < 64 := by have := mt hend.2 hc; omega
    refine hk1 _ _ he ⟨product, t1, pcap, pptr, bP, bS, sptr, hseg, he, ⟨rfl, hB.2⟩, hTr, hIo, h25, h16, h15, h26,
      h23, h248, h250, h260, hwt, h11, (by show r .x10 + 1#64 = _; rw [h10, hx10]), h21, hx12', ?_⟩
    rw [hb] at hacc0; simp only [Bool.false_eq_true, ite_false] at hacc0
    change LimbsIn (r .x27) (r .x8) _; unfold LimbsIn; rw [hacc0]; exact hacc
  -- bit set, past the bits
  · have hb : Model.bit64 (rc V.shape V.step seg) z = true := by
      have := mt (bit_test _ hz).2 hc_1; simpa using this
    have he := hend.1 hc
    refine hk2 _ _ ⟨product, t1, pcap, pptr, bP, bS, sptr, hseg, ⟨rfl, hB.2⟩, hTr, hIo, h25, h16, h26, h23, h248,
      h250, h260, hwt, ?_, h21⟩
    rw [hb] at hacc0; simp only [ite_true] at hacc0
    obtain rfl : z = 63 := by omega
    change LimbsIn (M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights +
      GenF.Layouts.Vec.ptr)) + BitVec.ofNat 64 (16 * 63 + 8) + 0xfffffffffffffff8#64) ^^^ r .x27)
      (M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) +
        BitVec.ofNat 64 (16 * 63 + 8)) ^^^ r .x8) (rcAcc V.c.weights (rc V.shape V.step seg) (63 + 1))
    unfold LimbsIn; rw [hacc0, v0', v1']; obtain ⟨a1, a2⟩ := hacc
    rw [a1, a2]; exact ⟨BitVec.xor_comm _ _, BitVec.xor_comm _ _⟩
  -- bit set, the next position
  · have hb : Model.bit64 (rc V.shape V.step seg) z = true := by
      have := mt (bit_test _ hz).2 hc_1; simpa using this
    have he : z + 1 < 64 := by have := mt hend.2 hc; omega
    refine hk1 _ _ he ⟨product, t1, pcap, pptr, bP, bS, sptr, hseg, he, ⟨rfl, hB.2⟩, hTr, hIo, h25, h16, h15, h26,
      h23, h248, h250, h260, hwt, h11, (by show r .x10 + 1#64 = _; rw [h10, hx10]), h21, hx12', ?_⟩
    rw [hb] at hacc0; simp only [ite_true] at hacc0
    change LimbsIn (M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights +
      GenF.Layouts.Vec.ptr)) + BitVec.ofNat 64 (16 * z + 8) + 0xfffffffffffffff8#64) ^^^ r .x27)
      (M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) +
        BitVec.ofNat 64 (16 * z + 8)) ^^^ r .x8) _
    unfold LimbsIn; rw [hacc0, v0', v1']; obtain ⟨a1, a2⟩ := hacc
    rw [a1, a2]; exact ⟨BitVec.xor_comm _ _, BitVec.xor_comm _ _⟩

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gS0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gS0
