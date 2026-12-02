/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PS1

  **V-S of `verify_layer`, a segment's head** (`GS1`, labels 421 to 445): past the segments where the cursor reaches
  the kernel's end, otherwise the segment's round constant (bounds-checked) and weight loaded, `iota`'s prefix and the
  count spilled, to the bit loop's head. The round constant's index `(seg + 1) · depth - step - 1` is below 24
  (`seg_depth_le`), so the bounds check never fails; the transcript is kept across the stores by T's announced
  `TranscriptAtH.keep` (`TrKeepT`, a hypothesis until it lands).

  ## Main results

  * `rc_idx`, `sl_ne`, `low_ne_sl`, `ofNat_shl3`, `get3`, `gS1_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelB
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending

/-- **The round constant's index**, as the code computes it: `(seg + 1) · depth + !step`. -/
theorem rc_idx {seg d step : Nat} (hs : step < d) (hb : (seg + 1) * d ≤ 24) :
    (BitVec.ofNat 64 seg + 1#64) * BitVec.ofNat 64 d + ~~~(BitVec.ofNat 64 step) =
      BitVec.ofNat 64 (d * (seg + 1) - step - 1) := by
  have hd : d ≤ (seg + 1) * d := Nat.le_mul_of_pos_left d (by omega)
  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat, BitVec.ofNat_mul_ofNat,
    Nat.mul_comm d]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  generalize (seg + 1) * d = P at hb hd ⊢
  omega

/-- Two frame slots at different offsets are different words. -/
theorem sl_ne {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) {a b : Nat}
    (ha : a < 0x4e0) (hb : b < 0x4e0) (hab : a ≠ b) : V.sl a ≠ V.sl b := fun e => by
  have := congrArg BitVec.toNat e
  rw [show (V.sl a).toNat = _ from sl_toNat hO ha, show (V.sl b).toNat = _ from sl_toNat hO hb] at this
  have := hO.frame; omega

/-- A word below the frame is not a frame slot. -/
theorem low_ne_sl {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) {a : Nat}
    (ha : a < 0x4e0) {w : Word} (hw : w.toNat < V.env.stackLimit.toNat) : w ≠ V.sl a := fun e => by
  rw [e, show (V.sl a).toNat = _ from sl_toNat hO ha] at hw; have := hO.frame; omega

/-- `x <<< 3` of a small number. -/
theorem ofNat_shl3 (n : Nat) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- **A frame slot read past three stores into other slots.** -/
theorem get3 {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {X : MachineState} {a b c : Nat} {u v w : Word} (ha : a < 0x4e0) (hb : b < 0x4e0) (hc : c < 0x4e0) {off : Nat}
    (ho : off < 0x4e0) (h1 : off ≠ a) (h2 : off ≠ b) (h3 : off ≠ c) :
    (((X.setMem (V.sl a) u).setMem (V.sl b) v).setMem (V.sl c) w).getMem (V.sl off) = X.getMem (V.sl off) := by
  rw [MachineState.getMem_setMem_ne (sl_ne hO ho hc h3), MachineState.getMem_setMem_ne (sl_ne hO ho hb h2),
    MachineState.getMem_setMem_ne (sl_ne hO ho ha h1)]

set_option maxHeartbeats 370000 in
-- one executor run over four paths, the segment's kernel read, the round constants' table and the frame stores
set_option rv_sym.heap true in
theorem gS1_of (hTK : TrKeepT) : GS1 := by
  intro V L need seg r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, bS, sptr, hsn, hss, hB, hTr, hIo, h25, h16, h15, h26, h23, h14, h21,
    hio⟩ := hC
  obtain ⟨hPr, hS1, hck, ⟨scap, h2b0, hEB⟩, h210, h258, h1f0, h200, h228, hRc, h220, h230⟩ := id hIo
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  obtain ⟨-, -, -, -, -, hva⟩ := hO.vl
  obtain ⟨-, -, -, hd24, hsd, -, -, -, hk59, -, -⟩ := hva
  have hsdb := seg_depth_le (l := V.shape.logSteps) (by omega) hd24 hss
  have hidx := rc_idx (seg := seg) hsd hsdb
  rw [← h228] at hidx
  have hidx' : (BitVec.ofNat 64 seg + 1#64) * BitVec.ofNat 64 V.shape.depth + M.getMem (V.sp + 552#64) =
      BitVec.ofNat 64 (V.shape.depth * (seg + 1) - V.step - 1) := hidx
  obtain ⟨rc1, rc2, rc3, rc4⟩ := hRc
  have hsl := hO.pre.2.stackLimit_ge
  have hsdb' : V.shape.depth * (seg + 1) ≤ 24 := by rw [Nat.mul_comm]; exact hsdb
  have htab : M.getMem (V.sp + 536#64) = M.getMem (V.sl 0x218) := rfl
  have hrcw : (M.getMem (V.sp + 536#64) + BitVec.ofNat 64 (8 * (V.shape.depth * (seg + 1) - V.step - 1))).toNat =
      (M.getMem (V.sl 0x218)).toNat + 8 * (V.shape.depth * (seg + 1) - V.step - 1) := by
    rw [BitVec.toNat_add, htab, BitVec.toNat_ofNat]; omega
  have hX : M.getMem (V.sp + 536#64) + ((BitVec.ofNat 64 seg + 1#64) * BitVec.ofNat 64 V.shape.depth +
      M.getMem (V.sp + 552#64)) <<< 3 =
      M.getMem (V.sp + 536#64) + BitVec.ofNat 64 (8 * (V.shape.depth * (seg + 1) - V.step - 1)) := by
    rw [hidx', ofNat_shl3 _]
  -- the segments' kernel
  obtain ⟨hbuf, hle, hlt, hEL⟩ := hEB
  have hkl : (Model.eqKernelRust (V.c.point.drop V.pb)).length = 2 ^ (V.c.point.length - V.pb) := by
    rw [eqKernelRust_length (by simp only [List.length_drop]; unfold Ent.pb; omega), List.length_drop]
  have hpos : 1 ≤ 2 ^ (V.c.point.length - V.pb) := Nat.one_le_two_pow
  rw [hkl] at hle
  simp only [GenF.Layouts.E.byteSize] at hbuf hlt
  obtain ⟨b, rfl, hba, hbs⟩ : ∃ b, bS = [b] ∧ b.addr = sptr.toNat ∧ b.size = alignSize (16 * scap) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
    · omega
    · exact ⟨b, h1, h2, h3⟩
  have hbo := own_block hO hB.2.2.2.2.2 (b := b) (by simp)
  have hal := Drop.VecVecForm.le_alignSize (16 * scap)
  have hnseg : V.nseg ≤ 2 ^ (V.c.point.length - V.pb) := Nat.min_le_right _ _
  have hend : sptr + BitVec.ofNat 64 (16 * seg) = M.getMem (V.sp + 560#64) ↔ seg = 2 ^ (V.c.point.length - V.pb) := by
    rw [show M.getMem (V.sp + 560#64) = M.getMem (V.sl 0x230) from rfl, h230]
    constructor
    · intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
    · intro e; rw [e]
  have hR := And.intro hB.1 (And.intro h16 (And.intro h25 (And.intro h15 h14)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [898, 918, 3596]
  -- past the segments
  · have he := hend.1 hc
    have hn : seg = V.nseg := by unfold Ent.nseg; omega
    refine hk2 _ _ hn ⟨product, t1, pcap, pptr, bP, [b], sptr, ⟨rfl, hB.2⟩, hTr, hIo, h21, h258, ?_⟩
    rw [← iotaAcc_nseg V (by unfold Ent.pb; omega), ← hn]; exact hio
  all_goals have hsn' : seg < 2 ^ (V.c.point.length - V.pb) := by have := mt hend.2 hc_1; omega
  all_goals have rc2' := inWindow_iff.1 rc2
  all_goals try (rw [hX])
  all_goals try (simp only [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · rw [inWindow_iff, hrcw]; omega
  -- into the segment: the bit loop's head
  · have hn : seg < V.nseg := by unfold Ent.nseg; exact Nat.lt_min.2 ⟨hss, hsn'⟩
    have t592 := show (V.sl 592).toNat = _ from sl_toNat hO (by decide)
    have t608 := show (V.sl 608).toNat = _ from sl_toNat hO (by decide)
    have t584 := show (V.sl 584).toNat = _ from sl_toNat hO (by decide)
    have hK3 : KeepHi V M (((M.setMem (V.sl 592) (r .x24)).setMem (V.sl 608) (r .x20)).setMem (V.sl 584)
        (BitVec.ofNat 64 (V.shape.segments - seg) + 18446744073709551615#64)) :=
      ((KeepHi.store (by omega) (by omega)).trans (KeepHi.store (by omega) (by omega))).trans
        (KeepHi.store (by omega) (by omega))
    have hsv : Saved V (((M.setMem (V.sl 592) (r .x24)).setMem (V.sl 608) (r .x20)).setMem (V.sl 584)
        (BitVec.ofNat 64 (V.shape.segments - seg) + 18446744073709551615#64)) := fun k hk => by
      simp only [savedRegs, List.length_cons, List.length_nil] at hk
      rw [get3 hO (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)]
      exact hB.2.1 k (by simpa [savedRegs] using hk)
    have hB3 := base_keep (r' := fun _ => V.sp) hO hB hK3 (static_keep hB.2.2.2.1 hK3)
      (by simp only [MachineState.code_setMem]) hsv rfl
    have hw56 := hdr_kept hO hB (k := 56) (by decide)
    have e56 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)).toNat =
      V.ca.toNat + 56 := hw56.1
    have hca : (((M.setMem (V.sl 592) (r .x24)).setMem (V.sl 608) (r .x20)).setMem (V.sl 584)
        (BitVec.ofNat 64 (V.shape.segments - seg) + 18446744073709551615#64)).getMem
          (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) =
        M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) :=
      (hdr_kept_w hO hB3 ⟨by rw [e56]; omega, by rw [e56]; omega⟩).trans
        (hdr_kept_w hO hB ⟨by rw [e56]; omega, by rw [e56]; omega⟩).symm
    have hw8 := hdr_kept hO hB (k := 8) (by decide)
    have e8 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)).toNat =
      V.ca.toNat + 8 := hw8.1
    have hmu : muPtr V (((M.setMem (V.sl 592) (r .x24)).setMem (V.sl 608) (r .x20)).setMem (V.sl 584)
        (BitVec.ofNat 64 (V.shape.segments - seg) + 18446744073709551615#64)) = muPtr V M :=
      (hdr_kept_w hO hB3 ⟨by rw [e8]; omega, by rw [e8]; omega⟩).trans
        (hdr_kept_w hO hB ⟨by rw [e8]; omega, by rw [e8]; omega⟩).symm
    have hsx : sptr.toNat + 16 * seg + 16 ≤ b.addr + b.size := by omega
    have e16 : (sptr + BitVec.ofNat 64 (16 * seg)).toNat = sptr.toNat + 16 * seg := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e168 : (sptr + BitVec.ofNat 64 (16 * seg) + 8#64).toNat = sptr.toNat + 16 * seg + 8 := by
      rw [BitVec.toNat_add, e16]; simp; omega
    obtain ⟨g0, g1⟩ := hEL.2 seg (by simp [hkl]; omega)
    simp only [Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero, List.getElem_map] at g0 g1
    refine hk1 _ _ hn ⟨product, t1, pcap, pptr, bP, [b], sptr, hn, by decide, ⟨rfl, hB3.2⟩, tr_keep hTK hO hTr hK3,
      io_keep hO hB.2.2.2.2.2 hK3 hIo (fun off hoff => by
        simp only [ioSlots, List.mem_cons, List.mem_nil_iff, or_false] at hoff
        rcases hoff with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
          exact get3 hO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hca,
      ?_, ?_, rfl, h26, h23, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · exact BitVec.ofNat_add_ofNat ..
    · show sptr + BitVec.ofNat 64 (16 * seg) + 16#64 = _
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 16 * seg + 16 = 16 * (seg + 1) by ring]
    · show (((M.setMem (V.sl 592) (r .x24)).setMem (V.sl 608) (r .x20)).setMem (V.sl 584) _).getMem (V.sl 584) = _
      rw [MachineState.getMem_setMem_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp; omega
    · show (((M.setMem (V.sl 592) (r .x24)).setMem (V.sl 608) (r .x20)).setMem (V.sl 584) _).getMem (V.sl 592) = _
      rw [MachineState.getMem_setMem_ne (sl_ne hO (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (sl_ne hO (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
      exact hio.1
    · show (((M.setMem (V.sl 592) (r .x24)).setMem (V.sl 608) (r .x20)).setMem (V.sl 584) _).getMem (V.sl 608) = _
      rw [MachineState.getMem_setMem_ne (sl_ne hO (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
      exact hio.2
    · have nl : ∀ w : Word, w.toNat < V.env.stackLimit.toNat →
          ((M.setMem (V.sl 592) (r .x24)).setMem (V.sl 608) (r .x20)).getMem w = M.getMem w := fun w hw => by
        rw [MachineState.getMem_setMem_ne (low_ne_sl hO (by decide) hw),
          MachineState.getMem_setMem_ne (low_ne_sl hO (by decide) hw)]
      show LimbsIn (((M.setMem (V.sl 592) (r .x24)).setMem (V.sl 608) (r .x20)).getMem
        (sptr + BitVec.ofNat 64 (16 * seg))) (((M.setMem (V.sl 592) (r .x24)).setMem (V.sl 608) (r .x20)).getMem
        (sptr + BitVec.ofNat 64 (16 * seg) + 8#64)) _
      rw [nl _ (by omega), nl _ (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hkl]; omega), Option.getD_some]
      exact ⟨g0, g1⟩
    · show M.getMem (M.getMem (V.sl 0x218) + BitVec.ofNat 64 (8 * (V.shape.depth * (seg + 1) - V.step - 1))) = _
      rw [rc4 _ (by omega)]; rfl
    · exact h21.trans hmu.symm
    · show M.getMem (V.sl 0x220) = _
      rw [h220]; exact congrArg (· + 8#64) hca.symm
    · show LimbsIn 0#64 0#64 (rcAcc V.c.weights (rc V.shape V.step seg) 0)
      simp only [LimbsIn, rcAcc, Model.sumRust, List.range_zero, List.filter_nil, List.map_nil]
      constructor <;> decide
  -- the round constant's index is in range: no panic
  · rw [hidx', BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc; omega

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gS1_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gS1_of
