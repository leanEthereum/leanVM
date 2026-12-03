/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PS2

  **V-S of `verify_layer`, a segment's product** (`GS2`, labels 361 to 420): `iota += weight · Σ`, the product by
  three `clmul`s and the inlined reduction; to the next segment's head, or past the segments where the count is spent.
  The transcript is kept across the callees by T's announced `TranscriptAtH.keep` (`TrKeepT`, a hypothesis until it
  lands).

  ## Main results

  * `iotaAcc_succ`, `slot_past`, `gS2_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PS1
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending

/-- **`iota`, one more segment**: the segment's kernel entry times its sum of selected weights. -/
theorem iotaAcc_succ (V : Ent) {seg : Nat} (h : seg < (Model.eqKernelRust (V.c.point.drop V.pb)).length) :
    iotaAcc V.shape V.step V.c (seg + 1) = iotaAcc V.shape V.step V.c seg +
      (Model.eqKernelRust (V.c.point.drop V.pb)).getD seg 0 * rcAcc V.c.weights (rc V.shape V.step seg) 64 := by
  unfold iotaAcc Ent.pb at *
  rw [show V.shape.logSteps - 4 = V.shape.packBits from rfl] at *
  rw [List.take_add_one, List.foldl_append, List.getElem?_zipIdx, List.getElem?_eq_getElem h,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp

/-- **A frame slot other than `0x240` read past its store and three callees.** -/
theorem slot_past {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {M m1 m2 m3 : MachineState} {v : Word}
    (h1 : ∀ a, V.sp ≤ a → m1.getMem a = (M.setMem (V.sp + 576#64) v).getMem a)
    (h2 : ∀ a, V.sp ≤ a → m2.getMem a = m1.getMem a) (h3 : ∀ a, V.sp ≤ a → m3.getMem a = m2.getMem a)
    {off : Nat}
    (ho : off < 0x4e0) (hne : off ≠ 576) : m3.getMem (V.sl off) = M.getMem (V.sl off) := by
  have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
  have hle : V.sp ≤ V.sl off := by rw [BitVec.le_def, t, sp_toNat hO]; have := hO.frame; omega
  rw [h3 _ hle, h2 _ hle, h1 _ hle]
  exact MachineState.getMem_setMem_ne (sl_ne hO ho (by decide) hne)

set_option rv_sym.heap true in
theorem gS2_of (hTK : TrKeepT) : GS2 := by
  intro V L need seg r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, bS, sptr, hsn, hB, hTr, hIo, h25, h16, h26, h23, h248, h250, h260, hwt, hacc,
    h21⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nC, hCl, hnC⟩ := hO.callees.2.1
  have hC' := keepAbove hCl
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkC : V.env.stackLimit.toNat + nC ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hR := And.intro hB.1 (And.intro h16 (And.intro h25 (And.intro h26 h23)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [842, 918] with [hL, hnC] using [hC']
  · have t576 : (V.sl 576).toNat = V.top.toNat - 0x4e0 + 576 := sl_toNat hO (by decide)
    exact static_keep hB.2.2.2.1 (KeepHi.store (by simp only [Ent.sl] at t576; omega)
      (by simp only [Ent.sl] at t576; omega))
  all_goals
    have t576 : (V.sl 576).toNat = V.top.toNat - 0x4e0 + 576 := sl_toNat hO (by decide)
    have hK3 : KeepHi V M m3 := (((KeepHi.store (v := sptr + BitVec.ofNat 64 (16 * (seg + 1)))
      (show V.env.stackLimit.toNat ≤ (V.sl 576).toNat by omega) (by omega)).trans (KeepHi.call hO hret1_14)).trans
        (KeepHi.call hO hret2_14)).trans (KeepHi.call hO hret3_14)
    have hsl := fun {off : Nat} => slot_past hO hret1_18 hret2_18 hret3_18 (off := off)
    have hsv : Saved V m3 := fun k hk => by
      have hk' : k < 13 := by simpa [savedRegs] using hk
      rw [hsl (by omega) (by omega)]; exact hB.2.1 k hk
    have hcode : m3.code = M.code := by rw [hret3_19, hret2_19, hret1_19, MachineState.code_setMem]
    have hB3 := base_keep (r' := fun _ => V.sp) hO hB hK3 hret3_15 hcode hsv rfl
    have hw56 := hdr_kept hO hB (k := 56) (by decide)
    have e56 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)).toNat =
      V.ca.toNat + 56 := hw56.1
    have hca : m3.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) =
        M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) :=
      (hdr_kept_w hO hB3 ⟨by rw [e56]; omega, by rw [e56]; omega⟩).trans
        (hdr_kept_w hO hB ⟨by rw [e56]; omega, by rw [e56]; omega⟩).symm
    have hw8 := hdr_kept hO hB (k := 8) (by decide)
    have e8 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)).toNat =
      V.ca.toNat + 8 := hw8.1
    have hmu : muPtr V m3 = muPtr V M :=
      (hdr_kept_w hO hB3 ⟨by rw [e8]; omega, by rw [e8]; omega⟩).trans
        (hdr_kept_w hO hB ⟨by rw [e8]; omega, by rw [e8]; omega⟩).symm
    have hIo3 := io_keep hO hB.2.2.2.2.2 hK3 hIo (fun off hoff => by
      simp only [ioSlots, List.mem_cons, List.mem_nil_iff, or_false] at hoff
      rcases hoff with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
        exact hsl (by decide) (by decide)) hca
    have hkl : (Model.eqKernelRust (V.c.point.drop V.pb)).length = 2 ^ (V.c.point.length - V.pb) := by
      obtain ⟨-, -, -, -, -, hva⟩ := hO.vl
      obtain ⟨-, -, -, -, -, -, -, -, hk59, -, -⟩ := hva
      rw [eqKernelRust_length (by simp only [List.length_drop]; unfold Ent.pb; omega), List.length_drop]
    have hnseg : V.nseg ≤ 2 ^ (V.c.point.length - V.pb) := Nat.min_le_right _ _
    have hio : Model.limbs (iotaAcc V.shape V.step V.c (seg + 1)) =
        Model.eAdd (M.getMem (V.sp + 592#64), M.getMem (V.sp + 608#64))
          (Model.eMul (r .x9, r .x19) (r .x27, r .x8)) := by
      rw [hwt.1, hwt.2, hacc.1, hacc.2, show M.getMem (V.sp + 592#64) = _ from h250,
        show M.getMem (V.sp + 608#64) = _ from h260]
      simp only [Prod.mk.eta, Model.eMul_eq, Model.eAdd_eq]
      rw [iotaAcc_succ V (by omega)]
  -- the count spent: past the segments
  · obtain ⟨-, -, -, -, -, hva⟩ := hO.vl
    obtain ⟨-, -, -, hd24, hsd, -, -, -, hk59, -, -⟩ := hva
    have hsb : V.shape.segments ≤ 24 := by
      have := seg_depth_le (l := V.shape.logSteps) (seg := V.shape.segments - 1) (by omega) hd24
        (show V.shape.segments - 1 < V.shape.segments by unfold Ent.nseg at hsn; omega)
      have := Nat.le_mul_of_pos_right (V.shape.segments - 1 + 1) (show 0 < V.shape.depth by omega)
      omega
    have e := congrArg BitVec.toNat ((show M.getMem (V.sp + 584#64) = _ from h248).symm.trans hc)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show V.shape.segments - (seg + 1) < 2 ^ 64 by omega),
      BitVec.toNat_ofNat, Nat.zero_mod] at e
    have hn : seg + 1 = V.nseg := by unfold Ent.nseg at hsn ⊢; omega
    refine hk2 _ _ hn ⟨product, t1, pcap, pptr, bP, bS, sptr, ⟨rfl, hB3.2⟩, tr_keep hTK hO hTr hK3, hIo3, ?_,
      hIo3.2.2.2.2.2.1, ?_⟩
    · exact h21.trans hmu.symm
    · rw [← iotaAcc_nseg V (by unfold Ent.pb; omega), ← hn]
      unfold LimbsIn
      rw [Tactic.rf_get_x24, Tactic.rf_get_x20]
      rw [hio]
      rw [eMul_eq_halves']
      simp only [Model.eAdd]
      field_norm
      constructor
      all_goals
        generalize Spec.Field.lo128 (Model.clmul (r .x9) (r .x27)) = a0
        generalize Spec.Field.hi128 (Model.clmul (r .x9) (r .x27)) = a1
        generalize Spec.Field.lo128 (Model.clmul (r .x19) (r .x8)) = b0
        generalize Spec.Field.hi128 (Model.clmul (r .x19) (r .x8)) = b1
        generalize Spec.Field.lo128 (Model.clmul (r .x19 ^^^ r .x9) (r .x8 ^^^ r .x27)) = c0
        generalize Spec.Field.hi128 (Model.clmul (r .x19 ^^^ r .x9) (r .x8 ^^^ r .x27)) = c1
        generalize M.getMem (V.sp + 592#64) = p0
        generalize M.getMem (V.sp + 608#64) = p1
        ac_rfl
  -- to the next segment's head
  · have hlt : seg + 1 < V.shape.segments := by
      by_contra hh
      apply hc
      rw [show M.getMem (V.sp + 584#64) = _ from h248, show V.shape.segments - (seg + 1) = 0 by omega]
    refine hk1 _ _ hlt ⟨product, t1, pcap, pptr, bP, bS, sptr, hsn, hlt, ⟨rfl, hB3.2⟩, tr_keep hTK hO hTr hK3,
      hIo3, rfl, rfl, hIo.2.1.2.2.2.2.1, rfl, rfl, h248, h21.trans hmu.symm, ?_⟩
    unfold LimbsIn
    rw [Tactic.rf_get_x24, Tactic.rf_get_x20, hio, eMul_eq_halves']
    simp only [Model.eAdd]
    field_norm
    constructor
    all_goals
      generalize Spec.Field.lo128 (Model.clmul (r .x9) (r .x27)) = a0
      generalize Spec.Field.hi128 (Model.clmul (r .x9) (r .x27)) = a1
      generalize Spec.Field.lo128 (Model.clmul (r .x19) (r .x8)) = b0
      generalize Spec.Field.hi128 (Model.clmul (r .x19) (r .x8)) = b1
      generalize Spec.Field.lo128 (Model.clmul (r .x19 ^^^ r .x9) (r .x8 ^^^ r .x27)) = c0
      generalize Spec.Field.hi128 (Model.clmul (r .x19 ^^^ r .x9) (r .x8 ^^^ r .x27)) = c1
      generalize M.getMem (V.sp + 592#64) = p0
      generalize M.getMem (V.sp + 608#64) = p1
      ac_rfl

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gS2_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gS2_of
