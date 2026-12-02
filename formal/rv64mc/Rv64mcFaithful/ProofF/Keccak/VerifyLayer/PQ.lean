/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PQ

  **V-Q of `verify_layer`, a projected term** (`GQ`, labels 234 to 299): the bound check on `product[c]`, the
  product of the functional with `product[c]` by three `clmul`s and the inlined reduction, added to the
  accumulator; to the loop's head at `c + 1` or past the loop. The transcript is kept across the callees by T's
  announced `TranscriptAtH.keep` (`TrKeepT`).

  ## Main results

  * `prod_rd`, `slot_past_at`, `gQ_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PT1

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending

/-- **`product[c]`'s two limbs** read from its buffer, in a window, 8-aligned, at the cursor `ptr + 16 c + 8` the
loop keeps (and that cursor minus 8). -/
theorem prod_rd {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {spent : Nat}
    {M : MachineState} (hH : Heap V bP spent M) (hPr : Prod V product t1 pcap pptr bP M) {c : Nat} (hc : c < 47) :
    M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8) + 18446744073709551608#64) = (Model.limbs (product.getD c 0)).1 ∧
      M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8)) = (Model.limbs (product.getD c 0)).2 ∧
      inWindow (pptr + BitVec.ofNat 64 (16 * c + 8) + 18446744073709551608#64) 8 = true ∧
      inWindow (pptr + BitVec.ofNat 64 (16 * c + 8)) 8 = true ∧
      (pptr + BitVec.ofNat 64 (16 * c + 8) + 18446744073709551608#64).toNat % 8 = 0 ∧
      (pptr + BitVec.ofNat 64 (16 * c + 8)).toNat % 8 = 0 := by
  obtain ⟨-, hl, hbuf, hle, hlt, -, hel⟩ := hPr
  simp only [GenF.Layouts.E.byteSize] at hbuf hlt
  obtain ⟨b, rfl, hba, hbs⟩ : ∃ b, bP = [b] ∧ b.addr = pptr.toNat ∧ b.size = alignSize (16 * pcap) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
    · omega
    · exact ⟨b, h1, h2, h3⟩
  have hb := own_block hO hH (b := b) (by simp)
  have hal := Drop.VecVecForm.le_alignSize (16 * pcap)
  have hA8 : pptr + BitVec.ofNat 64 (16 * c + 8) + 18446744073709551608#64 = pptr + BitVec.ofNat 64 (16 * c) := by
    rw [← BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.add_assoc,
      show (BitVec.ofNat 64 8 + 18446744073709551608#64 : Word) = 0#64 from rfl, BitVec.add_zero]
  have hk : c < (product.map Model.limbs).length := by simp; omega
  obtain ⟨h1, h2⟩ := hel c hk
  have e0 : pptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * c) + BitVec.ofNat 64 GenF.Layouts.E.c0 =
      pptr + BitVec.ofNat 64 (16 * c) := by simp [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0]
  have e1 : pptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * c) + BitVec.ofNat 64 GenF.Layouts.E.c1 =
      pptr + BitVec.ofNat 64 (16 * c + 8) := by
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, BitVec.add_assoc, BitVec.ofNat_add]
  rw [e0] at h1
  rw [e1] at h2
  have q0 : (pptr + BitVec.ofNat 64 (16 * c)).toNat = pptr.toNat + 16 * c := toNat_add_ofNat (by omega)
  have q8 : (pptr + BitVec.ofNat 64 (16 * c + 8)).toNat = pptr.toNat + 16 * c + 8 := toNat_add_ofNat (by omega)
  rw [hA8]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; simp [List.getElem?_eq_getElem (show c < product.length by omega)]
  · rw [h2]; simp [List.getElem?_eq_getElem (show c < product.length by omega)]
  · rw [inWindow_iff, q0]; omega
  · rw [inWindow_iff, q8]; omega
  · rw [q0]; omega
  · rw [q8]; omega

/-- **A frame slot other than `off0` read past a store into `off0` and three callees.** -/
theorem slot_past_at {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {M m1 m2 m3 : MachineState} {v : Word} {off0 : Nat} (ho0 : off0 < 0x4e0)
    (h1 : ∀ a, V.sp ≤ a → m1.getMem a = (M.setMem (V.sl off0) v).getMem a)
    (h2 : ∀ a, V.sp ≤ a → m2.getMem a = m1.getMem a) (h3 : ∀ a, V.sp ≤ a → m3.getMem a = m2.getMem a)
    {off : Nat} (ho : off < 0x4e0) (hne : off ≠ off0) : m3.getMem (V.sl off) = M.getMem (V.sl off) := by
  have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
  have hle : V.sp ≤ V.sl off := by rw [BitVec.le_def, t, sp_toNat hO]; have := hO.frame; omega
  rw [h3 _ hle, h2 _ hle, h1 _ hle]
  exact MachineState.getMem_setMem_ne (sl_ne hO ho ho0 hne)

set_option hygiene false in
/-- The six halves of the three `clmul`s and the accumulator's limbs opaque, then `ac_rfl`. -/
macro "q_gen" : tactic => `(tactic| (
  generalize Spec.Field.lo128 (Model.clmul (r .x25) (M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8) +
    18446744073709551608#64))) = a0
  generalize Spec.Field.hi128 (Model.clmul (r .x25) (M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8) +
    18446744073709551608#64))) = a1
  generalize Spec.Field.lo128 (Model.clmul (r .x26) (M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8)))) = b0
  generalize Spec.Field.hi128 (Model.clmul (r .x26) (M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8)))) = b1
  generalize Spec.Field.lo128 (Model.clmul (r .x25 ^^^ r .x26) (M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8)) ^^^
    M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8) + 18446744073709551608#64))) = c0
  generalize Spec.Field.hi128 (Model.clmul (r .x25 ^^^ r .x26) (M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8)) ^^^
    M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8) + 18446744073709551608#64))) = c1
  generalize r .x8 = p0
  generalize r .x24 = p1
  ac_rfl))

set_option rv_sym.heap true in
theorem gQ_of (hTK : TrKeepT) : GQ := by
  intro V L need c r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, hc, -, hB, hTr, hPr, hS1, h200, hMk, h258, hck, h20, h16, h21, h17, hacc,
    -, hfun⟩ := hC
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
  obtain ⟨pr0, pr1, w0, w1, a0, a1⟩ := prod_rd hO hB.2.2.2.2.2 hPr hc
  have h238 : M.getMem (V.sp + 568#64) = 47#64 := hS1.2.2.2.2.2.2.2
  have hR := And.intro hB.1 (And.intro h20 (And.intro h17 (And.intro h16 h21)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [3526, 148, 600] with [hL, hnC] using [hC']
  · exact w0
  · exact w1
  · have t608 : (V.sl 608).toNat = V.top.toNat - 0x4e0 + 608 := sl_toNat hO (by decide)
    exact static_keep hB.2.2.2.1 (KeepHi.store (by simp only [Ent.sl] at t608; omega)
      (by simp only [Ent.sl] at t608; omega))
  all_goals
    try (exfalso
         have e := congrArg BitVec.toNat (h238.symm.trans hc)
         rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)] at e
         omega)
  all_goals
    have t608 : (V.sl 608).toNat = V.top.toNat - 0x4e0 + 608 := sl_toNat hO (by decide)
    have hK3 : KeepHi V M m3 := (((KeepHi.store (v := pptr + BitVec.ofNat 64 (16 * c + 8))
      (show V.env.stackLimit.toNat ≤ (V.sl 608).toNat by omega) (by omega)).trans (KeepHi.call hO hret1_14)).trans
        (KeepHi.call hO hret2_14)).trans (KeepHi.call hO hret3_14)
    have hsl := fun {off : Nat} => slot_past_at hO (off0 := 608) (by decide) hret1_18 hret2_18 hret3_18 (off := off)
    have hsv : Saved V m3 := fun k hk => by
      have hk' : k < 13 := by simpa [savedRegs] using hk
      rw [hsl (by omega) (by omega)]; exact hB.2.1 k hk
    have hcode : m3.code = M.code := by rw [hret3_19, hret2_19, hret1_19, MachineState.code_setMem]
    have hB3 := base_keep (r' := fun _ => V.sp) hO hB hK3 hret3_15 hcode hsv rfl
    have hw8 := hdr_kept hO hB (k := 8) (by decide)
    have e8 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)).toNat =
      V.ca.toNat + 8 := hw8.1
    have hmu : muPtr V m3 = muPtr V M :=
      (hdr_kept_w hO hB3 ⟨by rw [e8]; omega, by rw [e8]; omega⟩).trans
        (hdr_kept_w hO hB ⟨by rw [e8]; omega, by rw [e8]; omega⟩).symm
    have hPr3 : Prod V product t1 pcap pptr bP m3 :=
      ⟨hPr.1, hPr.2.1, ebuf_keep hO hB.2.2.2.2.2 hK3 hPr.2.2 fun _ h => h⟩
    have hS13 : Sl1 V m3 pcap pptr := by
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hS1
      exact ⟨(hsl (by decide) (by decide)).trans s1, (hsl (by decide) (by decide)).trans s2,
        (hsl (by decide) (by decide)).trans s3, (hsl (by decide) (by decide)).trans s4,
        (hsl (by decide) (by decide)).trans s5, (hsl (by decide) (by decide)).trans s6,
        (hsl (by decide) (by decide)).trans s7, (hsl (by decide) (by decide)).trans s8⟩
    have hio : Model.limbs (projAcc V.c.mu product (c + 1)) = Model.eAdd (r .x8, r .x24)
        (Model.eMul (r .x25, r .x26)
          (M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8) + 18446744073709551608#64),
            M.getMem (pptr + BitVec.ofNat 64 (16 * c + 8)))) := by
      rw [hacc.1, hacc.2, hfun.1, hfun.2, pr0, pr1]
      simp only [Prod.mk.eta, Model.eMul_eq, Model.eAdd_eq]
      rw [projAcc_succ]
    have hM : ∀ q ∈ maskSlots, m3.getMem (V.sl q.1) = Model.rmfeProjectRust.getD q.2 0#64 := fun q hq => by
      refine (hsl ?_ ?_).trans (hMk q hq) <;>
      · simp only [maskSlots, List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with h | h | h | h | h | h | h | h <;> subst h <;> decide
  -- to the head at `c + 1`
  · have hlt : c + 1 < 47 := by
      by_contra hh
      exact hc (by rw [BitVec.ofNat_add_ofNat, show c + 1 = 47 by omega])
    refine hk1 _ _ hlt ⟨product, t1, pcap, pptr, bP, hlt, ⟨rfl, hB3.2⟩, tr_keep hTK hO hTr hK3, hPr3, hS13,
      (hsl (by decide) (by decide)).trans h200, hM, (hsl (by decide) (by decide)).trans h258, hck, ?_, ?_, ?_, ?_,
      ?_⟩
    · rw [Tactic.rf_get_x20, BitVec.ofNat_add_ofNat]
    · rw [Tactic.rf_get_x16]; exact h258
    · rw [Tactic.rf_get_x21]; exact hmu.symm
    · rw [Tactic.rf_get_x17, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        show 16 * c + 8 + 16 = 16 * (c + 1) + 8 by omega]
    · unfold LimbsIn
      rw [Tactic.rf_get_x8, Tactic.rf_get_x24, hio, eMul_eq_halves', BitVec.xor_comm (r .x26) (r .x25)]
      simp only [Model.eAdd]
      field_norm
      constructor
      all_goals q_gen
  -- past the loop
  · have h47 : c + 1 = 47 := by
      have e := congrArg BitVec.toNat hc
      rw [BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega)] at e
      exact e
    refine hk2 _ _ ⟨product, t1, pcap, pptr, bP, ⟨rfl, hB3.2⟩, tr_keep hTK hO hTr hK3, hPr3, hS13,
      (hsl (by decide) (by decide)).trans h200, hck, (hsl (by decide) (by decide)).trans h258, ?_, ?_⟩
    · rw [Tactic.rf_get_x21]; exact hmu.symm
    · unfold LimbsIn
      rw [← projAcc_47, ← h47, Tactic.rf_get_x8, Tactic.rf_get_x24, hio, eMul_eq_halves',
        BitVec.xor_comm (r .x26) (r .x25)]
      simp only [Model.eAdd]
      field_norm
      constructor
      all_goals q_gen

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gQ_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gQ_of
