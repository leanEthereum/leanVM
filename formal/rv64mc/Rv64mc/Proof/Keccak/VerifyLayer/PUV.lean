/-
  Rv64mc.Proof.Keccak.VerifyLayer.PUV

  **V-V of `verify_layer`**: one power of the sample (`GV`, labels 627 to 683): `powers[b] = powers[b - 1] · s` by
  three `clmul`s and the inlined reduction, stored in the frame; to the next power or past the powers.

  ## Main results

  * `gV_of`: `GV`, from T's announced `TranscriptAtH.keep` (`TrKeepT`, a hypothesis until it lands)
-/

import Rv64mc.Proof.Keccak.VerifyLayer.ModelB
import Rv64mc.Proof.Shared.Lemmas.FieldBlocks
import Rv64mc.Proof.Shared.Lemmas.Exec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.Proof.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.Proof.Shared Rv64mc.Proof.Keccak.Pending


/-! ## One power stored -/

/-- **`powersAcc`, one more power.** -/
theorem powersAcc_succ (s : E) {b : Nat} (hb : 1 ≤ b) :
    powersAcc s (b + 1) = (powersAcc s b).set b ((powersAcc s b).getD (b - 1) 0 * s) := by
  unfold powersAcc
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [List.range'_concat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show 1 + 1 * c = c + 1 by omega, Nat.add_sub_cancel]

theorem powersAcc_length (s : E) (b : Nat) : (powersAcc s b).length = 24 := by
  unfold powersAcc
  suffices h : ∀ (l : List Nat) (acc : List E), acc.length = 24 →
      (l.foldl (fun p b ↦ p.set b (p.getD (b - 1) 0 * s)) acc).length = 24 from h _ _ (by simp)
  intro l
  induction l with
  | nil => intro acc h; simpa
  | cons x l ih => intro acc h; exact ih _ (by simpa using h)

/-- A word read past two stores elsewhere. -/
theorem getMem_set2 {X : MachineState} {x a lo hi : Word} (h1 : a ≠ x) (h2 : a ≠ x + 8#64) :
    ((X.setMem x lo).setMem (x + 8#64) hi).getMem a = X.getMem a := by
  rw [MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]

/-- **A frame slot read past the calls and the two stores** at `x`, `x + 8` (both other slots). -/
theorem slot_after {V : Ent} {L : Gen.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {M m3 : MachineState} (hA : ∀ a, V.sp ≤ a → m3.getMem a = M.getMem a) {x lo hi : Word} {off xo : Nat}
    (hoff : off + 8 ≤ 0x4e0) (hxo : xo + 16 ≤ 0x4e0) (hx : x = V.sl xo) (hne : off + 8 ≤ xo ∨ xo + 16 ≤ off) :
    ((m3.setMem x lo).setMem (x + 8#64) hi).getMem (V.sl off) = M.getMem (V.sl off) := by
  have e1 : (V.sl off).toNat = _ := sl_toNat hO (off := off) (by omega)
  have e2 : (V.sl xo).toNat = _ := sl_toNat hO (off := xo) (by omega)
  have hsp := sp_toNat hO
  have hfr := hO.frame
  subst hx
  rw [getMem_set2 (fun e => by rw [e] at e1; omega) (fun e => by
    rw [e, BitVec.toNat_add, e2] at e1; simp at e1; omega)]
  exact hA _ (by rw [BitVec.le_def, e1, hsp]; omega)



/-- **`EListAt` kept where its words are kept.** -/
theorem elist_keep {M M' : MachineState} {a : Word} {xs : List (Word × Word)} (h : EListAt M a xs)
    (hk : ∀ k, k < 2 * xs.length → M'.getMem (a + BitVec.ofNat 64 (8 * k)) = M.getMem (a + BitVec.ofNat 64 (8 * k))) :
    EListAt M' a xs := by
  obtain ⟨hl, he⟩ := h
  refine ⟨hl, fun k hk' => ?_⟩
  obtain ⟨h0, h1⟩ := he k hk'
  simp only [EAt, Gen.Layouts.E.c0, Gen.Layouts.E.c1, Gen.Layouts.E.byteSize, BitVec.add_zero] at h0 h1 ⊢
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at h1 ⊢
  refine ⟨?_, ?_⟩
  · rw [show 16 * k = 8 * (2 * k) by omega] at h0 ⊢; rw [hk _ (by omega)]; exact h0
  · rw [show 16 * k + 8 = 8 * (2 * k + 1) by omega] at h1 ⊢; rw [hk _ (by omega)]; exact h1

/-- **`EListAt` with element `j` stored** by two doubleword stores. -/
theorem elist_set {M : MachineState} {a : Word} {xs : List (Word × Word)} (h : EListAt M a xs) {j : Nat}
    (hj : j < xs.length) (lo hi : Word) :
    EListAt ((M.setMem (a + BitVec.ofNat 64 (16 * j)) lo).setMem (a + BitVec.ofNat 64 (16 * j) + 8#64) hi) a
      (xs.set j (lo, hi)) := by
  obtain ⟨hl, he⟩ := h
  refine ⟨by simpa using hl, fun k hk' => ?_⟩
  simp only [List.length_set] at hk'
  simp only [Gen.Layouts.E.byteSize] at hl
  simp only [EAt, Gen.Layouts.E.c0, Gen.Layouts.E.c1, Gen.Layouts.E.byteSize, BitVec.add_zero, List.getElem_set]
  have ta : ∀ i, i ≤ 16 * xs.length → (a + BitVec.ofNat 64 i).toNat = a.toNat + i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have t8 : (a + BitVec.ofNat 64 (16 * j) + 8#64) = a + BitVec.ofNat 64 (16 * j + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have t8k : (a + BitVec.ofNat 64 (16 * k) + 8#64) = a + BitVec.ofNat 64 (16 * k + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [t8, t8k]
  have ne : ∀ i i', i ≤ 16 * xs.length → i' ≤ 16 * xs.length → i ≠ i' →
      a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 i' := fun i i' hi hi' hne e => by
    have := congrArg BitVec.toNat e; rw [ta i hi, ta i' hi'] at this; omega
  by_cases hkj : j = k
  · subst hkj
    simp only [ite_true, MachineState.getMem_setMem_eq]
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega))]
    exact ⟨MachineState.getMem_setMem_eq, trivial⟩
  · simp only [hkj, ite_false]
    obtain ⟨h0, h1⟩ := he k hk'
    simp only [Gen.Layouts.E.c0, Gen.Layouts.E.c1, Gen.Layouts.E.byteSize, BitVec.add_zero] at h0 h1
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at h1
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega))]
    exact ⟨h0, h1⟩



/-- **One power stored**: from the state at label 627 for power `b`, a callee's frame (`m3`, everything at or above
`sp` kept), and the two stores of `powers[b - 1] · s`'s limbs at `powers[b]`'s slot, the state at label 627 for
`b + 1`, or at label 684 after the last. -/
theorem gv_next (hTK : TrKeepT) {V : Ent} {L : Gen.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {b : Nat}
    (hb1 : 1 ≤ b) (hb : b < 24) {product : List E} {t1 t2 : Model.TState} {pcap : Nat} {pptr : Word}
    {bP : List Hole} {s : E} {r : Reg → Word} {M : MachineState}
    (hB : Base V bP (nsD 47 + ekD (V.c.point.length - V.pb)) r M) (hTr : Tr V bP t2 M)
    (hPr : Prod V product t1 pcap pptr bP M) (hPC : PC V product t1) (hSm : Samp t1 s t2)
    (hEL : EListAt M (V.sl 0x2b0) ((powersAcc s b).map Model.limbs))
    (s40 : M.getMem (V.sl 0x40) = V.tr) (s48 : M.getMem (V.sl 0x48) = V.res) (s60 : M.getMem (V.sl 0x60) = V.ca)
    (s50 : M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap) (s58 : M.getMem (V.sl 0x58) = pptr)
    (s238 : M.getMem (V.sl 0x238) = 47#64)
    {m3 : MachineState} (hK : KeepHi V M m3) (hA : ∀ a, V.sp ≤ a → m3.getMem a = M.getMem a)
    (hc3 : m3.code = M.code) {lo hi : Word} (hv : (lo, hi) = Model.limbs ((powersAcc s b).getD (b - 1) 0 * s))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hs : LimbsIn (r' .x25) (r' .x26) s)
    (h21 : r' .x21 = r' .x25 ^^^ r' .x26) (h23 : r' .x23 = V.sl (704 + 16 * (b - 1)) + 16#64)
    (h24 : r' .x24 = V.sl 1072) :
    (b + 1 < 24 → C627 V (b + 1) r'
      ((m3.setMem (V.sl (704 + 16 * (b - 1))) lo).setMem (V.sl (704 + 16 * (b - 1)) + 8#64) hi)) ∧
    (b + 1 = 24 → C684 V r'
      ((m3.setMem (V.sl (704 + 16 * (b - 1))) lo).setMem (V.sl (704 + 16 * (b - 1)) + 8#64) hi)) := by
  have hfr := hO.frame
  have hsp := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  have ex : (V.sl (704 + 16 * (b - 1))).toNat = V.top.toNat - 0x4e0 + (704 + 16 * (b - 1)) :=
    sl_toNat hO (by omega)
  have ex8 : (V.sl (704 + 16 * (b - 1)) + 8#64).toNat = V.top.toNat - 0x4e0 + (704 + 16 * (b - 1)) + 8 := by
    rw [BitVec.toNat_add, ex]; simp; omega
  have hK' : KeepHi V M ((m3.setMem (V.sl (704 + 16 * (b - 1))) lo).setMem (V.sl (704 + 16 * (b - 1)) + 8#64) hi) :=
    (hK.trans (KeepHi.store (by omega) (by omega))).trans (KeepHi.store (by omega) (by omega))
  have hsa : ∀ off, off + 8 ≤ 0x4e0 → off + 8 ≤ 704 + 16 * (b - 1) ∨ 704 + 16 * (b - 1) + 16 ≤ off →
      ((m3.setMem (V.sl (704 + 16 * (b - 1))) lo).setMem (V.sl (704 + 16 * (b - 1)) + 8#64) hi).getMem (V.sl off) =
        M.getMem (V.sl off) := fun off h1 h2 => slot_after hO hA h1 (by omega) rfl h2
  have hsv : Saved V ((m3.setMem (V.sl (704 + 16 * (b - 1))) lo).setMem (V.sl (704 + 16 * (b - 1)) + 8#64) hi) :=
    fun k hk => by
      simp only [savedRegs, List.length_cons, List.length_nil] at hk
      rw [hsa _ (by omega) (by omega)]; exact hB.2.1 k (by simpa [savedRegs] using hk)
  have hS' := static_keep hB.2.2.2.1 hK'
  have hc' : ((m3.setMem (V.sl (704 + 16 * (b - 1))) lo).setMem (V.sl (704 + 16 * (b - 1)) + 8#64) hi).code =
      M.code := by simp only [MachineState.code_setMem]; exact hc3
  have hB' := base_keep hO hB hK' hS' hc' hsv h2
  have hTr' := tr_keep hTK hO hTr hK'
  obtain ⟨hp1, hp2, hp3⟩ := hPr
  have hPr' : Prod V product t1 pcap pptr bP
      ((m3.setMem (V.sl (704 + 16 * (b - 1))) lo).setMem (V.sl (704 + 16 * (b - 1)) + 8#64) hi) :=
    ⟨hp1, hp2, ebuf_keep hO hB.2.2.2.2.2 hK' hp3 fun c hc => hc⟩
  -- the powers: kept up to `m3`, then power `b` stored
  have hl := powersAcc_length s b
  have hEL3 : EListAt m3 (V.sl 0x2b0) ((powersAcc s b).map Model.limbs) := elist_keep hEL fun k hk => by
    simp only [List.length_map, hl] at hk
    apply hA
    rw [BitVec.le_def, BitVec.toNat_add, show (V.sl 0x2b0).toNat = _ from sl_toNat hO (off := 0x2b0) (by omega),
      hsp, BitVec.toNat_ofNat]; omega
  have ea : V.sl (704 + 16 * (b - 1)) = V.sl 0x2b0 + BitVec.ofNat 64 (16 * b) := by
    simp only [Ent.sl]; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 0x2b0 + 16 * b = 704 + 16 * (b - 1) by omega]
  have hEL' := elist_set hEL3 (j := b) (by simp [hl]; omega) lo hi
  rw [← ea, hv, ← List.map_set, ← powersAcc_succ s hb1] at hEL'
  refine ⟨fun hlt => ⟨product, t1, pcap, pptr, bP, s, t2, by omega, hlt, hB', hTr', hPr', hPC, hSm, hs, h21, ?_,
    h24, hEL', ?_, ?_, ?_, ?_, ?_, ?_⟩, fun he => ⟨product, t1, pcap, pptr, bP, s, t2, hB', hTr', hPr', hPC, hSm,
    hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [h23]; simp only [Ent.sl]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 704 + 16 * (b - 1) + 16 = 0x2c0 + 16 * (b + 1 - 1) by omega]
  · rw [hsa 0x40 (by decide) (by omega)]; exact s40
  · rw [hsa 0x48 (by decide) (by omega)]; exact s48
  · rw [hsa 0x60 (by decide) (by omega)]; exact s60
  · rw [hsa 0x50 (by decide) (by omega)]; exact s50
  · rw [hsa 0x58 (by decide) (by omega)]; exact s58
  · rw [hsa 0x238 (by decide) (by omega)]; exact s238
  · have e : b = 23 := by omega
    subst e; exact hEL'
  · rw [hsa 0x40 (by decide) (by omega)]; exact s40
  · rw [hsa 0x48 (by decide) (by omega)]; exact s48
  · rw [hsa 0x60 (by decide) (by omega)]; exact s60
  · rw [hsa 0x50 (by decide) (by omega)]; exact s50
  · rw [hsa 0x58 (by decide) (by omega)]; exact s58
  · rw [hsa 0x238 (by decide) (by omega)]; exact s238

set_option rv_sym.heap true in
theorem gV_of (hTK : TrKeepT) : GV := by
  intro V L need b r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, hb1, hb24, hB, hTr, hPr, hPC, hSm, hs, h21, h23, h24, hEL, s40, s48,
    s60, s50, s58, s238⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nC, hCl, hnC⟩ := hO.callees.2.1
  have hC' := keepAbove hCl
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have h2 := hB.1
  have hSt := hB.2.2.2.1
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hX : (V.sl (704 + 16 * (b - 1))).toNat = V.top.toNat - 0x4e0 + (704 + 16 * (b - 1)) :=
    sl_toNat hO (by omega)
  have hY : (V.sl 1072).toNat = V.top.toNat - 0x4e0 + 1072 := sl_toNat hO (by omega)
  have hstkC : V.env.stackLimit.toNat + nC ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hl := powersAcc_length s b
  have h2b := show (V.sl 0x2b0).toNat = _ from sl_toNat hO (off := 0x2b0) (by omega)
  have ha0 : V.sl (704 + 16 * (b - 1)) + 18446744073709551600#64 = V.sl 0x2b0 + BitVec.ofNat 64 (16 * (b - 1)) +
      BitVec.ofNat 64 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hX, h2b]; simp only [BitVec.toNat_ofNat]; omega
  have ha8 : V.sl (704 + 16 * (b - 1)) + 18446744073709551608#64 = V.sl 0x2b0 + BitVec.ofNat 64 (16 * (b - 1)) +
      BitVec.ofNat 64 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hX, h2b]; simp only [BitVec.toNat_ofNat]; omega
  have hEb := hEL.2 (b - 1) (by simp [hl]; omega)
  simp only [EAt, Gen.Layouts.E.c0, Gen.Layouts.E.c1, Gen.Layouts.E.byteSize, List.getElem_map] at hEb
  rw [← ha0, ← ha8] at hEb
  have hp0 : M.getMem (V.sl (704 + 16 * (b - 1)) + 18446744073709551600#64) =
      (Model.limbs ((powersAcc s b).getD (b - 1) 0)).1 := by
    rw [hEb.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  have hp1 : M.getMem (V.sl (704 + 16 * (b - 1)) + 18446744073709551608#64) =
      (Model.limbs ((powersAcc s b).getD (b - 1) 0)).2 := by
    rw [hEb.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  obtain ⟨hs0, hs1⟩ := hs
  have hR := And.intro h2 (And.intro h21 (And.intro h23 h24))
  unfold At
  rv_introT hR
  rv_symTH hp stop [1254, 1368] with [hL, hnC] using [hC']
  all_goals
    have hK3 := ((KeepHi.call hO hret1_14).trans (KeepHi.call hO hret2_14)).trans (KeepHi.call hO hret3_14)
    have hA3 : ∀ a, V.sp ≤ a → m3.getMem a = M.getMem a :=
      fun a h => (hret3_18 a h).trans ((hret2_18 a h).trans (hret1_18 a h))
    have hc3 : m3.code = M.code := by rw [hret3_19, hret2_19, hret1_19]
    have hv : ∀ lo hi : Word, lo = (Model.eMul (Model.limbs ((powersAcc s b).getD (b - 1) 0)) (Model.limbs s)).1 →
        hi = (Model.eMul (Model.limbs ((powersAcc s b).getD (b - 1) 0)) (Model.limbs s)).2 →
        (lo, hi) = Model.limbs ((powersAcc s b).getD (b - 1) 0 * s) := fun lo hi e1 e2 => by
      rw [← Model.eMul_eq, e1, e2]
    have he24 : V.sl (704 + 16 * (b - 1)) + 16#64 = V.sl 1072 ↔ b + 1 = 24 := by
      constructor
      · intro e; have := congrArg BitVec.toNat e; rw [BitVec.toNat_add, hX, hY] at this; simp at this; omega
      · intro e; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hX, hY]; simp; omega
  · have hlt : b + 1 < 24 := by have := mt he24.2 hc; omega
    refine hk1 _ _ hlt ((gv_next hTK hO hb1 hb24 hB hTr hPr hPC hSm hEL s40 s48 s60 s50 s58 s238 hK3 hA3 hc3
      (hv _ _ ?_ ?_) rfl ?_ ?_ ?_ ?_).1 hlt)
    all_goals first
      | (rw [hp0, hp1, hs0, hs1, eMul_eq_halves]; field_norm; ac_rfl)
      | (unfold LimbsIn; simp only [Tactic.rf]; exact ⟨hs0, hs1⟩)
      | (simp only [Tactic.rf])
  · have he : b + 1 = 24 := he24.1 hc
    refine hk2 _ _ ((gv_next hTK hO hb1 hb24 hB hTr hPr hPC hSm hEL s40 s48 s60 s50 s58 s238 hK3 hA3 hc3
      (hv _ _ ?_ ?_) rfl ?_ ?_ ?_ ?_).2 he)
    all_goals first
      | (rw [hp0, hp1, hs0, hs1, eMul_eq_halves]; field_norm; ac_rfl)
      | (unfold LimbsIn; simp only [Tactic.rf]; exact ⟨hs0, hs1⟩)
      | (simp only [Tactic.rf])

end Rv64mc.Proof.Keccak.VerifyLayer

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayer.gV_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayer.gV_of
