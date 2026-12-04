/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.P7

  **Part P7 of `RingWeight::evaluate`** (labels 895 to 1006, 113 to 119): from I6, the value squared and stored back
  into `buf`, the cursors moved on: I0 at the next coordinate; after the last, the total updated, then I0 at the next
  coefficient's start or, after the last, X.

  ## Main results

  * `p7_proof`: `P7Goal`, under the static word `0xaaaaaaaaaaaaaaaa` the reversal reads.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Tail
import Rv64mcFaithful.ProofF.Field.EPowBlocks
import Rv64mcFaithful.ProofF.Multilinear.IndexMleBlocks

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)
open Rv64mc.ProofF.Field.EPowBlocks (sprU eSquare_fst eSquare_snd)
open Rv64mc.ProofF.Multilinear.IndexMleBlocks (limbs_squareE)
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

-- the squaring, the store into `buf` and both loop exits, each run to its cut and named term by term
set_option maxHeartbeats 570000 in
set_option rv_sym.heap true in
theorem p7_proof (hd : (L.d_c8_6893a08c.addr, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) :
    P7Goal env p i L n need := by
  intro X Q ret top rest k j hH kI kK kX r M hI
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, hK, hC, h8, h9, h13, h12, h22, ⟨h6, h7, h25, h26, h27, h31⟩, h20, h23, h28, h29⟩ := hI
  have hp := F.hp
  have hL := F.hL
  rw [← hL.d_c8_6893a08c] at hd
  have hdw := F.win.data_ok _ hd
  have hm : M.getMem (L.d_c8_6893a08c.hi + L.d_c8_6893a08c.lo) = 0xaaaaaaaaaaaaaaaa#64 :=
    X.env.static_data M hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hd
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have h2 : r .x2 = X.sp := hFr.1
  have hsp := hs.2.1
  have hroom := F.room
  obtain ⟨hl, hn, hk, hj, ⟨bB, hB⟩, -, -, -, k38, -, k48, k40, k50, -⟩ := id hK
  obtain ⟨ca8, cb8, -, cb0⟩ := id hC
  have hbt := bf_top hB hn
  obtain ⟨hcb, hct, hc8, -⟩ := coef_win hE (by omega)
  simp only [GenF.Layouts.E.byteSize] at hbt ca8 cb8 k38 k50 h22
  obtain ⟨bu, hbu⟩ : ∃ bu, M.getMem (X.at_ 0x8) = bu := ⟨_, rfl⟩
  rw [hbu] at cb8 hbt
  rw [off8] at ca8 cb8
  obtain ⟨xv, hxv'⟩ : ∃ xv, X.xp + BitVec.ofNat 64 (16 * j) = xv := ⟨_, rfl⟩
  obtain ⟨bv, hbv'⟩ : ∃ bv, bu + BitVec.ofNat 64 (16 * j) = bv := ⟨_, rfl⟩
  rw [hxv'] at ca8
  rw [hbv'] at cb8
  have hbvN : bv.toNat = bu.toNat + 16 * j := by rw [← hbv', toNat_add_ofNat (by omega)]
  have hbv8 : (bv + 8#64).toNat = bu.toNat + 16 * j + 8 := by rw [toNat_add_ofNat (by omega), hbvN]
  replace ca8 : M.getMem (X.sp + 168#64) = _ := ca8
  replace cb8 : M.getMem (X.sp + 184#64) = _ := cb8
  replace cb0 : M.getMem (X.sp + 176#64) = _ := cb0
  replace k38 : M.getMem (X.sp + 56#64) = _ := k38
  replace k48 : M.getMem (X.sp + 72#64) = _ := k48
  replace k40 : M.getMem (X.sp + 64#64) = _ := k40
  replace k50 : M.getMem (X.sp + 80#64) = _ := k50
  simp only [e0, e1] at h8 h9 h13 h12 cb0
  generalize hv0 : (Model.limbs (X.valAt k j)).1 = v0 at h13 h12
  generalize hv1 : (Model.limbs (X.valAt k j)).2 = v1 at cb0
  -- the squared value's stores and what they keep
  have adv : ∀ (q : Word) (m : Nat), q + BitVec.ofNat 64 (16 * m) + 8#64 + 16#64 =
      q + BitVec.ofNat 64 (8 + 16 * (m + 1)) := fun q m => by
    rw [show 8 + 16 * (m + 1) = 16 * m + 8 + 16 by ring, BitVec.ofNat_add, BitVec.ofNat_add]
    ac_rfl
  have eA : bv + 8#64 + 18446744073709551608#64 = bv := by rw [BitVec.add_assoc]; exact BitVec.add_zero bv
  have hsq : Model.limbs (Model.squareE (X.valAt k j)) = Model.eSquare (v0, v1) := by
    rw [limbs_squareE]; congr 1; exact Prod.ext hv0 hv1
  have hfj : (X.frobAt k (j + 1)).map Model.limbs =
      ((X.frobAt k j).map Model.limbs).set j (Model.eSquare (v0, v1)) := by
    rw [frobAt_succ X hl hj, List.map_set, hsq]
  have hW1 : FrameW (fun a => a = bv ∨ a = bv + 8#64) M ((M.setMem bv (Model.eSquare (v0, v1)).1).setMem
      (bv + 8#64) (Model.eSquare (v0, v1)).2) := ((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr rfl)
  have hW' : FrameW (TailW X (M.getMem (X.at_ 0x8))) M ((M.setMem bv (Model.eSquare (v0, v1)).1).setMem
      (bv + 8#64) (Model.eSquare (v0, v1)).2) := hW1.mono fun a h => by
    rcases h with rfl | rfl
    · exact .inl ⟨by rw [hbu]; omega, by rw [hbu]; omega⟩
    · exact .inl ⟨by rw [hbu]; omega, by rw [hbu]; omega⟩
  obtain ⟨hFr', hB'⟩ := keep_tail hs hFr hB hn hW' (by simp only [MachineState.code_setMem]) h2
  have hsl : ∀ o, o < 0x180 → ((M.setMem bv (Model.eSquare (v0, v1)).1).setMem (bv + 8#64)
      (Model.eSquare (v0, v1)).2).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hW1 _ fun h => by
    rcases h with h | h
    · exact slot_ne hs ho (a := bv) (by omega) h
    · exact slot_ne hs ho (a := bv + 8#64) (by omega) h
  have hEl : EListAtH ((M.setMem bv (Model.eSquare (v0, v1)).1).setMem (bv + 8#64) (Model.eSquare (v0, v1)).2) bu
      ((X.frobAt k (j + 1)).map Model.limbs) := by
    obtain ⟨-, -, -, -, -, hE0, -⟩ := id hK
    rw [hbu] at hE0
    rw [hfj]
    exact elist_set hE0 (by rw [List.length_map, frobAt_len]; exact hj) hbvN hbv8 _
  have hxw := x_win hE hl hn
  have c16 : X.cp + BitVec.ofNat 64 (16 * k) + 16#64 = X.cp + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [show 16 * (k + 1) = 16 * k + 16 by ring, BitVec.ofNat_add, BitVec.add_assoc]
  have hxvN : xv.toNat = X.xp.toNat + 16 * j := by rw [← hxv', toNat_add_ofNat (by omega)]
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h13 (And.intro h12 (And.intro h22
    (And.intro h6 (And.intro h7 (And.intro h25 (And.intro h26 (And.intro h27 (And.intro h31 (And.intro h20
    (And.intro h23 (And.intro h28 h29))))))))))))))
  clear h8 h9 h13 h12 h22 h6 h7 h25 h26 h27 h31 h20 h23 h28 h29
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1856] with [hL]
  refine total_upd .x10 (v := sprU (v0 >>> 32 &&& 0xffffffff#64)) ?_ ?_
  · rv_mem
    rfl
  rw [Tactic.rf_set_x10]
  refine total_upd .x11 (v := sprU (v0 &&& 0xffffffff#64)) ?_ ?_
  · rv_mem
    rfl
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [1912] with [hL]
  refine total_upd .x12 (v := sprU (v1 >>> 32 &&& 0xffffffff#64)) ?_ ?_
  · rv_mem
    rw [cb0]
    rfl
  rw [Tactic.rf_set_x12]
  rv_symTH hp stop [1916] with [hL]
  refine total_upd .x13 (v := sprU (v1 &&& 0xffffffff#64)) ?_ ?_
  · rv_mem
    rw [cb0]
    rfl
  rw [Tactic.rf_set_x13]
  rv_symTH hp stop [1982] with [hL]
  · exact hdw.1
  · exact hdw.2
  refine total_upd .x10 (v := (Model.eSquare (v0, v1)).1) ?_ ?_
  · rv_mem
    rw [eSquare_fst]
    dsimp only
    ac_rfl
  rw [Tactic.rf_set_x10]
  refine total_upd .x12 (v := (Model.eSquare (v0, v1)).2) ?_ ?_
  · rv_mem
    rw [hm, eSquare_snd]
    dsimp only
    ac_rfl
  rw [Tactic.rf_set_x12]
  rv_symTH hp stop [240, 2014] with [hL]
  all_goals simp only [cb8, ca8, eA]
  -- the next coordinate
  · have hj1 : j + 1 < X.n := by
      refine lt_of_le_of_ne hj fun he => hc ?_
      rw [ca8, ← hxv', adv, he]
    refine kI _ _ ⟨⟨rfl, hFr'.2⟩, ks_coord hK hsl hB' (by rw [hbu]; exact hEl) hj1, rfl, rfl, ?_, ?_,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [hsl 0x8 (by norm_num), hbu, ← hbv', ← adv]
      rfl
    · rw [← hxv', ← adv]
      rfl
  -- the next coefficient
  · have hjn : j + 1 = X.n := by
      rw [ca8, ← hxv', adv] at hc_1
      have h1 := congrArg BitVec.toNat hc_1
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at h1
      omega
    have hk1 : k + 1 < X.nc := lt_of_le_of_ne hk fun he => hc (by rw [k50, k38, c16, he])
    simp only [k50, c16]
    obtain ⟨cq, hcq⟩ : ∃ cq, X.cp + BitVec.ofNat 64 (16 * (k + 1)) = cq := ⟨_, rfl⟩
    rw [hcq]
    have cqN : cq.toNat = X.cp.toNat + 16 * (k + 1) := by rw [← hcq, toNat_add_ofNat (by omega)]
    have cq8 : (cq + 8#64).toNat = X.cp.toNat + 16 * (k + 1) + 8 := by rw [toNat_add_ofNat (by omega), cqN]
    have hcv := coef_val hE hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk1
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at hcv
    rw [hcq] at hcv
    obtain ⟨hq0, hq1⟩ := hcv
    have hdj := buf_coef hE hB hn (by omega)
    rw [hbu] at hdj
    rv_symTH hp stop [240] with [hL]
    obtain ⟨-, -, -, -, -, -, k28, k30, -⟩ := id hK
    have hW2 := ((hW'.setMem (v := (Model.limbs (X.prodAt k (j + 1))).2 ^^^ M.getMem (X.sp + 64#64))
      (.inr (tmpW_at (X := X) (o := 0x40) (by norm_num) (by norm_num)))).setMem
      (v := (Model.limbs (X.prodAt k (j + 1))).1 ^^^ M.getMem (X.sp + 72#64))
      (.inr (tmpW_at (X := X) (o := 0x48) (by norm_num) (by norm_num)))).setMem (v := cq)
      (.inr (tmpW_at (X := X) (o := 0x50) (by norm_num) (by norm_num)))
    obtain ⟨hFr2, hB2⟩ := keep_tail hs hFr hB hn hW2 (by simp only [MachineState.code_setMem]) h2
    have ne : ∀ {o o' : Nat}, o < 0x180 → o' < 0x180 → o ≠ o' → X.at_ o ≠ X.at_ o' := fun ho ho' h e =>
      h (at_inj hs ho ho' e)
    have e40 : X.sp + 64#64 = X.at_ 0x40 := rfl
    have e48 : X.sp + 72#64 = X.at_ 0x48 := rfl
    have e50 : X.sp + 80#64 = X.at_ 0x50 := rfl
    have e28 : X.sp + 40#64 = X.at_ 0x28 := rfl
    rw [e40, e48, e50, e28] at *
    refine kK _ _ ⟨⟨rfl, hFr2.2⟩, ks_next hK (fun o ho h1 h2 h3 => ?_) hB2 ?_ hk1 ?_ ?_ ?_, ?_, ?_, ?_, ?_,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [MachineState.getMem_setMem_ne (ne ho (by norm_num) h3),
        MachineState.getMem_setMem_ne (ne ho (by norm_num) h2),
        MachineState.getMem_setMem_ne (ne ho (by norm_num) h1)]
      exact hsl o ho
    · rw [hbu, passes_full X hk hl, ← hjn]
      refine elist_keep hEl fun a h1 h2 => ?_
      rw [List.length_map, frobAt_len] at h2
      simp only [GenF.Layouts.E.byteSize] at h2
      rw [MachineState.getMem_setMem_ne (Ne.symm (slot_ne hs (o := 0x50) (by norm_num) (by omega))),
        MachineState.getMem_setMem_ne (Ne.symm (slot_ne hs (o := 0x48) (by norm_num) (by omega))),
        MachineState.getMem_setMem_ne (Ne.symm (slot_ne hs (o := 0x40) (by norm_num) (by omega)))]
    · rw [MachineState.getMem_setMem_ne (ne (by norm_num) (by norm_num) (by norm_num)), MachineState.getMem_setMem_eq,
        show M.getMem (X.at_ 0x48) = _ from k48, passes_full X hk hl, ← hjn]
      simp only [e0, limbs_add]
      exact BitVec.xor_comm _ _
    · rw [MachineState.getMem_setMem_ne (ne (by norm_num) (by norm_num) (by norm_num)),
        MachineState.getMem_setMem_ne (ne (by norm_num) (by norm_num) (by norm_num)), MachineState.getMem_setMem_eq,
        show M.getMem (X.at_ 0x40) = _ from k40, passes_full X hk hl, ← hjn]
      simp only [e1, limbs_add]
      exact BitVec.xor_comm _ _
    · rw [MachineState.getMem_setMem_eq, ← hcq]
    · rw [Tactic.rf_get_x8, hq0, prodAt_zero]
    · rw [Tactic.rf_get_x9, hq1, prodAt_zero]
    · rw [Tactic.rf_get_x10, MachineState.getMem_setMem_ne (ne (by norm_num) (by norm_num) (by norm_num)),
        MachineState.getMem_setMem_ne (ne (by norm_num) (by norm_num) (by norm_num)),
        MachineState.getMem_setMem_ne (ne (by norm_num) (by norm_num) (by norm_num)), hsl 0x8 (by norm_num)]
      exact k28
    · rw [Tactic.rf_get_x11]
      exact k30
  -- after the last coefficient
  · have hjn : j + 1 = X.n := by
      rw [ca8, ← hxv', adv] at hc_1
      have h1 := congrArg BitVec.toNat hc_1
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at h1
      omega
    have hknc : k + 1 = X.nc := by
      rw [k50, k38, c16] at hc
      have h1 := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at h1
      omega
    refine kX _ _ ⟨⟨rfl, hFr'.2⟩, hl, hn, ⟨bB, hB'⟩, ?_, ?_⟩
    · rw [Tactic.rf_get_x8, k48, ← hknc, passes_full X hk hl, ← hjn]
      simp only [e0, limbs_add]
      exact BitVec.xor_comm _ _
    · rw [Tactic.rf_get_x19, k40, ← hknc, passes_full X hk hl, ← hjn]
      simp only [e1, limbs_add]
      exact BitVec.xor_comm _ _

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.p7_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.p7_proof
