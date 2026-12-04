/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BOwn

  **A column with a block of its own** (labels 931 to 933 and 953 to 960, shared by `GFP` and `GFS`): the index
  list's length against its capacity, `do_reserve` of one where it is full (`FReserve.reserve_call`), then the push
  (`BIx.segPush`), to `FP` at `c + 1` at the bound raised by `cIx c`.

  ## Main results

  * in `BIx`: `S931`, `segOwn`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BIx

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

namespace BIx

variable {V : Ent} {L : Link} {need : Nat}

/-- **Column `c` tested own** (label 931): the index list at capacity `pcap` of its length, `s9 = c`. -/
def S931 (V : Ent) (D c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ownCol c = true ∧ c < 158 ∧ ∃ bI, Post1 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D bI r M g lv ∧
    M.getMem (sl V.sp 0x1c0) = BitVec.ofNat 64 (pcap (stackedBlocksRust c).length) ∧
    M.getMem (sl V.sp 0x1c8) = r .x10 ∧
    BufW 8 UEl M (r .x10) (pcap (stackedBlocksRust c).length) (stackedBlocksRust c) bI ∧
    r .x25 = BitVec.ofNat 64 (stackedBlocksRust c).length ∧ r .x9 = BitVec.ofNat 64 c ∧ r .x8 = 66#64 ∧
    r .x19 = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧ r .x26 = 0xa0002010#64

set_option rv_sym.heap true in
/-- **Labels 931 to 933 and 953 to 960**: column `c` pushed, through the list's `reserve` where it is full. -/
theorem segOwn (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cIx c))
    (k : From V (V.on FP (D + cIx c) (c + 1)) 1858) : ∀ r M g lv, S931 V D c r M g lv → At V 1862 r M := by
  intro r M g lv ⟨hown, hc0, bI, hP1, h1c0, h1c8, hI, h25, h9, h8, h19, h26⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hCx.fr
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have h22' : r .x22 = 158#64 := by rw [h22, hKl]
  have hl := sb_len_le c
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22' (And.intro h25 (And.intro h9 h8)))
  rv_introT hR
  rv_symTH hp stop [1868, 1917] with [hL]
  all_goals
    have e0 : M.getMem (V.sp + 448#64) = BitVec.ofNat 64 (pcap (stackedBlocksRust c).length) := h1c0
    rw [e0] at hc
    have hlen := pcap_succ _ (show (stackedBlocksRust c).length < 158 by omega)
    have hsl : (stackedBlocksRust (c + 1)).length = (stackedBlocksRust c).length + 1 := by
      rw [sb_succ hown, List.length_append, List.length_singleton]
    obtain ⟨-, -, -, hcap64, -⟩ := id hI
    have k1' := k
    have e18 : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · -- the list full: `reserve(len, 1)`
    have heq : (stackedBlocksRust c).length = pcap (stackedBlocksRust c).length := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have hroom : ¬ 1 ≤ pcap (stackedBlocksRust c).length - (stackedBlocksRust c).length := by omega
    have hcost : rsvC 8 (pcap (stackedBlocksRust c).length) (stackedBlocksRust c).length 1 = cIx c := by
      unfold rsvC cIx
      rw [ite_eq_right_of_eq_false _ _ (eq_false hroom), ite_eq_left_of_eq_true _ _ (eq_true ⟨hown, heq⟩)]
    obtain ⟨erc, -⟩ := FReserve.rsv_eq (sz := 8) hroom
    have hnc : pcap (stackedBlocksRust (c + 1)).length =
        rsvCap (pcap (stackedBlocksRust c).length) (stackedBlocksRust c).length 1 := by
      rw [erc, hsl, hlen.2, ite_eq_left_of_eq_true _ _ (eq_true heq)]
    obtain ⟨nR, hRC, hnR⟩ := hO.callees.reserve
    have hold := uel_blocks hI
    rw [← hcost] at hS k1'
    refine FReserve.reserve_call (El := UEl) (sz := 8) (Bo := bh ++ (bT ++ bu ++ bl ++ bc ++ bK)) hCx hRC
      (by show 0x240 + nR ≤ need; omega) uel_move (by decide) (by decide) (n := 1) hroom (by decide) (by decide) hS
      (Frame.base_perm { hB with hsp := Tactic.rf_get_x2 .. } (by rw [← hold]; simp)) hI
      (fun b hb => .inr (by rw [← hold]; exact hb)) (by rw [hold]; unfold Alloc.Hyps.oldBlocks; split <;> simp)
      (pc := 1917) (by body_at) (callee_site hL.doReserveAndHandleGlobal hL.s29 (Tactic.rf_get_x1 ..))
      (o := 0x1c0) (by decide) (by decide) (by decide) h1c0 h1c8 (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..)
      (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) ?_
    intro r' M' g' lv' q hB' hc' hq' ⟨E', _, hbsE, hV'⟩ habi hK'
    have eE : E' = [] := by
      have := hbsE; rw [hold] at this
      exact List.append_cancel_left (this.symm.trans (List.append_nil _).symm)
    subst eE
    obtain ⟨a2, a8, a9, a18, a19, a20, a21, a22, -, -, a25, a26, -⟩ := habi
    simp only [Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20,
      Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x25, Tactic.rf_get_x26] at a8 a9 a18 a19 a20 a21 a22 a25 a26
    obtain ⟨g'', hP3⟩ := post1_rsv hCx hP1 (Bo := bh ++ (bT ++ bu ++ bl ++ bc ++ bK))
      (Frame.base_perm hB (by simp)) hB' hK' (fun o ho => .inl (by
        simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega))
      a20 a21 (a22.trans h22'.symm)
    unfold Frame.At
    have hR3 := And.intro a2 (And.intro a8 (And.intro a9 (And.intro a18 a25)))
    rv_introT hR3
    rv_symTH hp stop [1868] with [hL]
    generalize hR2 : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R2
    have g2 : R2 .x2 = V.sp := by rw [← hR2]; exact Tactic.rf_get_x2 ..
    have g10 : R2 .x10 = q := by rw [← hR2, Tactic.rf_get_x10]; exact hq'
    have g20 : R2 .x20 = r' .x20 := by rw [← hR2]; exact Tactic.rf_get_x20 ..
    have g21 : R2 .x21 = r' .x21 := by rw [← hR2]; exact Tactic.rf_get_x21 ..
    have g22 : R2 .x22 = r' .x22 := by rw [← hR2]; exact Tactic.rf_get_x22 ..
    refine BIx.segPush hO k1' R2 M' g'' lv' ⟨hown, by omega, _, post1_regs hP3 g2 g20 g21 g22, by rw [hnc]; exact hc',
      by rw [g10]; exact hq', by rw [g10, hnc]; exact hV', by rw [hnc, erc]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [← hR2]
    · exact Tactic.rf_get_x25 ..
    · exact Tactic.rf_get_x9 ..
    · exact (Tactic.rf_get_x18 ..).trans e18
    · exact Tactic.rf_get_x8 ..
    · exact (Tactic.rf_get_x19 ..).trans (a19.trans h19)
    · exact (Tactic.rf_get_x26 ..).trans (a26.trans h26)
  · -- room: the push
    have hne : (stackedBlocksRust c).length ≠ pcap (stackedBlocksRust c).length := fun h => hc (by rw [← h])
    have hpc : pcap (stackedBlocksRust (c + 1)).length = pcap (stackedBlocksRust c).length := by
      rw [hsl, hlen.2, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    have e0' : cIx c = 0 := by
      unfold cIx
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hne h.2))]
    rw [e0', Nat.add_zero] at k1'
    generalize hR2 : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R2
    have g2 : R2 .x2 = V.sp := by rw [← hR2]; exact Tactic.rf_get_x2 ..
    have g8 : R2 .x8 = 66#64 := by rw [← hR2]; exact Tactic.rf_get_x8 ..
    have g9 : R2 .x9 = BitVec.ofNat 64 c := by rw [← hR2]; exact Tactic.rf_get_x9 ..
    have g10 : R2 .x10 = r .x10 := by rw [← hR2]; exact Tactic.rf_get_x10 ..
    have g18 : R2 .x18 = BitVec.ofNat 64 (c + 1) := by rw [← hR2, Tactic.rf_get_x18]; exact e18
    have g19 : R2 .x19 = r .x19 := by rw [← hR2]; exact Tactic.rf_get_x19 ..
    have g20 : R2 .x20 = r .x20 := by rw [← hR2]; exact Tactic.rf_get_x20 ..
    have g21 : R2 .x21 = r .x21 := by rw [← hR2]; exact Tactic.rf_get_x21 ..
    have g22 : R2 .x22 = 158#64 := by rw [← hR2]; exact Tactic.rf_get_x22 ..
    have g25 : R2 .x25 = BitVec.ofNat 64 (stackedBlocksRust c).length := by rw [← hR2]; exact Tactic.rf_get_x25 ..
    have g26 : R2 .x26 = r .x26 := by rw [← hR2]; exact Tactic.rf_get_x26 ..
    clear hR2
    exact BIx.segPush hO k1' R2 M g lv ⟨hown, by omega, bI, post1_regs hP1 g2 g20 g21
      (g22.trans h22'.symm), by rw [hpc]; exact h1c0, by rw [g10]; exact h1c8, by rw [g10, hpc]; exact hI,
      by rw [hpc]; omega, g25, g9, g18, g8, g19.trans h19, g26.trans h26⟩

end BIx

end Rv64mc.ProofF.Layout.BuildLayout
