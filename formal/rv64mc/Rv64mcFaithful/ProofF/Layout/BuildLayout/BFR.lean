/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BFR

  **FR of `build_layout`** (`GFR`, labels 1076 to 1114, 1190 to 1207, 1301 to 1316): the stacked blocks', the stack's
  offsets' and the blocks' kappas' buffers freed, the stack's log `max 16`, column `0`'s placement (`__rust_alloc` of
  four, the part's stop) with its `Err` exit closed by contradiction, to `PL` at column `1`.

  ## Main results

  * `gFR`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BFree
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BSO
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

namespace BFR

variable {V : Ent} {L : Link} {need : Nat}

/-- **After the first free** (label 1087): `FR`'s facts without the stacked blocks' buffer. -/
def S1087 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bB bS bO, Post1 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (bB ++ bS ++ bO) r M g lv ∧
    r .x25 = BitVec.ofNat 64 nbk ∧ BufW 8 UEl M (r .x26) nbk (bks (kapE V.R0 V.m0 V.rows 6)) bB ∧
    r .x24 = 0xa0002010#64 ∧
    (∃ cs, nbk ≤ cs ∧ r .x9 = BitVec.ofNat 64 cs ∧
      BufW 8 (fun M a w eb => M.getMem a = w ∧ eb = []) M (M.getMem (sl V.sp 0xc8)) cs
        (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).1 bS) ∧
    M.getMem (sl V.sp 0xe0) = BitVec.ofNat 64 (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).2 ∧
    M.getMem (sl V.sp 0xd0) = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧
    M.getMem (sl V.sp 0xd8) = BitVec.ofNat 64 (16 * 158) ∧
    BufW 16 OEl M (r .x19) 158 (ofs (kapE V.R0 V.m0 V.rows 6) nbk) bO ∧ M.getMem (sl V.sp 0xe8) = 0#64

/-- **After the second free and the log** (label 1102): the blocks' kappas and the offsets left, the stack's log
`max 16` in `s11`. -/
def S1102 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bB bO, Post1 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (bB ++ bO) r M g lv ∧
    r .x25 = BitVec.ofNat 64 nbk ∧ BufW 8 UEl M (r .x26) nbk (bks (kapE V.R0 V.m0 V.rows 6)) bB ∧
    r .x24 = 0xa0002010#64 ∧ r .x27 = BitVec.ofNat 64 (stackRust (kapE V.R0 V.m0 V.rows 6)).2 ∧
    M.getMem (sl V.sp 0xd0) = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧
    M.getMem (sl V.sp 0xd8) = BitVec.ofNat 64 (16 * 158) ∧
    BufW 16 OEl M (r .x19) 158 (ofs (kapE V.R0 V.m0 V.rows 6) nbk) bO ∧ M.getMem (sl V.sp 0xe8) = 0#64

/-- **After the frees** (label 1190): the offsets left, the stack's log in `s11`. -/
def S1190 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bO, Post1 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D bO r M g lv ∧
    r .x24 = 0xa0002010#64 ∧ r .x27 = BitVec.ofNat 64 (stackRust (kapE V.R0 V.m0 V.rows 6)).2 ∧
    M.getMem (sl V.sp 0xd0) = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧
    M.getMem (sl V.sp 0xd8) = BitVec.ofNat 64 (16 * 158) ∧
    BufW 16 OEl M (r .x19) 158 (ofs (kapE V.R0 V.m0 V.rows 6) nbk) bO ∧ M.getMem (sl V.sp 0xe8) = 0#64

/-- **Column `0`'s placement pushed** (label 1301): the offsets as `stack`'s, the placements' first buffer (capacity
`4`, header at `sp + 0x160`, its pointer also in `a0`, length `1`). -/
def S1301 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bO bP ps, Post1 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (bO ++ bP) r M g lv ∧
    r .x24 = 0xa0002010#64 ∧ r .x27 = BitVec.ofNat 64 (stackRust (kapE V.R0 V.m0 V.rows 6)).2 ∧
    M.getMem (sl V.sp 0xd0) = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧
    M.getMem (sl V.sp 0xd8) = BitVec.ofNat 64 (16 * 158) ∧
    BufW 16 OEl M (r .x19) 158 (stackRust (kapE V.R0 V.m0 V.rows 6)).1 bO ∧ M.getMem (sl V.sp 0xe8) = 0#64 ∧
    pls (kapE V.R0 V.m0 V.rows 6) 1 = some ps ∧ M.getMem (sl V.sp 0x160) = 4#64 ∧
    M.getMem (sl V.sp 0x168) = r .x10 ∧ M.getMem (sl V.sp 0x170) = 1#64 ∧ BufW 24 PEl M (r .x10) 4 ps bP

set_option rv_sym.heap true in
/-- **Labels 1076 to 1086**: the stacked blocks' buffer freed. -/
theorem segA (hO : Ok V L need) {D : Nat} (k : ∀ r M g lv, S1087 V D r M g lv → At V 2174 r M) :
    From V (V.on FR D) 2152 := by
  intro r M g lv ⟨bI, bB, bS, bO, hP1, h8, hI, h25, hBB, h24, hcs, hlog, hd0, h23, hd8, hOf, he8⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hae := hCx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hbI := bufW_one (fun _ _ _ _ h => h.2.2) hI (by rw [nbk_val]; decide)
  subst hbI
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x27).toNat, alignSize (8 * pcap nbk)⟩
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h8 h24)
  rv_introT hR
  rv_symTH hp stop [2174] with [hL, hnD] using [hFree]
  · exact absurd hc (by rw [nbk_val]; decide)
  · exact hB.static
  · refine Shared.freePre_intro hB.heap.1 (hB.heap.2.1.symm.subset (by simp)) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [nbk_val]; decide
  all_goals
    obtain ⟨g', hP2, hKe⟩ := post1_free hCx hP1 (b := ⟨(r .x27).toNat, alignSize (8 * pcap nbk)⟩) (by simp)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [nbk_val]; decide)
      hret1_14 hret1_16 hret1_15 hret1_17 r1 hret1_1 hret1_6 hret1_7 hret1_8
    obtain ⟨a1, -, -, -⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
    have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 := by
      have hs := hKe.1 0xf8 (by decide)
      rw [MachineState.getMem_setMem_ne (fun h => by
        have := congrArg BitVec.toNat h
        rw [show (V.sp + 248#64).toNat = V.sp.toNat + 248 from toNat_add_ofNat (by omega)] at this
        rw [hae] at a1; simp only [AllocEnv.image] at a1; simp at this; omega)] at hs
      exact hs.trans hf8
    rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code (by simp [hret1_17]) (by decide) (by decide)
  generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
  have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
  have f9 : R .x9 = r .x9 := by rw [← hR]; exact Tactic.rf_get_x9 ..
  have f19 : R .x19 = r .x19 := by rw [← hR]; exact Tactic.rf_get_x19 ..
  have f20 : R .x20 = r .x20 := by rw [← hR]; exact Tactic.rf_get_x20 ..
  have f21 : R .x21 = r .x21 := by rw [← hR]; exact Tactic.rf_get_x21 ..
  have f22 : R .x22 = r .x22 := by rw [← hR]; exact Tactic.rf_get_x22 ..
  have f24 : R .x24 = 2684362768#64 := by rw [← hR]; exact Tactic.rf_get_x24 ..
  have f25 : R .x25 = r .x25 := by rw [← hR]; exact Tactic.rf_get_x25 ..
  have f26 : R .x26 = r .x26 := by rw [← hR]; exact Tactic.rf_get_x26 ..
  clear hR hP2
  obtain ⟨g', hP2, -⟩ := post1_free hCx hP1 (b := ⟨(r .x27).toNat, alignSize (8 * pcap nbk)⟩) (by simp)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hae]; rfl)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [nbk_val]; decide)
    hret1_14 hret1_16 hret1_15 hret1_17 R f2 f20 f21 f22
  simp only [List.cons_append, List.erase_cons_head] at hP2
  obtain ⟨bK', hP0', -⟩ := id hP2
  obtain ⟨-, hin⟩ := post0_blocks hP0'
  have hbk : ∀ X, (∀ c ∈ X, c ∈ bB ++ bS ++ bO) → Multilinear.ExtendClaims.BK M
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) X := fun X hX y ⟨c, hc, hm⟩ =>
    hKe.2 c (hin c (List.mem_append_right _ (hX c hc))).1 y hm
  obtain ⟨cs, hcs1, hcs2, hcs3⟩ := hcs
  refine k _ _ g' _ ⟨bB, bS, bO, hP2, f25.trans h25, ?_, f24, ⟨cs, hcs1, f9.trans hcs2, ?_⟩,
    (hKe.1 0xe0 (by decide)).trans hlog, (hKe.1 0xd0 (by decide)).trans hd0,
    (hKe.1 0xd8 (by decide)).trans (hd8.trans h23), ?_, (hKe.1 0xe8 (by decide)).trans he8⟩
  · rw [f26]; exact bufW_keep uEl_keep hBB (hbk _ fun c hc => by simp [hc])
  · rw [hKe.1 0xc8 (by decide)]
    exact bufW_keep wEl_keep hcs3 (hbk _ fun c hc => by simp [hc])
  · rw [f19]; exact bufW_keep oEl_keep hOf (hbk _ fun c hc => by simp [hc])

-- The heap steps' symbolic execution exceeds the default budget under synchronous elaboration.
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- **Labels 1087 to 1101**: the stack's offsets' buffer freed, the stack's log `max 16`. -/
theorem segB (hO : Ok V L need) {D : Nat} (k : ∀ r M g lv, S1102 V D r M g lv → At V 2204 r M) :
    ∀ r M g lv, S1087 V D r M g lv → At V 2174 r M := by
  intro r M g lv ⟨bB, bS, bO, hP1, h25, hBB, h24, ⟨cs, hcs1, hcs2, hcs3⟩, hlog, hd0, hd8, hOf, he8⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hae := hCx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hcs0 : 0 < 8 * cs := by rw [nbk_val] at hcs1; omega
  have hbS := bufW_one (fun _ _ _ _ h => h.2) hcs3 hcs0
  subst hbS
  have hFree := Shared.free_contract hae hD g lv ⟨(M.getMem (sl V.sp 0xc8)).toNat, alignSize (8 * cs)⟩
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  have hlg := so_log_le (bks (kapE V.R0 V.m0 V.rows 6))
  obtain ⟨-, -, -, hcs64, hcsw, -⟩ := id hcs3
  have hcsne : BitVec.ofNat 64 cs ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcs64] at this; omega
  unfold At Frame.At
  have hR := And.intro h2 (And.intro hcs2 h24)
  rv_introT hR
  rv_symTH hp stop [2204] with [hL, hnD] using [hFree]
  all_goals try exact absurd ‹BitVec.ofNat 64 cs = 0#64› hcsne
  · exact hB.static
  · refine Shared.freePre_intro hB.heap.1 (hB.heap.2.1.symm.subset (by simp)) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [shl3N (by omega)]
  all_goals
    obtain ⟨g', hP2, hKe⟩ := post1_free hCx hP1 (b := ⟨(M.getMem (sl V.sp 0xc8)).toNat, alignSize (8 * cs)⟩)
      (by simp) (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [shl3N (by omega)])
      hret1_14 hret1_16 hret1_15 hret1_17 r1 hret1_1 hret1_6 hret1_7 hret1_8
    obtain ⟨a1, -, -, -⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
    have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 := by
      have hs := hKe.1 0xf8 (by decide)
      rw [MachineState.getMem_setMem_ne (fun h => by
        have := congrArg BitVec.toNat h
        rw [show (V.sp + 248#64).toNat = V.sp.toNat + 248 from toNat_add_ofNat (by omega)] at this
        rw [hae] at a1; simp only [AllocEnv.image] at a1; simp at this; omega)] at hs
      exact hs.trans hf8
    rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code (by simp [hret1_17]) (by decide) (by decide)
  all_goals
    rw [e1] at hc
    have hx : (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)).getMem (V.sp + 224#64) =
        BitVec.ofNat 64 (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).2 := (hKe.1 0xe0 (by decide)).trans hlog
    have hx27 : ∀ w : Word, (w = BitVec.ofNat 64 (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).2 ∧
        16 < (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).2 ∨ w = 16#64 ∧
        (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).2 ≤ 16) →
        w = BitVec.ofNat 64 (stackRust (kapE V.R0 V.m0 V.rows 6)).2 := fun w hw => by
      rw [stk2]
      rcases hw with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [Nat.max_eq_right (by omega)]
      · rw [Nat.max_eq_left h]
    have hlt : (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).2 < 2 ^ 64 := by omega
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have f27 : R .x27 = BitVec.ofNat 64 (stackRust (kapE V.R0 V.m0 V.rows 6)).2 := by
      rw [← hR, Tactic.rf_get_x27]
      refine hx27 _ ?_
      first
        | (refine .inl ⟨hx, ?_⟩; rw [hx] at hc; simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hc; omega)
        | (refine .inr ⟨rfl, ?_⟩; rw [hx] at hc; simp only [BitVec.le_def, BitVec.toNat_ofNat] at hc; omega)
    have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
    have f19 : R .x19 = r .x19 := by rw [← hR]; exact Tactic.rf_get_x19 ..
    have f20 : R .x20 = r .x20 := by rw [← hR]; exact Tactic.rf_get_x20 ..
    have f21 : R .x21 = r .x21 := by rw [← hR]; exact Tactic.rf_get_x21 ..
    have f22 : R .x22 = r .x22 := by rw [← hR]; exact Tactic.rf_get_x22 ..
    have f24 : R .x24 = 2684362768#64 := by rw [← hR]; exact Tactic.rf_get_x24 ..
    have f25 : R .x25 = r .x25 := by rw [← hR]; exact Tactic.rf_get_x25 ..
    have f26 : R .x26 = r .x26 := by rw [← hR]; exact Tactic.rf_get_x26 ..
    clear hR hP2
    obtain ⟨g', hP2, -⟩ := post1_free hCx hP1 (b := ⟨(M.getMem (sl V.sp 0xc8)).toNat, alignSize (8 * cs)⟩)
      (by simp) (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [shl3N (by omega)])
      hret1_14 hret1_16 hret1_15 hret1_17 R f2 f20 f21 f22
    have hd := (List.pairwise_append.1 (List.pairwise_append.1 (List.pairwise_append.1
      (post0_blocks hP0).1).2.1).1)
    have hbB : (⟨(M.getMem (sl V.sp 0xc8)).toNat, alignSize (8 * cs)⟩ : Hole) ∉ bB := fun h =>
      not_mem_of_disj (List.pairwise_append.2 hd) (fun c hc => ((post0_blocks hP0).2 c (by simp [hc])).2) h
        (List.mem_singleton_self _)
    rw [List.erase_append_left _ (by simp), List.erase_append_right _ hbB, List.erase_cons_head,
      List.append_nil] at hP2
    obtain ⟨bK', hP0', -⟩ := id hP2
    obtain ⟨-, hin⟩ := post0_blocks hP0'
    have hbk : ∀ X, (∀ c ∈ X, c ∈ bB ++ bO) → Multilinear.ExtendClaims.BK M
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) X := fun X hX y ⟨c, hc, hm⟩ =>
      hKe.2 c (hin c (List.mem_append_right _ (hX c hc))).1 y hm
    refine k _ _ g' _ ⟨bB, bO, hP2, f25.trans h25, ?_, f24, f27, (hKe.1 0xd0 (by decide)).trans hd0,
      (hKe.1 0xd8 (by decide)).trans hd8, ?_, (hKe.1 0xe8 (by decide)).trans he8⟩
    · rw [f26]; exact bufW_keep uEl_keep hBB (hbk _ fun c hc => by simp [hc])
    · rw [f19]; exact bufW_keep oEl_keep hOf (hbk _ fun c hc => by simp [hc])


set_option rv_sym.heap true in
/-- **Labels 1102 to 1114**: the blocks' kappas' buffer freed, the flag `0` (the kappas exist). -/
theorem segC (hO : Ok V L need) {D : Nat} (k : ∀ r M g lv, S1190 V D r M g lv → At V 2380 r M) :
    ∀ r M g lv, S1102 V D r M g lv → At V 2204 r M := by
  intro r M g lv ⟨bB, bO, hP1, h25, hBB, h24, h27, hd0, hd8, hOf, he8⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hae := hCx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hbB := bufW_one (fun _ _ _ _ h => h.2.2) hBB (by rw [nbk_val]; decide)
  subst hbB
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x26).toNat, alignSize (8 * nbk)⟩
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  unfold At Frame.At
  rw [nbk_val] at h25
  have hR := And.intro h2 (And.intro h25 h24)
  rv_introT hR
  rv_symTH hp stop [2380, 2230] with [hL, hnD] using [hFree]
  · exact hB.static
  · refine Shared.freePre_intro hB.heap.1 (hB.heap.2.1.symm.subset (by simp)) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [nbk_val]; decide
  all_goals
    obtain ⟨g', hP2, hKe⟩ := post1_free hCx hP1 (b := ⟨(r .x26).toNat, alignSize (8 * nbk)⟩) (by simp)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [nbk_val]; decide)
      hret1_14 hret1_16 hret1_15 hret1_17 r1 hret1_1 hret1_6 hret1_7 hret1_8
    obtain ⟨a1, -, -, -⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
    have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 := by
      have hs := hKe.1 0xf8 (by decide)
      rw [MachineState.getMem_setMem_ne (fun h => by
        have := congrArg BitVec.toNat h
        rw [show (V.sp + 248#64).toNat = V.sp.toNat + 248 from toNat_add_ofNat (by omega)] at this
        rw [hae] at a1; simp only [AllocEnv.image] at a1; simp at this; omega)] at hs
      exact hs.trans hf8
    have e8 : (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)).getMem (V.sp + 232#64) = 0#64 :=
      (hKe.1 0xe8 (by decide)).trans he8
    rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code (by simp [hret1_17]) (by decide) (by decide)
  all_goals try (rw [e1] at hc; exact absurd e8 hc)
  generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
  have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
  have f19 : R .x19 = r .x19 := by rw [← hR]; exact Tactic.rf_get_x19 ..
  have f20 : R .x20 = r .x20 := by rw [← hR]; exact Tactic.rf_get_x20 ..
  have f21 : R .x21 = r .x21 := by rw [← hR]; exact Tactic.rf_get_x21 ..
  have f22 : R .x22 = r .x22 := by rw [← hR]; exact Tactic.rf_get_x22 ..
  have f24 : R .x24 = 2684362768#64 := by rw [← hR]; exact Tactic.rf_get_x24 ..
  have f27 : R .x27 = r .x27 := by rw [← hR]; exact Tactic.rf_get_x27 ..
  clear hR hP2
  obtain ⟨g', hP2, -⟩ := post1_free hCx hP1 (b := ⟨(r .x26).toNat, alignSize (8 * nbk)⟩) (by simp)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hae]; rfl)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [nbk_val]; decide)
    hret1_14 hret1_16 hret1_15 hret1_17 R f2 f20 f21 f22
  simp only [List.cons_append, List.nil_append, List.erase_cons_head] at hP2
  obtain ⟨bK', hP0', -⟩ := id hP2
  obtain ⟨-, hin⟩ := post0_blocks hP0'
  refine k _ _ g' _ ⟨bO, hP2, f24, f27.trans h27, (hKe.1 0xd0 (by decide)).trans hd0,
    (hKe.1 0xd8 (by decide)).trans hd8, ?_, e8⟩
  rw [f19]
  exact bufW_keep oEl_keep hOf fun y ⟨c, hc, hm⟩ => hKe.2 c (hin c (List.mem_append_right _ hc)).1 y hm


set_option rv_sym.heap true in
/-- **Labels 1190 to 1207**: column `0`'s offset (`Err` on `None`, closed: every column has its placement), its
placement in a new buffer of four (`__rust_alloc`, the part's stop). -/
theorem segD1 (hO : Ok V L need) {D : Nat} (hS : Stops V (D + alignSize 96))
    (k : ∀ r M g lv, S1301 V (D + alignSize 96) r M g lv → At V 2602 r M) :
    ∀ r M g lv, S1190 V D r M g lv → At V 2380 r M := by
  intro r M g lv ⟨bO, hP1, h24, h27, hd0, hd8, hOf, he8⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hae := hCx.hae
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  rw [ofs_full hKl] at hOf
  have hWs' : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨v, hv0, hpls⟩ := col0 hKl (pls_some hF.1)
  have hl0 : 0 < (stackRust (kapE V.R0 V.m0 V.rows 6)).1.length := by
    rcases h : (stackRust (kapE V.R0 V.m0 V.rows 6)).1 with _ | ⟨x, xs⟩
    · rw [h] at hv0; simp at hv0
    · simp
  obtain ⟨eb0, hel0, -⟩ := bufW_get hOf hl0
  rw [(List.getElem_eq_iff hl0).2 hv0] at hel0
  obtain ⟨-, ht0, hv⟩ := hel0
  simp only [Nat.mul_zero] at ht0 hv
  have hk0 := bufU_get hK (k := 0) (by rw [hKl]; decide)
  simp only [Nat.mul_zero] at hk0
  have hin0 := (post0_blocks hP0).2
  have hOacc := fun t (ht : t + 8 ≤ 16 * 158) => buf_acc hWs' hOf hB.heap.1
    (fun b hb => (hin0 b (List.mem_append_right _ hb)).1) (t := t) ht
  obtain ⟨_, _, hKle, _⟩ := id hK
  have hKacc := fun t (ht : t + 8 ≤ 8 * 158) => buf_acc hWs' hK hB.heap.1
    (fun b hb => (hin0 b (List.mem_append_left _ hb)).1) (t := t) (by rw [hKl] at hKle; omega)
  have w0 : inWindow (r .x19) 8 = true := by simpa using (hOacc 0 (by decide)).2.1
  have a0 : (r .x19).toNat % 8 = 0 := by simpa using (hOacc 0 (by decide)).2.2.1 rfl
  have w8 : inWindow (r .x19 + 8#64) 8 = true := (hOacc 8 (by decide)).2.1
  have a8 : (r .x19 + 8#64).toNat % 8 = 0 := (hOacc 8 (by decide)).2.2.1 rfl
  have wk : inWindow (r .x21) 8 = true := by simpa using (hKacc 0 (by decide)).2.1
  have ak : (r .x21).toNat % 8 = 0 := by simpa using (hKacc 0 (by decide)).2.2.1 rfl
  have ht0' : M.getMem (r .x19) = 1#64 := by simpa using ht0
  obtain ⟨nR, hRS, hnR⟩ := hO.callees.rustAlloc
  have hRA := hRS.site hae (g := g) (lv := lv) hB.heap.2.2.2
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have h22' : r .x22 = 158#64 := by rw [h22, hKl]
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22' h24)
  rv_introT hR
  rv_symTH hp stop [2602, 2422, 2416] with [hL, hnR] using [hRA]
  all_goals try first | exact w0 | exact w8 | exact wk
  all_goals try exact absurd (hc.symm.trans ht0') (by decide)
  all_goals try exact hB.static
  all_goals try exact AllocAtS.intro hB.heap.1
  · intro fr st r' m' ⟨h10, hn⟩ hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (96#64 : Word).toNat = 96 from rfl,
      show (8#64 : Word).toNat = 8 from rfl] at hn
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢; omega
  all_goals
    obtain ⟨g', hN⟩ := hret1_16
    simp only [show (96#64 : Word).toNat = 96 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hN
    obtain ⟨-, -, a3, -⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
    have hhi := hN.hi
    have hal := le_alignSize 96
    have hsl := V.env.stackLimit.isLt
    have hBm := (Frame.allocR hCx (w0 := 0x160) (w1 := 0x160) (by decide) (by decide) (by decide) hB hret1_14 hN
      (fun _ _ => rfl) hret1_15 hret1_17 (r' := r) h2 trivial).1
    have hE : BufW 24 PEl m1 (r1 .x10) 4 ([] : List (Option PlacementRust))
        [⟨(r1 .x10).toNat, alignSize 96⟩] :=
      ⟨[⟨(r1 .x10).toNat, alignSize 96⟩], [], by simp, by decide, by omega, .inr ⟨by decide, _, rfl, rfl, rfl⟩,
        rfl, fun k hk => absurd hk (by simp), by simp⟩
    have hacc := fun t (ht : t + 8 ≤ 24 * 4) => buf_acc hWs hE hBm.heap.1
      (fun b hb => by simp at hb; simp [hb]) (t := t) ht
    have hq0 := hacc 0 (by decide)
    simp only [BitVec.add_zero] at hq0
  all_goals try first
    | exact (hacc _ (by decide)).2.1
    | exact (hacc _ (by decide)).2.2.1 rfl
    | exact hq0.2.1
    | exact hq0.2.2.1 trivial
    | exact hWs.noCodeAt_of_code (by simp [hret1_17]) (hacc _ (by decide)).2.1 (by decide)
    | exact hWs.noCodeAt_of_code (by simp [hret1_17]) hq0.2.1 (by decide)
  -- column `0`'s placement stored, the header at `sp + 0x160`
  have e8 := (hacc 8 (by decide)).1
  have e16 := (hacc 16 (by decide)).1
  have hlay := V.env.layout
  have hfr := hCx.fr
  have hf2 : FrameW (fun a => ((r1 .x10).toNat ≤ a.toNat ∧ a.toNat < (r1 .x10).toNat + alignSize 96) ∨
      Frame.FW V.toEnt 0x160 0x178 a ∨ (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) m1
      ((((((m1.setMem (r1 .x10) 1#64).setMem (r1 .x10 + 8#64) (M.getMem (r .x21))).setMem (r1 .x10 + 16#64)
        (M.getMem (r .x19 + 8#64))).setMem (V.sp + 352#64) 4#64).setMem (V.sp + 360#64) (r1 .x10)).setMem
        (V.sp + 368#64) 1#64) :=
    ((((((FrameW.refl _ _).setMem (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩)).setMem
      (.inl ⟨by omega, by omega⟩)).setMem (.inr (.inl (Frame.fw_sl hCx (o := 352) (by decide) (by decide)
      (by decide))))).setMem (.inr (.inl (Frame.fw_sl hCx (o := 360) (by decide) (by decide) (by decide))))).setMem
      (.inr (.inl (Frame.fw_sl hCx (o := 368) (by decide) (by decide) (by decide))))
  have hst := V.env.static_frameW hret1_15 hf2 fun a ha => by
    rcases ha with ha | ha | ha
    · exact .inl (by omega)
    · unfold Frame.FW at ha; exact .inr (by omega)
    · exact .inr (by omega)
  have hc : ((((((m1.setMem (r1 .x10) 1#64).setMem (r1 .x10 + 8#64) (M.getMem (r .x21))).setMem (r1 .x10 + 16#64)
      (M.getMem (r .x19 + 8#64))).setMem (V.sp + 352#64) 4#64).setMem (V.sp + 360#64) (r1 .x10)).setMem
      (V.sp + 368#64) 1#64).code = M.code := by simp only [MachineState.code_setMem, hret1_17]
  generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
  have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
  have f10 : R .x10 = r1 .x10 := by rw [← hR]; exact Tactic.rf_get_x10 ..
  have f19 : R .x19 = r .x19 := by rw [← hR]; exact Tactic.rf_get_x19 ..
  have f20 : R .x20 = r .x20 := by rw [← hR]; exact Tactic.rf_get_x20 ..
  have f21 : R .x21 = r .x21 := by rw [← hR]; exact Tactic.rf_get_x21 ..
  have f22 : R .x22 = 158#64 := by rw [← hR]; exact Tactic.rf_get_x22 ..
  have f24 : R .x24 = 2684362768#64 := by rw [← hR]; exact Tactic.rf_get_x24 ..
  have f27 : R .x27 = r .x27 := by rw [← hR]; exact Tactic.rf_get_x27 ..
  clear hR
  have hG := fun B (hB0 : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) =>
    Frame.allocR hCx (w0 := 0x160) (w1 := 0x178) (by decide) (by decide) (by decide) hB0 hret1_14 hN hf2 hst hc
      (r' := R) f2 trivial
  have hKn := (hG _ hB).2
  have hP2 := post1_trans hP1 (Bn := [⟨(r1 .x10).toNat, alignSize 96⟩]) (fun B _ hB0 => (hG B hB0).1)
    (fun o ho => by
      simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho
      exact hKn.1 o (by omega) (by omega))
    (fun c hc _ y hy => hKn.2 c hc y hy) f20 f21 (f22.trans h22'.symm)
  have sk : ∀ o, o < 0x240 → ¬ (0x160 ≤ o ∧ o < 0x178) → ∀ w : Word, M.getMem (sl V.sp o) = w →
      MachineState.getMem ((((((m1.setMem (r1 .x10) 1#64).setMem (r1 .x10 + 8#64) (M.getMem (r .x21))).setMem
        (r1 .x10 + 16#64) (M.getMem (r .x19 + 8#64))).setMem (V.sp + 352#64) 4#64).setMem (V.sp + 360#64)
        (r1 .x10)).setMem (V.sp + 368#64) 1#64) (sl V.sp o) = w := fun o ho hn w h => (hKn.1 o ho hn).trans h
  have hne : ∀ (a : Word) (o : Nat), a.toNat < V.env.stackLimit.toNat → o < 0x240 → a ≠ V.sp + BitVec.ofNat 64 o :=
    fun a o ha ho he => by
      have := congrArg BitVec.toNat he
      rw [show (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o from toNat_add_ofNat (by omega)] at this
      omega
  have g0 := hne (r1 .x10) 0 (by omega) (by decide)
  refine k _ _ g' _ ⟨bO, [⟨(r1 .x10).toNat, alignSize 96⟩],
    [some ⟨(kapE V.R0 V.m0 V.rows 6).getD 0 0, v⟩], hP2, f24, f27.trans h27, sk _ (by decide) (by decide) _ hd0,
    sk _ (by decide) (by decide) _ hd8, ?_, sk _ (by decide) (by decide) _ he8, hpls, ?_, ?_, ?_, ?_⟩
  · rw [f19]
    exact bufW_keep oEl_keep hOf fun y ⟨c, hc, hm⟩ => hKn.2 c (hin0 c (List.mem_append_right _ hc)).1 y hm
  · show MachineState.getMem _ (V.sp + 352#64) = _
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
  · show MachineState.getMem _ (V.sp + 360#64) = _
    rw [f10]
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
  · show MachineState.getMem _ (V.sp + 368#64) = _
    simp (config := { decide := true }) (disch := decide) only [MachineState.getMem_setMem_eq]
  · rw [f10]
    obtain ⟨_, ⟨hk0lt, -, -⟩, -⟩ := bufW_get hK (k := 0) (by rw [hKl]; decide)
    have hg : (kapE V.R0 V.m0 V.rows 6).getD 0 0 = (kapE V.R0 V.m0 V.rows 6)[0]'(by rw [hKl]; decide) :=
      List.getD_eq_getElem ..
    have n1 : r1 .x10 + 8#64 ≠ r1 .x10 + 16#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [e8, e16] at this; omega
    have n2 : r1 .x10 ≠ r1 .x10 + 16#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [e16] at this; omega
    have n3 : r1 .x10 ≠ r1 .x10 + 8#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [e8] at this; omega
    have hs : ∀ (t : Nat), t + 8 ≤ 96 → ∀ (w : Word), MachineState.getMem
        (((m1.setMem (r1 .x10) 1#64).setMem (r1 .x10 + 8#64) (M.getMem (r .x21))).setMem (r1 .x10 + 16#64)
        (M.getMem (r .x19 + 8#64))) (r1 .x10 + BitVec.ofNat 64 t) = w →
        MachineState.getMem ((((((m1.setMem (r1 .x10) 1#64).setMem (r1 .x10 + 8#64) (M.getMem (r .x21))).setMem
        (r1 .x10 + 16#64) (M.getMem (r .x19 + 8#64))).setMem (V.sp + 352#64) 4#64).setMem (V.sp + 360#64)
        (r1 .x10)).setMem (V.sp + 368#64) 1#64) (r1 .x10 + BitVec.ofNat 64 t) = w := fun t ht w h => by
      have ht' := (hacc t ht).1
      rw [MachineState.getMem_setMem_ne (hne _ 368 (by omega) (by decide)),
        MachineState.getMem_setMem_ne (hne _ 360 (by omega) (by decide)),
        MachineState.getMem_setMem_ne (hne _ 352 (by omega) (by decide))]
      exact h
    refine ⟨[⟨(r1 .x10).toNat, alignSize 96⟩], [[]], by simp, by decide, by omega,
      .inr ⟨by decide, _, rfl, rfl, rfl⟩, rfl, fun k hk _ => ?_, by simp⟩
    obtain rfl : k = 0 := by simpa using hk
    have ea : ∀ t, r1 .x10 + BitVec.ofNat 64 (24 * 0) + BitVec.ofNat 64 t = r1 .x10 + BitVec.ofNat 64 t :=
      fun t => by simp
    refine ⟨⟨?_, by rw [hg]; exact hk0lt, ?_, ?_⟩, rfl⟩ <;> rw [ea] <;> refine hs _ (by decide) _ ?_
    · show MachineState.getMem _ (r1 .x10 + 0#64) = 1#64
      rw [BitVec.add_zero, MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_ne n3,
        MachineState.getMem_setMem_eq]
    · show MachineState.getMem _ (r1 .x10 + 8#64) = _
      rw [MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_eq, hg]
      simpa using hk0
    · show MachineState.getMem _ (r1 .x10 + 16#64) = _
      rw [MachineState.getMem_setMem_eq]
      simpa using hv


set_option rv_sym.heap true in
/-- **Labels 1301 to 1316**: the stack's log and the kappas' scratch to their slots, `PL`'s registers, to `PL` at
column `1`. -/
theorem segD2 (hO : Ok V L need) {D : Nat} (k : From V (V.on PL D 1) 2666) :
    ∀ r M g lv, S1301 V D r M g lv → At V 2602 r M := by
  intro r M g lv ⟨bO, bP, ps, hP1, h24, h27, hd0, hd8, hOf, he8, hpls, h160, h168, h170, hPb⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hCx.fr
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hx6 : M.getMem (sl V.sp 0x18) = V.R0 .x10 := hB.km.2.1
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have h22' : r .x22 = 158#64 := by rw [h22, hKl]
  unfold At Frame.At
  have hR := And.intro h2 h22'
  rv_introT hR
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  rv_symTH hp stop [2666] with [hL]
  generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
  have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
  have f5 : R .x5 = 4#64 := by rw [← hR]; exact Tactic.rf_get_x5 ..
  have f6 : R .x6 = V.R0 .x10 := by rw [← hR]; exact (Tactic.rf_get_x6 ..).trans hx6
  have f9 : R .x9 = 1256#64 := by rw [← hR]; exact Tactic.rf_get_x9 ..
  have f10 : R .x10 = r .x10 := by rw [← hR]; exact Tactic.rf_get_x10 ..
  have f14 : R .x14 = 65#64 := by rw [← hR]; exact Tactic.rf_get_x14 ..
  have f15 : R .x15 = 24#64 := by rw [← hR]; exact Tactic.rf_get_x15 ..
  have f16 : R .x16 = 78#64 := by rw [← hR]; exact Tactic.rf_get_x16 ..
  have f17 : R .x17 = 25#64 := by rw [← hR]; exact Tactic.rf_get_x17 ..
  have f18 : R .x18 = 0#64 := by rw [← hR]; exact Tactic.rf_get_x18 ..
  have f19 : R .x19 = r .x19 := by rw [← hR]; exact Tactic.rf_get_x19 ..
  have f20 : R .x20 = r .x20 := by rw [← hR]; exact Tactic.rf_get_x20 ..
  have f21 : R .x21 = r .x21 := by rw [← hR]; exact Tactic.rf_get_x21 ..
  have f22 : R .x22 = 158#64 := by rw [← hR]; exact Tactic.rf_get_x22 ..
  have f23 : R .x23 = 2#64 := by rw [← hR]; exact Tactic.rf_get_x23 ..
  have f24 : R .x24 = r .x19 + 24#64 := by rw [← hR]; exact Tactic.rf_get_x24 ..
  have f26 : R .x26 = 0#64 := by rw [← hR]; exact Tactic.rf_get_x26 ..
  have f27 : R .x27 = r .x21 + 8#64 := by rw [← hR]; exact Tactic.rf_get_x27 ..
  clear hR
  have hP2 := post1_slot hCx (post1_slot hCx hP1 (o := 0xe0) (by decide) (by decide) (by decide) (r .x27) h2 rfl rfl
    rfl) (o := 0xc8) (by decide) (by decide) (by decide) (r .x24) f2 f20 f21 (f22.trans h22'.symm)
  obtain ⟨bK', hP0', hK', -, -⟩ := hP2
  have hkp : ∀ c ∈ lv, ∀ y : Word, c.Mem y.toNat →
      ((M.setMem (sl V.sp 0xe0) (r .x27)).setMem (sl V.sp 0xc8) (r .x24)).getMem y = M.getMem y := fun c hc y hy => by
    have := Frame.blk_heap hCx hB.heap.1 hc
    have h1 := Frame.sl_toNat hCx (Λ := lay) (o := 0xe0) (by decide)
    have h3 := Frame.sl_toNat hCx (Λ := lay) (o := 0xc8) (by decide)
    simp only [Hole.Mem, Hole.stop] at hy
    simp only [lay] at *
    rw [MachineState.getMem_setMem_ne (fun h => by subst h; omega), MachineState.getMem_setMem_ne
      (fun h => by subst h; omega)]
  have hin := (post0_blocks hP0).2
  have hbk : ∀ X, (∀ c ∈ X, c ∈ bO ++ bP) → Multilinear.ExtendClaims.BK M
      ((M.setMem (sl V.sp 0xe0) (r .x27)).setMem (sl V.sp 0xc8) (r .x24)) X := fun X hX y ⟨c, hc, hm⟩ =>
    hkp c (hin c (List.mem_append_right _ (hX c hc))).1 y hm
  have rd : ∀ o, o < 0x240 → o ≠ 0xe0 → o ≠ 0xc8 → ∀ w : Word, M.getMem (sl V.sp o) = w →
      ((M.setMem (sl V.sp 0xe0) (r .x27)).setMem (sl V.sp 0xc8) (r .x24)).getMem (sl V.sp o) = w :=
    fun o ho h1 h3 w h => by
      have e1 := Frame.sl_toNat hCx (Λ := lay) (o := 0xe0) (by decide)
      have e3 := Frame.sl_toNat hCx (Λ := lay) (o := 0xc8) (by decide)
      have e0 := Frame.sl_toNat hCx (Λ := lay) (o := o) ho
      rw [MachineState.getMem_setMem_ne (fun h => by rw [h] at e0; omega), MachineState.getMem_setMem_ne
        (fun h => by rw [h] at e0; omega)]
      exact h
  have p1 : pcap 1 = 4 := by decide
  refine k R _ g lv ⟨by decide, by decide, bP, ps, ⟨bK', bO, by simpa only [List.append_assoc] using hP0',
    rd _ (by decide) (by decide) (by decide) _ hd0, hK', f22, rd _ (by decide) (by decide) (by decide) _ hd8, ?_,
    ?_, ?_, f6, rd _ (by decide) (by decide) (by decide) _ he8⟩, hpls,
    rd _ (by decide) (by decide) (by decide) _ (by rw [p1]; exact h160),
    rd _ (by decide) (by decide) (by decide) _ (by rw [f10]; exact h168),
    rd _ (by decide) (by decide) (by decide) _ h170, ?_, f23, f26, f18, f9, ?_, ?_, f14, f15, f16, f17, f5,
    f20.trans h20⟩
  · rw [f19]; exact bufW_keep oEl_keep hOf (hbk _ fun c hc => by simp [hc])
  · show MachineState.getMem _ (V.sp + 224#64) = _
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
    exact h27
  · show MachineState.getMem _ (V.sp + 200#64) = _
    simp (config := { decide := true }) (disch := decide) only [MachineState.getMem_setMem_eq]
    exact h24
  · rw [f10, p1]; exact bufW_keep pEl_keep hPb (hbk _ fun c hc => by simp [hc])
  · rw [f27, f21]
  · rw [f24, f19]


end BFR

theorem gFR : GFR := fun _ _ _ hO _ hS k =>
  BFR.segA hO (BFR.segB hO (BFR.segC hO (BFR.segD1 hO hS (BFR.segD2 hO k))))

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gFR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gFR
