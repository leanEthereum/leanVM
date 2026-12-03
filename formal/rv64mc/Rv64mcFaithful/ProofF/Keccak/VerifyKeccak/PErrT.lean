/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PErrT

  **L2 of `verify_keccak`**: the tail's `Err` exits (labels 902, 917, 925, 929, 1034, 1042, 1051), the error stored
  in the result's slot, the tail's blocks freed (the slices, the inputs' slot, `low`, the outputs' `open` slot, the
  outputs' point), to the shared drops' entries.

  ## Main results

  * `errt_proof`: `ErrTGoal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PErrL

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto Drops
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat} {X : Ctx}

/-- **The shared drops' blocks kept by a step**, all in use. -/
theorem Drops.Geo.drops (G : Geo X) {g : LHeap} {lv bC bF bL bS : List Hole} (hg : GhostOk X.env.alloc g lv)
    (hbv : ∀ c ∈ bC ++ bF ++ bL ++ bS, c ∈ lv) {W : Word → Prop} {M M2 : MachineState} (hf : FrameW W M M2)
    (h : Drops X M bC bF bL bS) (hW : ∀ a, W a → DW X lv a := by intro a h; exact .inl h) :
    Drops X M2 bC bF bL bS := by
  obtain ⟨⟨c, hC⟩, hFB, hLB, hSB⟩ := h
  exact ⟨⟨c, G.claim hg (fun c h => hbv c (by simp [h])) hf (by norm_num) hC hW⟩,
    G.firstB hg (fun c h => hbv c (by simp [h])) hf hFB hW, G.lanesB hg (fun c h => hbv c (by simp [h])) hf hLB hW,
    G.segB hf hSB hW⟩

/-- **The shared drops' entries**: 948 with a current `mu` block, 957 without. -/
theorem drop_ends {r : Reg → Word} {M : MachineState} {bC bF bL bS : List Hole} (hD : EDone X r M)
    (hH : Heap X (bC ++ bF ++ bL ++ bS) (vkP X.ls) M) (hDs : Drops X M bC bF bL bS)
    (h26 : r .x26 = M.getMem (X.at_ 0x128)) (h9 : r .x9 = M.getMem (X.at_ 0x130)) :
    (r .x26 ≠ 0#64 → E948 X r M) ∧ (r .x26 = 0#64 → E957 X r M) := by
  refine ⟨fun h0 => ⟨bS, bL, bF, bC, hD, hH, hDs, h26, h0, h9⟩, fun h0 => ?_⟩
  obtain ⟨⟨c, hC⟩, hFB, hLB, hSB⟩ := hDs
  obtain ⟨bm, bp, bw, rfl, ⟨esM, hM⟩, ⟨esP, hP⟩, ⟨esW, hW⟩⟩ := claim_parts hC
  have hEB := evec_eb hM
  rw [← h26, h0] at hEB
  obtain rfl := eb_zero hEB
  exact ⟨bS, bL, bF, bp, bw, hD, by simpa using hH, ⟨esP, hP⟩, ⟨esW, hW⟩, hFB, hLB, hSB⟩

/-- The niche test passes a buffer's nonzero capacity. -/
theorem niche_le {c : Word} (h : 16 * c.toNat < 2 ^ 64) (h0 : c ≠ 0#64) :
    ¬ 18446744073709551613#64 < c + 18446744073709551615#64 := by
  have : c.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by simpa using e))
  rw [BitVec.lt_def, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The error's word at `slot + w`, then the niche** (as at 904, 933), `w` 8 or 16. -/
theorem Drops.Geo.resAt (G : Geo X) {r : Reg → Word} {M : MachineState} {bs : List Hole} {δ : Nat}
    (hB : EBase X r M) (hH : Heap X bs δ M) {a w : Word} (ha : a = X.res) (hw : w = 8#64 ∨ w = 16#64)
    (v0 v1 : Word) :
    (∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → EBase X r' ((M.setMem (a + w) v1).setMem a v0)) ∧
    Heap X bs δ ((M.setMem (a + w) v1).setMem a v0) ∧ ((M.setMem (a + w) v1).setMem a v0).getMem X.res = v0 ∧
    FrameW (RW X) M ((M.setMem (a + w) v1).setMem a v0) := by
  subst ha
  obtain ⟨e8, e16, -⟩ := res_words G hB.1.1.2.2.1.1
  have hw' : (X.res + w).toNat = X.res.toNat + 8 ∨ (X.res + w).toNat = X.res.toNat + 16 := by
    rcases hw with rfl | rfl <;> simp [e8, e16]
  have hf : FrameW (RW X) M ((M.setMem (X.res + w) v1).setMem X.res v0) :=
    ((FrameW.refl _ M).setMem ⟨by omega, by omega⟩).setMem ⟨le_refl _, by omega⟩
  obtain ⟨h1, h2⟩ := G.keepRes hB hH hf (by simp only [MachineState.code_setMem])
  exact ⟨h1, h2, MachineState.getMem_setMem_eq .., hf⟩

/-- **`2` stored at `slot + 8`** (as at 927). -/
theorem Drops.Geo.res8 (G : Geo X) {r : Reg → Word} {M : MachineState} {bs : List Hole} {δ : Nat}
    (hB : EBase X r M) (hH : Heap X bs δ M) (v : Word) :
    (∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA →
      EBase X r' (M.setMem (M.getMem (X.sp + 96#64) + 8#64) v)) ∧
    Heap X bs δ (M.setMem (M.getMem (X.sp + 96#64) + 8#64) v) ∧
    FrameW (RW X) M (M.setMem (M.getMem (X.sp + 96#64) + 8#64) v) := by
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, -⟩ := res_words G hB.1.1.2.2.1.1
  rw [e0]
  have hf : FrameW (RW X) M (M.setMem (X.res + 8#64) v) := (FrameW.refl _ M).setMem ⟨by omega, by omega⟩
  obtain ⟨h1, h2⟩ := G.keepRes hB hH hf (by simp only [MachineState.code_setMem])
  exact ⟨h1, h2, hf⟩

/-- **Label 1079, the outputs' point to free** (`x19` its capacity, the niche test), then the drops. -/
def D1079 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO, EDone X r M ∧ Heap X (bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ Drops X M bC bF bL bS ∧
    OutB X M (r .x19) bO ∧ r .x20 = M.getMem (X.at_ 0x128) ∧ r .x9 = M.getMem (X.at_ 0x130) ∧ r .x26 = holesA

/-- **Label 1079**: the outputs' point freed where it has a block, to 948 or 957. -/
theorem k1079 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D1079 X r M) : AtO p i Q ret X.top rest 2158 r M := by
  obtain ⟨bS, bL, bF, bC, bO, hD, hH, hDs, hEB, h20, h9, h26⟩ := h
  have G := Geo.of he F hD.1.1.1
  subst he
  drop_setup
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 (And.intro hD.1.2.2.2
    (And.intro h20 (And.intro h9 h26)))))
  by_cases h0 : r .x19 = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    have hR := And.intro hR h0
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1896, 1914] with [hL]
    · exact hDr.1 _ _ ((drop_ends (hD.of_regs (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x23 ..)) (by simpa using hH) hDs (Tactic.rf_get_x26 ..) (Tactic.rf_get_x9 ..)).1
        ((Tactic.rf_get_x26 ..).trans_ne hc))
    · exact hDr.2.1 _ _ ((drop_ends (hD.of_regs (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x23 ..)) (by simpa using hH) hDs (Tactic.rf_get_x26 ..) (Tactic.rf_get_x9 ..)).2
        ((Tactic.rf_get_x26 ..).trans hc))
    exact absurd hc (by decide)
  have hlt := hEB.1
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bC ++ bF ++ bL ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bC ++ bF ++ bL ++ bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bC ++ bF ++ bL ++ bS ++ X.live)) := AllocAtS.intro hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1896, 1914] with [hL] using [hgD]
  · exact absurd hc_1 (niche_le hlt h0)
  · exact absurd hc_1 (niche_le hlt h0)
  · exact hD.1.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hD.1.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  all_goals
    obtain ⟨hD', hH', hf2⟩ := G.free hD hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
    have hg := hret1_18.get.1
    have hDs' := G.drops hg (fun c hc => List.mem_append_left _ hc) hf2 hDs
    have s296 := G.slot hf2 (o := 296) (by norm_num)
    have s304 := G.slot hf2 (o := 304) (by norm_num)
  · exact hDr.1 _ _ ((drop_ends (hD' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x23 ..)) hH' hDs' ((Tactic.rf_get_x26 ..).trans s296.symm)
      ((Tactic.rf_get_x9 ..).trans s304.symm)).1 ((Tactic.rf_get_x26 ..).trans_ne hc))
  · exact hDr.2.1 _ _ ((drop_ends (hD' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x23 ..)) hH' hDs' ((Tactic.rf_get_x26 ..).trans s296.symm)
      ((Tactic.rf_get_x9 ..).trans s304.symm)).2 ((Tactic.rf_get_x26 ..).trans hc))

theorem mem_drops {c : Hole} {pre bC bF bL bS lv : List Hole} (h : c ∈ bC ++ bF ++ bL ++ bS) :
    c ∈ pre ++ bC ++ bF ++ bL ++ bS ++ lv := by
  simp only [List.mem_append] at h ⊢; rcases h with ((h | h) | h) | h <;> simp [h]

theorem eb_of {a b p c : Word} {bs : List Hole} (h1 : a = p) (h2 : b = c) (h : EB p c bs) : EB a b bs :=
  h1 ▸ h2 ▸ h

theorem d1079_of {r : Reg → Word} {M : MachineState} {bS bL bF bC bO : List Hole} {c : Word} (hD : EDone X r M)
    (hH : Heap X (bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M) (hDs : Drops X M bC bF bL bS) (h19 : r .x19 = c)
    (hO : OutB X M c bO) (h20 : r .x20 = M.getMem (X.at_ 0x128)) (h9 : r .x9 = M.getMem (X.at_ 0x130))
    (h26 : r .x26 = holesA) : D1079 X r M :=
  ⟨bS, bL, bF, bC, bO, hD, hH, hDs, h19 ▸ hO, h20, h9, h26⟩

/-- **Label 1068, `low` to free** (`x18` its capacity, at `0x80`), then the outputs' point, the drops. -/
def D1068 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow, EDone X r M ∧ Heap X (bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧
    Drops X M bC bF bL bS ∧ EB (M.getMem (X.at_ 0x80)) (r .x18) bLow ∧ OutB X M (M.getMem (X.at_ 0x50)) bO ∧
    r .x20 = M.getMem (X.at_ 0x128) ∧ r .x9 = M.getMem (X.at_ 0x130) ∧ r .x26 = holesA

/-- **Label 1068**: `low` freed where it has a block, to 1079. -/
theorem k1068 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D1068 X r M) : AtO p i Q ret X.top rest 2136 r M := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, hD, hH, hDs, hEB, hO, h20, h9, h26⟩ := h
  have G := Geo.of he F hD.1.1.1
  subst he
  drop_setup
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 (And.intro hD.1.2.2.2
    (And.intro h20 (And.intro h9 h26)))))
  by_cases h0 : r .x18 = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    have hR := And.intro hR h0
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [2158] with [hL]
    exact k1079 rfl F hDr (d1079_of (hD.of_regs (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x23 ..)) (by simpa using hH) hDs (Tactic.rf_get_x19 ..) hO (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x26 ..))
    exact absurd rfl hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bO ++ bC ++ bF ++ bL ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bO ++ bC ++ bF ++ bL ++ bS ++ X.live))
    (List.mem_cons_self ..) (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) := AllocAtS.intro hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2158] with [hL] using [hgD]
  · exact absurd hc h0
  · exact hD.1.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hD.1.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hD', hH', hf2⟩ := G.free hD hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  have hg := hret1_18.get.1
  have hDs' := G.drops hg (fun c hc => mem_drops (pre := bO) hc) hf2 hDs
  have hO' : OutB X (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11))
      (M.getMem (X.at_ 0x50)) bO := by
    unfold OutB; rw [G.slot hf2 (by norm_num)]; exact hO
  exact k1079 rfl F hDr (d1079_of (hD' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..)
    (Tactic.rf_get_x23 ..)) hH' hDs' (Tactic.rf_get_x19 ..) hO'
    ((Tactic.rf_get_x20 ..).trans (G.slot hf2 (by norm_num)).symm)
    ((Tactic.rf_get_x9 ..).trans (G.slot hf2 (by norm_num)).symm) (Tactic.rf_get_x26 ..))

/-- **Label 1056, the inputs' slot to free** (`x19` its capacity, at `0x88`), then `low`, the outputs' point, the
drops; the error stored. -/
def D1056 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow bIs, EBase X r M ∧ M.getMem X.res = errTag ∧
    Heap X (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ Drops X M bC bF bL bS ∧
    EB (M.getMem (X.at_ 0x88)) (r .x19) bIs ∧ EB (M.getMem (X.at_ 0x80)) (r .x18) bLow ∧
    OutB X M (M.getMem (X.at_ 0x50)) bO ∧ r .x20 = M.getMem (X.at_ 0x128) ∧ r .x9 = M.getMem (X.at_ 0x130) ∧
    r .x26 = holesA

/-- **Label 1056**: the inputs' slot freed where it has a block, to 1068. -/
theorem k1056 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D1056 X r M) : AtO p i Q ret X.top rest 2112 r M := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, hB, hres, hH, hDs, hEB, hLow, hO, h20, h9, h26⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hB.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp; have hL := F.hL; have hae := G.hae
  have hSB := hDs.2.2.2
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h20 (And.intro h9 h26)))
  have hD : ∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → r' .x8 = M.getMem (X.at_ 0x78) →
      r' .x21 = M.getMem (X.at_ 0x58) → EDone X r' M := fun r' h2 h23 h8 h21 =>
    ⟨hB.of_regs h2 h23, hres, h8.trans hSB.2.2, h21.trans hSB.2.1⟩
  by_cases h0 : r .x19 = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    have hR := And.intro hR h0
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [2136] with [hL]
    · exact k1068 rfl F hDr ⟨bS, bL, bF, bC, bO, bLow, hD _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..)
        (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..), by simpa using hH, hDs, hLow, hO, Tactic.rf_get_x20 ..,
        Tactic.rf_get_x9 .., Tactic.rf_get_x26 ..⟩
    exact absurd rfl hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bLow ++ bO ++ bC ++ bF ++ bL ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live))
    (List.mem_cons_self ..) (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) := AllocAtS.intro hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2136] with [hL] using [hgD]
  · exact absurd hc h0
  · exact hB.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hB.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hB', hres', hH', hf2⟩ := G.freeB hB hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  have hg := hret1_18.get.1
  have hDs' := G.drops hg (fun c hc => mem_drops (pre := bLow ++ bO) (by simpa using hc)) hf2 hDs
  have hO' : OutB X (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11))
      (M.getMem (X.at_ 0x50)) bO := by
    unfold OutB; rw [G.slot hf2 (by norm_num)]; exact hO
  have hO' : OutB X (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11))
      ((MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem (X.at_ 0x50)) bO := by
    rw [G.slot hf2 (by norm_num)]; exact hO'
  have hLow' : EB ((MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem
      (X.at_ 0x80)) (r .x18) bLow := by
    rw [G.slot hf2 (by norm_num)]; exact hLow
  exact k1068 rfl F hDr ⟨bS, bL, bF, bC, bO, bLow, ⟨hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..),
    hres'.trans hres, (Tactic.rf_get_x8 ..).trans hSB.2.2, (Tactic.rf_get_x21 ..).trans hSB.2.1⟩, hH', hDs',
    (Tactic.rf_get_x18 ..).symm ▸ hLow', hO', (Tactic.rf_get_x20 ..).trans (G.slot hf2 (by norm_num)).symm,
    (Tactic.rf_get_x9 ..).trans (G.slot hf2 (by norm_num)).symm, Tactic.rf_get_x26 ..⟩

/-- **Label 935, the outputs' `open` slot to free** (`x18` its capacity, `x21` its pointer), then the drops; the
error stored. -/
def D935 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bOs, EBase X r M ∧ M.getMem X.res = errTag ∧ Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧
    Drops X M bC bF bL bS ∧ EB (r .x21) (r .x18) bOs ∧ r .x26 = M.getMem (X.at_ 0x128) ∧
    r .x9 = M.getMem (X.at_ 0x130)

/-- **Label 935**: the outputs' `open` slot freed where it has a block, to 948 or 957. -/
theorem k935 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D935 X r M) : AtO p i Q ret X.top rest 1870 r M := by
  obtain ⟨bS, bL, bF, bC, bOs, hB, hres, hH, hDs, hEB, h26, h9⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hB.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp; have hL := F.hL; have hae := G.hae
  have hSB := hDs.2.2.2
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h26 h9))
  by_cases h0 : r .x18 = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    have hD : ∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → r' .x8 = M.getMem (X.at_ 0x78) →
        r' .x21 = M.getMem (X.at_ 0x58) → EDone X r' M := fun r' h2 h23 h8 h21 =>
      ⟨hB.of_regs h2 h23, hres, h8.trans hSB.2.2, h21.trans hSB.2.1⟩
    have hH : Heap X (bC ++ bF ++ bL ++ bS) (vkP X.ls) M := by simpa using hH
    have hR := And.intro hR h0
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1896, 1914] with [hL]
    · exact hDr.2.1 _ _ ((drop_ends (hD _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..)
        (Tactic.rf_get_x21 ..)) hH hDs (Tactic.rf_get_x26 ..) (Tactic.rf_get_x9 ..)).2
        ((Tactic.rf_get_x26 ..).trans hc))
    · exact hDr.1 _ _ ((drop_ends (hD _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..)
        (Tactic.rf_get_x21 ..)) hH hDs (Tactic.rf_get_x26 ..) (Tactic.rf_get_x9 ..)).1
        ((Tactic.rf_get_x26 ..).trans_ne hc))
    exact absurd rfl hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bC ++ bF ++ bL ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bC ++ bF ++ bL ++ bS ++ X.live))
    (List.mem_cons_self ..) (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bC ++ bF ++ bL ++ bS ++ X.live)) := AllocAtS.intro hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1896, 1914] with [hL] using [hgD]
  · exact absurd hc_1 h0
  · exact absurd hc_1 h0
  · exact hB.1.2.2.2.2.1
  · rw [hae]; rfl
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hB.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  all_goals
    obtain ⟨hB', hres', hH', hf2⟩ := G.freeB hB hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
    have hg := hret1_18.get.1
    have hDs' := G.drops hg (fun c hc => List.mem_append_left _ hc) hf2 hDs
    have s296 := G.slot hf2 (o := 296) (by norm_num)
    have s304 := G.slot hf2 (o := 304) (by norm_num)
    have s120 := G.slot hf2 (o := 120) (by norm_num)
    have s88 := G.slot hf2 (o := 88) (by norm_num)
    have hD : ∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA →
        r' .x8 = (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem (X.at_ 0x78) →
        r' .x21 = (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem (X.at_ 0x58) →
        EDone X r' (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)) :=
      fun r' h2 h23 h8 h21 => ⟨hB' r' h2 h23, hres'.trans hres, h8.trans (s120.trans hSB.2.2),
        h21.trans (s88.trans hSB.2.1)⟩
  · exact hDr.2.1 _ _ ((drop_ends (hD _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x21 ..)) hH' hDs' ((Tactic.rf_get_x26 ..).trans s296.symm)
      ((Tactic.rf_get_x9 ..).trans s304.symm)).2 ((Tactic.rf_get_x26 ..).trans hc))
  · exact hDr.1 _ _ ((drop_ends (hD _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x21 ..)) hH' hDs' ((Tactic.rf_get_x26 ..).trans s296.symm)
      ((Tactic.rf_get_x9 ..).trans s304.symm)).1 ((Tactic.rf_get_x26 ..).trans_ne hc))

/-- **Label 929, the outputs' error stored at `slot + x12`**, then the niche, to 935. -/
theorem k929 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E929 X r M) : AtO p i Q ret X.top rest 1858 r M := by
  obtain ⟨⟨bS, bL, bF, bC, bOs, hB, hH, hDs, hEB, h26, h9⟩, h12⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hra : X.res.toNat % 8 = 0 := hB.1.1.2.2.1.1
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, e16, w0, w8, w16, a8, a16⟩ := res_words G hra
  have hcode : M.code = X.m.code := hB.1.2.2.2.2.2
  obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
  have hg := hat.1
  rcases h12 with h12 | h12
  all_goals
    have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h26 (And.intro h9 h12)))
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1870] with [hL]
  · obtain ⟨hB', hH', hv0, hf⟩ := G.resAt hB hH e0 (w := 8#64) (.inl rfl)
      18446744073709551615#64 24#64
    have hDs' := G.drops hg (fun c hc => mem_drops (pre := bOs) hc) hf hDs G.resW
    have s296 := G.slot (lv := []) hf (o := 296) (by norm_num) G.resW
    have s304 := G.slot (lv := []) hf (o := 304) (by norm_num) G.resW
    exact k935 rfl F hDr ⟨bS, bL, bF, bC, bOs, hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..), hv0, hH', hDs',
      eb_of (Tactic.rf_get_x21 ..) (Tactic.rf_get_x18 ..) hEB, (Tactic.rf_get_x26 ..).trans s296.symm,
      (Tactic.rf_get_x9 ..).trans s304.symm⟩
  · obtain ⟨hB', hH', hv0, hf⟩ := G.resAt hB hH e0 (w := 16#64) (.inr rfl)
      18446744073709551615#64 24#64
    have hDs' := G.drops hg (fun c hc => mem_drops (pre := bOs) hc) hf hDs G.resW
    have s296 := G.slot (lv := []) hf (o := 296) (by norm_num) G.resW
    have s304 := G.slot (lv := []) hf (o := 304) (by norm_num) G.resW
    exact k935 rfl F hDr ⟨bS, bL, bF, bC, bOs, hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..), hv0, hH', hDs',
      eb_of (Tactic.rf_get_x21 ..) (Tactic.rf_get_x18 ..) hEB, (Tactic.rf_get_x26 ..).trans s296.symm,
      (Tactic.rf_get_x9 ..).trans s304.symm⟩

/-- **Label 925, the word's `next_scalar` ran out**: the error's word at `slot + 8`, to 929 with `x12 = 16`. -/
theorem k925 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E925 X r M) : AtO p i Q ret X.top rest 1850 r M := by
  obtain ⟨bS, bL, bF, bC, bOs, hB, hH, hDs, hEB, h26, h9⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hra : X.res.toNat % 8 = 0 := hB.1.1.2.2.1.1
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, e16, w0, w8, w16, a8, a16⟩ := res_words G hra
  have hcode : M.code = X.m.code := hB.1.2.2.2.2.2
  obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
  have hg := hat.1
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h26 h9))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1858] with [hL]
  obtain ⟨hB', hH', hf⟩ := G.res8 hB hH 2#64
  have hDs' := G.drops hg (fun c hc => mem_drops (pre := bOs) hc) hf hDs G.resW
  have s296 := G.slot (lv := []) hf (o := 296) (by norm_num) G.resW
  have s304 := G.slot (lv := []) hf (o := 304) (by norm_num) G.resW
  exact k929 rfl F hDr ⟨⟨bS, bL, bF, bC, bOs, hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..), hH', hDs',
    eb_of (Tactic.rf_get_x21 ..) (Tactic.rf_get_x18 ..) hEB, (Tactic.rf_get_x26 ..).trans s296.symm,
    (Tactic.rf_get_x9 ..).trans s304.symm⟩, .inr (Tactic.rf_get_x12 ..)⟩

/-- **Label 917, the outputs' `open` failed**: stored, to 948 or 957. -/
theorem k917 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E917 X r M) : AtO p i Q ret X.top rest 1834 r M := by
  obtain ⟨bS, bL, bF, bC, hB, hH, hDs, h10, h26, h9⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hra : X.res.toNat % 8 = 0 := hB.1.1.2.2.1.1
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, e16, w0, w8, w16, a8, a16⟩ := res_words G hra
  have hcode : M.code = X.m.code := hB.1.2.2.2.2.2
  obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
  have hg := hat.1
  have hSB := hDs.2.2.2
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h10 (And.intro h26 h9)))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1896, 1914] with [hL]
  all_goals
    obtain ⟨hB', hH', hv0, hf⟩ := G.res3 hB hH errTag (r .x21) (r .x20)
    have hDs' := G.drops hg (fun c hc => List.mem_append_left _ hc) hf hDs G.resW
    have s296 := G.slot (lv := []) hf (o := 296) (by norm_num) G.resW
    have s304 := G.slot (lv := []) hf (o := 304) (by norm_num) G.resW
    have s120 := G.slot (lv := []) hf (o := 120) (by norm_num) G.resW
    have s88 := G.slot (lv := []) hf (o := 88) (by norm_num) G.resW
    generalize ((M.setMem (M.getMem (X.sp + 96#64)) errTag).setMem (M.getMem (X.sp + 96#64) + 8#64)
      (r .x21)).setMem (M.getMem (X.sp + 96#64) + 16#64) (r .x20) = M3 at *
    have hD3 : ∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → r' .x8 = M3.getMem (X.at_ 120) →
        r' .x21 = M3.getMem (X.at_ 88) → EDone X r' M3 := fun r' h2 h23 h8 h21 =>
      ⟨hB' r' h2 h23, hv0, h8.trans (s120.trans hSB.2.2), h21.trans (s88.trans hSB.2.1)⟩
  · exact hDr.1 _ _ ((drop_ends (hD3 _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x21 ..)) hH' hDs' ((Tactic.rf_get_x26 ..).trans s296.symm)
      ((Tactic.rf_get_x9 ..).trans s304.symm)).1 ((Tactic.rf_get_x26 ..).trans_ne hc))
  · exact hDr.2.1 _ _ ((drop_ends (hD3 _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x21 ..)) hH' hDs' ((Tactic.rf_get_x26 ..).trans s296.symm)
      ((Tactic.rf_get_x9 ..).trans s304.symm)).2 ((Tactic.rf_get_x26 ..).trans hc))

/-- **Label 1034, the pack's `sumcheck` failed**: stored, to 1079. -/
theorem k1034 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E1034 X r M) : AtO p i Q ret X.top rest 2068 r M := by
  obtain ⟨bS, bL, bF, bC, bO, hB, hH, hDs, hO, h26, h20, h9⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hra : X.res.toNat % 8 = 0 := hB.1.1.2.2.1.1
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, e16, w0, w8, w16, a8, a16⟩ := res_words G hra
  have hcode : M.code = X.m.code := hB.1.2.2.2.2.2
  obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
  have hg := hat.1
  have hSB := hDs.2.2.2
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h26 (And.intro h20 h9)))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2158] with [hL]
  obtain ⟨hB', hH', hv0, hf⟩ := G.res3 hB hH errTag (r .x11) (r .x21)
  have hDs' := G.drops hg (fun c hc => mem_drops (pre := bO) hc) hf hDs G.resW
  have s296 := G.slot (lv := []) hf (o := 296) (by norm_num) G.resW
  have s304 := G.slot (lv := []) hf (o := 304) (by norm_num) G.resW
  have s120 := G.slot (lv := []) hf (o := 120) (by norm_num) G.resW
  have s88 := G.slot (lv := []) hf (o := 88) (by norm_num) G.resW
  have s48 := G.slot (lv := []) hf (o := 48) (by norm_num) G.resW
  generalize ((M.setMem (M.getMem (X.sp + 96#64)) errTag).setMem (M.getMem (X.sp + 96#64) + 8#64)
    (r .x11)).setMem (M.getMem (X.sp + 96#64) + 16#64) (r .x21) = M3 at *
  have hO' : OutB X M3 (r .x19) bO := by unfold OutB; rw [s48]; exact hO
  exact k1079 rfl F hDr (d1079_of ⟨hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..), hv0,
    (Tactic.rf_get_x8 ..).trans (s120.trans hSB.2.2), (Tactic.rf_get_x21 ..).trans (s88.trans hSB.2.1)⟩ hH' hDs'
    (Tactic.rf_get_x19 ..) hO' ((Tactic.rf_get_x20 ..).trans s296.symm) ((Tactic.rf_get_x9 ..).trans s304.symm)
    (Tactic.rf_get_x26 ..))

/-- **Label 1042, the inputs' `open` failed**: stored, to 1068. -/
theorem k1042 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E1042 X r M) : AtO p i Q ret X.top rest 2084 r M := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, hB, hH, hDs, hLow, hO, h20, h9⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hra : X.res.toNat % 8 = 0 := hB.1.1.2.2.1.1
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, e16, w0, w8, w16, a8, a16⟩ := res_words G hra
  have hcode : M.code = X.m.code := hB.1.2.2.2.2.2
  obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
  have hg := hat.1
  have hSB := hDs.2.2.2
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h20 h9))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2136] with [hL]
  obtain ⟨hB', hH', hv0, hf⟩ := G.res3 hB hH 18446744073709551615#64 (r .x12) (r .x8)
  have hDs' := G.drops hg (fun c hc => mem_drops (pre := bLow ++ bO) (by simpa using hc)) hf hDs G.resW
  have s296 := G.slot (lv := []) hf (o := 296) (by norm_num) G.resW
  have s304 := G.slot (lv := []) hf (o := 304) (by norm_num) G.resW
  have s120 := G.slot (lv := []) hf (o := 120) (by norm_num) G.resW
  have s88 := G.slot (lv := []) hf (o := 88) (by norm_num) G.resW
  have s48 := G.slot (lv := []) hf (o := 48) (by norm_num) G.resW
  have s80 := G.slot (lv := []) hf (o := 80) (by norm_num) G.resW
  have s128 := G.slot (lv := []) hf (o := 128) (by norm_num) G.resW
  generalize ((M.setMem (M.getMem (X.sp + 96#64)) 18446744073709551615#64).setMem (M.getMem (X.sp + 96#64) + 8#64)
    (r .x12)).setMem (M.getMem (X.sp + 96#64) + 16#64) (r .x8) = M3 at *
  have hO' : OutB X M3 (M3.getMem (X.at_ 0x50)) bO := by unfold OutB; rw [s48, s80]; exact hO
  have hLow' : EB (M3.getMem (X.at_ 0x80)) (r .x18) bLow := by rw [s128]; exact hLow
  exact k1068 rfl F hDr ⟨bS, bL, bF, bC, bO, bLow, ⟨hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..), hv0,
    (Tactic.rf_get_x8 ..).trans (s120.trans hSB.2.2), (Tactic.rf_get_x21 ..).trans (s88.trans hSB.2.1)⟩, hH', hDs',
    eb_of rfl (Tactic.rf_get_x18 ..) hLow', hO', (Tactic.rf_get_x20 ..).trans s296.symm,
    (Tactic.rf_get_x9 ..).trans s304.symm, Tactic.rf_get_x26 ..⟩

/-- **Label 1051, `next_scalars(64)` failed**: stored, to 1056. -/
theorem k1051 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E1051 X r M) : AtO p i Q ret X.top rest 2102 r M := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, hB, hH, hDs, hIs, hLow, hO, h10, h20, h9⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hra : X.res.toNat % 8 = 0 := hB.1.1.2.2.1.1
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, e16, w0, w8, w16, a8, a16⟩ := res_words G hra
  have hcode : M.code = X.m.code := hB.1.2.2.2.2.2
  obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
  have hg := hat.1
  have hSB := hDs.2.2.2
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h10 (And.intro h20 h9)))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2112] with [hL]
  obtain ⟨hB', hH', hv0, hf⟩ := G.res3 hB hH errTag (r .x12) (r .x13)
  have hDs' := G.drops hg (fun c hc => mem_drops (pre := bIs ++ bLow ++ bO) (by simpa using hc)) hf hDs G.resW
  have s296 := G.slot (lv := []) hf (o := 296) (by norm_num) G.resW
  have s304 := G.slot (lv := []) hf (o := 304) (by norm_num) G.resW
  have s48 := G.slot (lv := []) hf (o := 48) (by norm_num) G.resW
  have s80 := G.slot (lv := []) hf (o := 80) (by norm_num) G.resW
  have s128 := G.slot (lv := []) hf (o := 128) (by norm_num) G.resW
  have s136 := G.slot (lv := []) hf (o := 136) (by norm_num) G.resW
  generalize ((M.setMem (M.getMem (X.sp + 96#64)) errTag).setMem (M.getMem (X.sp + 96#64) + 8#64)
    (r .x12)).setMem (M.getMem (X.sp + 96#64) + 16#64) (r .x13) = M3 at *
  have hO' : OutB X M3 (M3.getMem (X.at_ 0x50)) bO := by unfold OutB; rw [s48, s80]; exact hO
  have hLow' : EB (M3.getMem (X.at_ 0x80)) (r .x18) bLow := by rw [s128]; exact hLow
  have hIs' : EB (M3.getMem (X.at_ 0x88)) (r .x19) bIs := by rw [s136]; exact hIs
  exact k1056 rfl F hDr ⟨bS, bL, bF, bC, bO, bLow, bIs, hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..), hv0,
    hH', hDs', eb_of rfl (Tactic.rf_get_x19 ..) hIs', eb_of rfl (Tactic.rf_get_x18 ..) hLow', hO',
    (Tactic.rf_get_x20 ..).trans s296.symm, (Tactic.rf_get_x9 ..).trans s304.symm, Tactic.rf_get_x26 ..⟩

/-- **Label 906, the slices to free** (`x24` their capacity, at `0x20`), then the inputs' slot, `low`, the outputs'
point, the drops; the error stored. -/
def D906 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow bIs bSl, EBase X r M ∧ M.getMem X.res = errTag ∧
    Heap X (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ Drops X M bC bF bL bS ∧
    EB (M.getMem (X.at_ 0x20)) (r .x24) bSl ∧ EB (M.getMem (X.at_ 0x88)) (r .x19) bIs ∧
    EB (M.getMem (X.at_ 0x80)) (r .x18) bLow ∧ OutB X M (M.getMem (X.at_ 0x50)) bO ∧
    r .x20 = M.getMem (X.at_ 0x128) ∧ r .x9 = M.getMem (X.at_ 0x130) ∧ r .x26 = holesA

/-- **Label 906**: the slices freed where they have a block, to 1056. -/
theorem k906 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D906 X r M) : AtO p i Q ret X.top rest 1812 r M := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hB, hres, hH, hDs, hEB, hIs, hLow, hO, h20, h9, h26⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hB.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp; have hL := F.hL; have hae := G.hae
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h20 (And.intro h9 h26)))
  by_cases h0 : r .x24 = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    have hR := And.intro hR h0
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [2112] with [hL]
    · exact k1056 rfl F hDr ⟨bS, bL, bF, bC, bO, bLow, bIs, hB.of_regs (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..),
        hres, by simpa using hH, hDs, eb_of rfl (Tactic.rf_get_x19 ..) hIs, eb_of rfl (Tactic.rf_get_x18 ..) hLow,
        hO, Tactic.rf_get_x20 .., Tactic.rf_get_x9 .., Tactic.rf_get_x26 ..⟩
    exact absurd rfl hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live))
    (List.mem_cons_self ..) (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) :=
    AllocAtS.intro hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2112] with [hL] using [hgD]
  · exact absurd hc h0
  · exact hB.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hB.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hB', hres', hH', hf2⟩ := G.freeB hB hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  have hg := hret1_18.get.1
  have hDs' := G.drops hg (fun c hc => mem_drops (pre := bIs ++ bLow ++ bO) (by simpa using hc)) hf2 hDs
  have hO' : OutB X (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11))
      (M.getMem (X.at_ 0x50)) bO := by
    unfold OutB; rw [G.slot hf2 (by norm_num)]; exact hO
  have hO' : OutB X (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11))
      ((MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem (X.at_ 0x50)) bO := by
    rw [G.slot hf2 (by norm_num)]; exact hO'
  have hLow' : EB ((MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem
      (X.at_ 0x80)) (r .x18) bLow := by
    rw [G.slot hf2 (by norm_num)]; exact hLow
  have hIs' : EB ((MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem
      (X.at_ 0x88)) (r .x19) bIs := by
    rw [G.slot hf2 (by norm_num)]; exact hIs
  exact k1056 rfl F hDr ⟨bS, bL, bF, bC, bO, bLow, bIs, hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..),
    hres'.trans hres, hH', hDs', eb_of rfl (Tactic.rf_get_x19 ..) hIs', eb_of rfl (Tactic.rf_get_x18 ..) hLow', hO',
    (Tactic.rf_get_x20 ..).trans (G.slot hf2 (by norm_num)).symm,
    (Tactic.rf_get_x9 ..).trans (G.slot hf2 (by norm_num)).symm, Tactic.rf_get_x26 ..⟩

/-- **Label 902, the inputs' error at `slot + x12`**: stored, to 906. -/
theorem k902 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E902 X r M) : AtO p i Q ret X.top rest 1804 r M := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hB, hH, hDs, hSl, hIs, hLow, hO, h20, h9, h25, h12, h26⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hra : X.res.toNat % 8 = 0 := hB.1.1.2.2.1.1
  obtain ⟨e8, e16, w0, w8, w16, a8, a16⟩ := res_words G hra
  have hcode : M.code = X.m.code := hB.1.2.2.2.2.2
  obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
  have hg := hat.1
  rcases h12 with h12 | h12
  all_goals
    have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h20 (And.intro h9 (And.intro h25
      (And.intro h12 h26)))))
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1812] with [hL]
  · obtain ⟨hB', hH', hv0, hf⟩ := G.resAt hB hH (a := X.res) rfl (w := 8#64) (.inl rfl)
      18446744073709551615#64 (r .x22)
    have hDs' := G.drops hg (fun c hc => mem_drops (pre := bSl ++ bIs ++ bLow ++ bO) (by simpa using hc)) hf hDs
      G.resW
    have s296 := G.slot (lv := []) hf (o := 296) (by norm_num) G.resW
    have s304 := G.slot (lv := []) hf (o := 304) (by norm_num) G.resW
    have s48 := G.slot (lv := []) hf (o := 48) (by norm_num) G.resW
    have s80 := G.slot (lv := []) hf (o := 80) (by norm_num) G.resW
    have s128 := G.slot (lv := []) hf (o := 128) (by norm_num) G.resW
    have s136 := G.slot (lv := []) hf (o := 136) (by norm_num) G.resW
    have s32 := G.slot (lv := []) hf (o := 32) (by norm_num) G.resW
    generalize (M.setMem (X.res + 8#64) (r .x22)).setMem X.res 18446744073709551615#64 = M3 at *
    have hO' : OutB X M3 (M3.getMem (X.at_ 0x50)) bO := by unfold OutB; rw [s48, s80]; exact hO
    have hLow' : EB (M3.getMem (X.at_ 0x80)) (r .x18) bLow := by rw [s128]; exact hLow
    have hIs' : EB (M3.getMem (X.at_ 0x88)) (r .x19) bIs := by rw [s136]; exact hIs
    have hSl' : EB (M3.getMem (X.at_ 0x20)) (r .x24) bSl := by rw [s32]; exact hSl
    exact k906 rfl F hDr ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..),
      hv0, hH', hDs', eb_of rfl (Tactic.rf_get_x24 ..) hSl', eb_of rfl (Tactic.rf_get_x19 ..) hIs',
      eb_of rfl (Tactic.rf_get_x18 ..) hLow', hO', (Tactic.rf_get_x20 ..).trans s296.symm,
      (Tactic.rf_get_x9 ..).trans s304.symm, Tactic.rf_get_x26 ..⟩
  · obtain ⟨hB', hH', hv0, hf⟩ := G.resAt hB hH (a := X.res) rfl (w := 16#64) (.inr rfl)
      18446744073709551615#64 (r .x22)
    have hDs' := G.drops hg (fun c hc => mem_drops (pre := bSl ++ bIs ++ bLow ++ bO) (by simpa using hc)) hf hDs
      G.resW
    have s296 := G.slot (lv := []) hf (o := 296) (by norm_num) G.resW
    have s304 := G.slot (lv := []) hf (o := 304) (by norm_num) G.resW
    have s48 := G.slot (lv := []) hf (o := 48) (by norm_num) G.resW
    have s80 := G.slot (lv := []) hf (o := 80) (by norm_num) G.resW
    have s128 := G.slot (lv := []) hf (o := 128) (by norm_num) G.resW
    have s136 := G.slot (lv := []) hf (o := 136) (by norm_num) G.resW
    have s32 := G.slot (lv := []) hf (o := 32) (by norm_num) G.resW
    generalize (M.setMem (X.res + 16#64) (r .x22)).setMem X.res 18446744073709551615#64 = M3 at *
    have hO' : OutB X M3 (M3.getMem (X.at_ 0x50)) bO := by unfold OutB; rw [s48, s80]; exact hO
    have hLow' : EB (M3.getMem (X.at_ 0x80)) (r .x18) bLow := by rw [s128]; exact hLow
    have hIs' : EB (M3.getMem (X.at_ 0x88)) (r .x19) bIs := by rw [s136]; exact hIs
    have hSl' : EB (M3.getMem (X.at_ 0x20)) (r .x24) bSl := by rw [s32]; exact hSl
    exact k906 rfl F hDr ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..),
      hv0, hH', hDs', eb_of rfl (Tactic.rf_get_x24 ..) hSl', eb_of rfl (Tactic.rf_get_x19 ..) hIs',
      eb_of rfl (Tactic.rf_get_x18 ..) hLow', hO', (Tactic.rf_get_x20 ..).trans s296.symm,
      (Tactic.rf_get_x9 ..).trans s304.symm, Tactic.rf_get_x26 ..⟩

/-- **L2**: the tail's `Err`s. -/
theorem errt_proof : ErrTGoal env p i L n need := fun _ _ _ _ he F _ hDr =>
  ⟨fun _ _ h => k902 he F hDr h, fun _ _ h => k917 he F hDr h, fun _ _ h => k925 he F hDr h,
    fun _ _ h => k929 he F hDr h, fun _ _ h => k1034 he F hDr h, fun _ _ h => k1042 he F hDr h,
    fun _ _ h => k1051 he F hDr h⟩

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.errt_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.errt_proof
