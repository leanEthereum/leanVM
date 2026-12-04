/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PErrL

  **L1 of `verify_keccak`**: the layers' and `committed`'s `Err` exits (labels 627, 637, 670), the error stored in
  the result's slot, the blocks before the shared drops freed, to the drops' entries.

  ## Main results

  * `errl_proof`: `ErrLGoal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PDrops

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto Drops
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat} {X : Ctx}

/-! ## The error stored in the result's slot -/

/-- The result's first three words. -/
def RW (X : Ctx) (a : Word) : Prop := X.res.toNat ≤ a.toNat ∧ a.toNat < X.res.toNat + 24

theorem Drops.Geo.resW (G : Geo X) {lv : List Hole} : ∀ a, RW X a → DW X lv a := fun a h =>
  .inr (by have := G.res; have := h.1; omega)

/-- **Stores into the result's first words** keep the frame, the heap, every frame slot. -/
theorem Drops.Geo.keepRes (G : Geo X) {r : Reg → Word} {M M' : MachineState} {bs : List Hole} {δ : Nat}
    (hB : EBase X r M) (hH : Heap X bs δ M) (hf : FrameW (RW X) M M') (hc : M'.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → EBase X r' M') ∧ Heap X bs δ M' := by
  obtain ⟨⟨hEnt, -, hsv, hFW, hS, hcode⟩, hMN, h60, -⟩ := hB
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := hH
  have hrs := G.res
  have hsl := G.stk
  have hroom := G.room
  have hsp := sp_toNat G.top
  have hwf := G.win.winFacts
  unfold WinFacts at hwf
  have hae := G.hae
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rw [hae] at hok hst; simp only [AllocEnv.image] at hok hst
  refine ⟨fun r' h2 h23 => ⟨⟨hEnt, h2, fun k hk => ?_, FrameW.trans hFW hf fun a h => ?_,
      X.env.static_frameW hS hf fun a h => ?_, hc.trans hcode⟩, hMN, ?_, h23⟩,
    ⟨⟨g, allocAt_frame hat hf fun a h => keepA_out hat.1 ?_, hhi⟩, hnd, hbs, fun c hc a ha => ?_⟩⟩
  · have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [show X.at_ (0xa48 - 8 * k) = X.at_ (0xa48 - 8 * k) from rfl, G.slot (lv := []) hf (by omega) G.resW]
    exact hsv k hk
  · exact .inr (.inl (.inl ⟨h.1, show a.toNat < X.res.toNat + 88 by have := h.2; omega⟩))
  · have := X.env.layout; have := h.1; right; omega
  · rw [G.slot (lv := []) hf (by norm_num) G.resW]; exact h60
  · have := h.1; rw [hae]; simp only [AllocEnv.image]; omega
  · obtain ⟨-, -, -, hlo, hhi'⟩ := hat.1.2.2.1.block c (List.mem_append_right _ hc)
    rw [hat.1.2.1, hae] at hhi'
    simp only [AllocEnv.image, Hole.stop] at hhi'
    simp only [Hole.Mem, Hole.stop] at ha
    exact (hf a fun h => by have := h.1; omega).trans (hlv c hc a (by simp only [Hole.Mem, Hole.stop]; omega))

/-- The result's slot's words, as a store reads them. -/
theorem res_words (G : Geo X) (hra : X.res.toNat % 8 = 0) :
    (X.res + 8#64).toNat = X.res.toNat + 8 ∧ (X.res + 16#64).toNat = X.res.toNat + 16 ∧
      inWindow X.res 8 = true ∧ inWindow (X.res + 8#64) 8 = true ∧ inWindow (X.res + 16#64) 8 = true ∧
      (X.res + 8#64).toNat % 8 = 0 ∧ (X.res + 16#64).toNat % 8 = 0 := by
  have hrs := G.res
  have hsl := G.stk
  have hroom := G.room
  have e8 : (X.res + 8#64).toNat = X.res.toNat + 8 := Rv64mc.toNat_add_ofNat (by omega)
  have e16 : (X.res + 16#64).toNat = X.res.toNat + 16 := Rv64mc.toNat_add_ofNat (by omega)
  refine ⟨e8, e16, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [inWindow_iff, e8, e16] <;> omega

/-- **Three words stored at the result** (as at 627 and 670). -/
theorem Drops.Geo.res3 (G : Geo X) {r : Reg → Word} {M : MachineState} {bs : List Hole} {δ : Nat}
    (hB : EBase X r M) (hH : Heap X bs δ M) (v0 v1 v2 : Word) :
    (∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA →
      EBase X r' (((M.setMem (M.getMem (X.sp + 96#64)) v0).setMem (M.getMem (X.sp + 96#64) + 8#64) v1).setMem
        (M.getMem (X.sp + 96#64) + 16#64) v2)) ∧
    Heap X bs δ (((M.setMem (M.getMem (X.sp + 96#64)) v0).setMem (M.getMem (X.sp + 96#64) + 8#64) v1).setMem
        (M.getMem (X.sp + 96#64) + 16#64) v2) ∧
    (((M.setMem (M.getMem (X.sp + 96#64)) v0).setMem (M.getMem (X.sp + 96#64) + 8#64) v1).setMem
        (M.getMem (X.sp + 96#64) + 16#64) v2).getMem X.res = v0 ∧
    FrameW (RW X) M (((M.setMem (M.getMem (X.sp + 96#64)) v0).setMem (M.getMem (X.sp + 96#64) + 8#64) v1).setMem
        (M.getMem (X.sp + 96#64) + 16#64) v2) := by
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, e16, -⟩ := res_words G hB.1.1.2.2.1.1
  rw [e0]
  have hf : FrameW (RW X) M (((M.setMem X.res v0).setMem (X.res + 8#64) v1).setMem (X.res + 16#64) v2) :=
    (((FrameW.refl _ M).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
      ⟨by omega, by omega⟩
  have hc : (((M.setMem X.res v0).setMem (X.res + 8#64) v1).setMem (X.res + 16#64) v2).code = M.code := by
    simp only [MachineState.code_setMem]
  obtain ⟨h1, h2⟩ := G.keepRes hB hH hf hc
  refine ⟨h1, h2, ?_, hf⟩
  rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega), MachineState.getMem_setMem_ne
    (fun e => by have := congrArg BitVec.toNat e; omega), MachineState.getMem_setMem_eq]

/-- **Two words stored at the result** (as at 640). -/
theorem Drops.Geo.res2 (G : Geo X) {r : Reg → Word} {M : MachineState} {bs : List Hole} {δ : Nat}
    (hB : EBase X r M) (hH : Heap X bs δ M) (v0 v1 : Word) :
    (∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA →
      EBase X r' ((M.setMem (M.getMem (X.sp + 96#64)) v0).setMem (M.getMem (X.sp + 96#64) + 8#64) v1)) ∧
    Heap X bs δ ((M.setMem (M.getMem (X.sp + 96#64)) v0).setMem (M.getMem (X.sp + 96#64) + 8#64) v1) ∧
    ((M.setMem (M.getMem (X.sp + 96#64)) v0).setMem (M.getMem (X.sp + 96#64) + 8#64) v1).getMem X.res = v0 ∧
    FrameW (RW X) M ((M.setMem (M.getMem (X.sp + 96#64)) v0).setMem (M.getMem (X.sp + 96#64) + 8#64) v1) := by
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, -⟩ := res_words G hB.1.1.2.2.1.1
  rw [e0]
  have hf : FrameW (RW X) M ((M.setMem X.res v0).setMem (X.res + 8#64) v1) :=
    ((FrameW.refl _ M).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩
  have hc : ((M.setMem X.res v0).setMem (X.res + 8#64) v1).code = M.code := by
    simp only [MachineState.code_setMem]
  obtain ⟨h1, h2⟩ := G.keepRes hB hH hf hc
  refine ⟨h1, h2, ?_, hf⟩
  rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
    MachineState.getMem_setMem_eq]

/-- `EBase` reads two registers. -/
theorem EBase.of_regs {r r' : Reg → Word} {M : MachineState} (h : EBase X r M) (h2 : r' .x2 = X.sp)
    (h23 : r' .x23 = allocA) : EBase X r' M :=
  ⟨⟨h.1.1, h2, h.1.2.2⟩, h.2.1, h.2.2.1, h23⟩

/-- **Label 670, a later layer's `Err`**: stored, to 948 or 957. -/
theorem k670 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E670 X r M) : AtO p i Q ret X.top rest 1340 r M := by
  obtain ⟨bS, bL, bF, bC, hB, hH, ⟨⟨c, hC⟩, hFB, hLB, hSB⟩, h26, h8⟩ := h
  obtain ⟨bm, bp, bw, rfl, ⟨esM, hM⟩, ⟨esP, hP⟩, ⟨esW, hW⟩⟩ := claim_parts hC
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hra : X.res.toNat % 8 = 0 := hB.1.1.2.2.1.1
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, e16, w0, w8, w16, a8, a16⟩ := res_words G hra
  have hcode : M.code = X.m.code := hB.1.2.2.2.2.2
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h26 h8))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1896, 1914] with [hL]
  all_goals
    obtain ⟨hB', hH', hv0, hf⟩ := G.res3 hB hH 18446744073709551615#64 (M.getMem (X.sp + 1480#64))
      (M.getMem (X.sp + 1488#64))
    obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
    have hg := hat.1
    have s26 := G.slot (lv := []) hf (o := 296) (by norm_num) G.resW
    have s304 := G.slot (lv := []) hf (o := 304) (by norm_num) G.resW
    have s120 := G.slot (lv := []) hf (o := 120) (by norm_num) G.resW
    have s88 := G.slot (lv := []) hf (o := 88) (by norm_num) G.resW
    have hFB' := G.firstB hg (fun c hc => by simp [hc]) hf hFB G.resW
    have hLB' := G.lanesB hg (fun c hc => by simp [hc]) hf hLB G.resW
    have hSB' := G.segB (lv := []) hf hSB G.resW
    have hP' := G.evec hg (fun c hc => by simp [hc]) hf (by norm_num) hP G.resW
    have hW' := G.evec hg (fun c hc => by simp [hc]) hf (by norm_num) hW G.resW
    have hC' := G.claim hg (fun c hc => by
      simp only [List.mem_append] at hc ⊢; rcases hc with (h | h) | h <;> simp [h]) hf (by norm_num) hC G.resW
    generalize ((M.setMem (M.getMem (X.sp + 96#64)) 18446744073709551615#64).setMem (M.getMem (X.sp + 96#64) + 8#64)
      (M.getMem (X.sp + 1480#64))).setMem (M.getMem (X.sp + 96#64) + 16#64) (M.getMem (X.sp + 1488#64)) = M3 at *
    have hD3 : ∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → r' .x8 = M3.getMem (X.at_ 120) →
        r' .x21 = M3.getMem (X.at_ 88) → EDone X r' M3 := fun r' h2 h23 h8 h21 =>
      ⟨hB' r' h2 h23, hv0, h8.trans (s120.trans hSB.2.2), h21.trans (s88.trans hSB.2.1)⟩
  · exact hDr.1 _ _ ⟨bS, bL, bF, bm ++ bp ++ bw,
      hD3 _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..),
      hH', ⟨⟨c, hC'⟩, hFB', hLB', hSB'⟩,
      (Tactic.rf_get_x26 ..).trans s26.symm, (Tactic.rf_get_x26 ..).trans_ne hc,
      (Tactic.rf_get_x9 ..).trans s304.symm⟩
  · have hEB := evec_eb hM
    rw [hc] at hEB
    obtain rfl := eb_zero hEB
    exact hDr.2.1 _ _ ⟨bS, bL, bF, bp, bw,
      hD3 _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..),
      by simpa using hH', ⟨esP, hP'⟩, ⟨esW, hW'⟩, hFB', hLB', hSB'⟩

/-- **Label 627, the first layer's `Err`**: stored, to 982 or 991. -/
theorem k627 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E627 X r M) : AtO p i Q ret X.top rest 1254 r M := by
  obtain ⟨bS, bL, bF, hB, hH, hFB, hLB, hSB, h10⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hra : X.res.toNat % 8 = 0 := hB.1.1.2.2.1.1
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, e16, w0, w8, w16, a8, a16⟩ := res_words G hra
  have hcode : M.code = X.m.code := hB.1.2.2.2.2.2
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 h10)
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1964, 1982] with [hL]
  all_goals
    obtain ⟨hB', hH', hv0, hf⟩ := G.res3 hB hH errTag (r .x9) (r .x25)
    obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
    have hg := hat.1
    have s208 := G.slot (lv := []) hf (o := 208) (by norm_num) G.resW
    have s120 := G.slot (lv := []) hf (o := 120) (by norm_num) G.resW
    have s88 := G.slot (lv := []) hf (o := 88) (by norm_num) G.resW
    have hFB' := G.firstB hg (fun c hc => by simp [hc]) hf hFB G.resW
    have hLB' := G.lanesB hg (fun c hc => by simp [hc]) hf hLB G.resW
    have hSB' := G.segB (lv := []) hf hSB G.resW
    generalize ((M.setMem (M.getMem (X.sp + 96#64)) errTag).setMem (M.getMem (X.sp + 96#64) + 8#64)
      (r .x9)).setMem (M.getMem (X.sp + 96#64) + 16#64) (r .x25) = M3 at *
    have hD3 : ∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → r' .x8 = M3.getMem (X.at_ 120) →
        r' .x21 = M3.getMem (X.at_ 88) → r' .x9 = allocA + 8#64 → D980 X r' M3 := fun r' h2 h23 h8 h21 h9 =>
      ⟨bS, bL, bF, ⟨hB' r' h2 h23, hv0, h8.trans (s120.trans hSB.2.2), h21.trans (s88.trans hSB.2.1)⟩, hH', hFB',
        hLB', hSB', h9⟩
  · exact k982 rfl F hDr.2.2 ⟨hD3 _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x9 ..), (Tactic.rf_get_x13 ..).trans s208.symm,
      (Tactic.rf_get_x13 ..).trans_ne hc⟩
  · exact k991 rfl F hDr.2.2 (d991_of (hD3 _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x9 ..)) (s208.trans hc))

/-- **Label 664, the first point to free** (at `0xa0`), then the segment's; the error stored. -/
def D664 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP, EBase X r M ∧ M.getMem X.res = errTag ∧ Heap X (bP ++ bS) (vkP X.ls) M ∧
    (∃ es, EVecAtH M (X.at_ 0xa0) es bP) ∧ SegB X M bS ∧ r .x9 = holesA

/-- **Label 664**: the first point's buffer read, to 1015 or 1023. -/
theorem k664 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D664 X r M) : AtO p i Q ret X.top rest 1328 r M := by
  obtain ⟨bS, bP, hB, hres, hH, ⟨es, hP⟩, hSB, h9⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hEB := evec_eb hP
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 h9)
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2030, 2046] with [hL]
  all_goals
    have hD : ∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → r' .x8 = M.getMem (X.at_ 120) →
        r' .x21 = M.getMem (X.at_ 88) → EDone X r' M := fun r' h2 h23 h8 h21 =>
      ⟨⟨⟨hB.1.1, h2, hB.1.2.2⟩, hB.2.1, hB.2.2.1, h23⟩, hres, h8.trans hSB.2.2, h21.trans hSB.2.1⟩
  · rw [show M.getMem (X.at_ 160) = 0#64 from hc] at hEB
    rw [eb_zero hEB] at hH
    exact hDr.2.2.2 _ _ ⟨bS, hD _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x21 ..), hH, hSB, Tactic.rf_get_x9 ..⟩
  · exact hDr.2.2.1 _ _ (e1015_of (hD _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x21 ..)) hH (Tactic.rf_get_x11 ..) (Tactic.rf_get_x13 ..) hEB hc hSB (Tactic.rf_get_x9 ..))

/-- **Label 654, `lanes` to free** (`x13` its capacity, `x27` its pointer), then the first point, the segment's. -/
def D654 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bP, EBase X r M ∧ M.getMem X.res = errTag ∧ Heap X (bL ++ bP ++ bS) (vkP X.ls) M ∧ LanesB X M bL ∧
    r .x27 = M.getMem (X.at_ 0xc0) ∧ r .x13 = M.getMem (X.at_ 0xb8) ∧ (∃ es, EVecAtH M (X.at_ 0xa0) es bP) ∧
    SegB X M bS ∧ r .x9 = holesA

/-- **Label 654**: `lanes` freed where it has a block, to 664. -/
theorem k654 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D654 X r M) : AtO p i Q ret X.top rest 1308 r M := by
  obtain ⟨bS, bL, bP, hB, hres, hH, ⟨esL, hLB⟩, h27, h13, ⟨esP, hP⟩, hSB, h9⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hB.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp; have hL := F.hL; have hae := G.hae
  have hEB := evec_eb hLB
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 (And.intro h9 (And.intro h27 h13)))
  by_cases h0 : M.getMem (X.at_ 0xb8) = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1328] with [hL]
    · exact k664 rfl F hDr ⟨bS, bP, hB.of_regs (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..), hres,
        by simpa using hH, ⟨esP, hP⟩, hSB, Tactic.rf_get_x9 ..⟩
    exact absurd h0 hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bP ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bP ++ bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bP ++ bS ++ X.live)) := AllocAtS.intro hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1328] with [hL] using [hgD]
  · exact absurd hc h0
  · exact hB.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hB.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hB', hres', hH', hf2⟩ := G.freeB hB hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  have hg := hret1_18.get.1
  have hP' := G.evec hg (fun c hc => by simp [hc]) hf2 (by norm_num) hP
  exact k664 rfl F hDr ⟨bS, bP, hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..), hres'.trans hres, hH',
    ⟨esP, hP'⟩, G.segB hf2 hSB, Tactic.rf_get_x9 ..⟩

/-- **Label 642, the weights to free** (at `0x70`, 1,600 of them), then `lanes` (its pointer in `x27`), the first
point, the segment's; the error stored. -/
def D642 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bP bW, EBase X r M ∧ M.getMem X.res = errTag ∧ Heap X (bW ++ bL ++ bP ++ bS) (vkP X.ls) M ∧
    BufH (M.getMem (X.at_ 0x70)) 25600 bW ∧ LanesB X M bL ∧ r .x27 = M.getMem (X.at_ 0xc0) ∧
    (∃ es, EVecAtH M (X.at_ 0xa0) es bP) ∧ SegB X M bS

/-- **Label 642**: the weights freed, to 654. -/
theorem k642 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D642 X r M) : AtO p i Q ret X.top rest 1284 r M := by
  obtain ⟨bS, bL, bP, bW, hB, hres, hH, hbw, hLB, h27, hP, hSB⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hB.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp; have hL := F.hL; have hae := G.hae
  rcases hbw with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
  · omega
  have hH : Heap X (blk :: (bL ++ bP ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bL ++ bP ++ bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bL ++ bP ++ bS ++ X.live)) := AllocAtS.intro hat
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 h27)
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1308] with [hL] using [hgD]
  · exact hB.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · rw [hbsz]; rfl
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hB.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hB', hres', hH', hf2⟩ := G.freeB hB hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  have hg := hret1_18.get.1
  obtain ⟨esL, hLB'⟩ := G.lanesB hg (fun c hc => by simp [hc]) hf2 hLB
  have e13 : MachineState.getMem m1 (X.sp + 184#64) =
      (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem (X.at_ 184) := by
    rw [G.slot hf2 (by norm_num)]; exact hret1_14 _ (G.notW_at (by norm_num))
  obtain ⟨esP, hP⟩ := hP
  exact k654 rfl F hDr ⟨bS, bL, bP, hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..), hres'.trans hres, hH',
    ⟨esL, hLB'⟩, (Tactic.rf_get_x27 ..).trans (G.slot hf2 (by norm_num)).symm, (Tactic.rf_get_x13 ..).trans e13,
    ⟨esP, G.evec hg (fun c hc => by simp [hc]) hf2 (by norm_num) hP⟩, G.segB hf2 hSB, Tactic.rf_get_x9 ..⟩

/-- **Label 637, `committed`'s `next_scalar` ran out**: the error stored, to 642. -/
theorem k637 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hDr : DropsAt X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E637 X r M) : AtO p i Q ret X.top rest 1274 r M := by
  obtain ⟨bS, bL, bP, bW, hB, hH, hbw, hLB, h27, ⟨esP, hP⟩, hSB⟩ := h
  have G := Geo.of he F hB.1.1
  subst he
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hp := F.hp; have hL := F.hL
  have hra : X.res.toNat % 8 = 0 := hB.1.1.2.2.1.1
  have e0 : M.getMem (X.sp + 96#64) = X.res := hB.2.2.1
  obtain ⟨e8, e16, w0, w8, w16, a8, a16⟩ := res_words G hra
  have hcode : M.code = X.m.code := hB.1.2.2.2.2.2
  have hR := And.intro hB.1.2.1 (And.intro hB.2.2.2 h27)
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1284] with [hL]
  obtain ⟨hB', hH', hv0, hf⟩ := G.res2 hB hH 18446744073709551615#64 2#64
  obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
  have hg := hat.1
  have hLB' := G.lanesB hg (fun c hc => by simp [hc]) hf hLB G.resW
  have hP' := G.evec hg (fun c hc => by simp [hc]) hf (by norm_num) hP G.resW
  have s112 := G.slot (lv := []) hf (o := 112) (by norm_num) G.resW
  have s192 := G.slot (lv := []) hf (o := 192) (by norm_num) G.resW
  have hSB' := G.segB (lv := []) hf hSB G.resW
  generalize (M.setMem (M.getMem (X.sp + 96#64)) 18446744073709551615#64).setMem (M.getMem (X.sp + 96#64) + 8#64)
    2#64 = M2 at *
  exact k642 rfl F hDr ⟨bS, bL, bP, bW, hB' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..), hv0, hH',
    by rw [s112]; exact hbw, hLB', (Tactic.rf_get_x27 ..).trans s192.symm, ⟨esP, hP'⟩, hSB'⟩

/-- **L1**: the layers' and `committed`'s `Err`s. -/
theorem errl_proof : ErrLGoal env p i L n need := fun _ _ _ _ he F _ hDr =>
  ⟨fun _ _ h => k627 he F hDr h, fun _ _ h => k637 he F hDr h, fun _ _ h => k670 he F hDr h⟩

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.errl_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.errl_proof
