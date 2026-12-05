/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR1

  **Part B32 of `verify_bus_balance`, its first run** (wave B2), labels 2797 to 2829: from `SInv k`, side `k`'s record
  read into the frame and registers (`Q0` at 2826, one path a side, its addresses literal), then the framework's
  selectors (`SelectorsC`) into `sp + 0x4d8`; to `P1` at 2830.

  ## Main results

  * `Vx.b32_r1a`: from `SInv k` to `Q0`
  * `Vx.b32_r1b`: from `Q0` to `P1`
  * `Vx.b32_r1`: both
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSel

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.Selectors

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

set_option maxHeartbeats 490000 in -- one executor run: the record read, its words copied, the iterator built
set_option rv_sym.heap true in
/-- **Labels 2797 to 2825**: side `k`'s record read, its words copied to the frame, the framework's iterator built;
to `Q0` at 2826. -/
theorem Vx.b32_r1a (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E}
    (h : SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts)
    (hk : ∀ regs' m', Q0 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts
      live regs m → Run p i Q ret top rest m0 5652 regs' m') :
    Run p i Q ret top rest m0 5594 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hk3 := h.model.2
  have hrlay := (h.records.2.2 0 (by rw [h.records.2.1]; omega)).2.2.2.2.1
  simp only [Nat.add_zero] at hrlay
  have e18 : m.getMem (top + BitVec.ofNat 64 (2 ^ 64 - 0x5d0 + (0x3d0 + 80 * k + 40))) =
      top + BitVec.ofNat 64 (2 ^ 64 - 0x5d0 + (0x218 + 56 * k)) := by
    rw [ofNat_add2, Vx.blk_e V, Vx.blk_e V] at hrlay
    exact hrlay
  have G := gs_init h
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with hkv | hkv | hkv
  all_goals
    have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x24 = BitVec.ofNat 64 k :=
      ⟨h.fr.sp.trans V.sp_eq, h.side⟩
    rw [hkv] at hR e18
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at e18 hR
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [5620] with [hL] using []
    rw [e18]
    rv_symTH hp stop [5652] with [hL] using []
    subst hP hkv
    simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero]
    refine hk _ _ ⟨Vx.gs_store V G ?_ (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x24 ..).trans h.side.symm)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..), ?_, ?_, ?_⟩ (by simpa only [MachineState.code_setMem] using hcd)
    · iterate 9 refine FrameW.setMem ?_ (Vx.blk_fs V (by decide) (by decide))
      exact FrameW.refl _ _
    all_goals simp (disch := decide) only [blk_gs_ne, MachineState.getMem_setMem_eq, recA, layA, ofNat_add2,
      Nat.reduceMul, Nat.reduceAdd, Tactic.rf_get_x18, Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x21,
      Tactic.rf_get_x19, Tactic.rf_get_x20, and_self]

set_option maxHeartbeats 720000 in -- one executor run: the framework's selectors call
set_option rv_sym.heap true in
/-- **Labels 2826 to 2829**: the framework's selectors into `sp + 0x4d8`; to `P1` at 2830. -/
theorem Vx.b32_r1b (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hSel : SelectorsC env p L.asSpecFromIterNestedEMapH0a73a2e7_FromIter.idx nS) (hnS : 0x5d0 + nS ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState}
    (h : Q0 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC)
    (hk : ∀ live' regs' m' fb fsel, P1 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb
      fp0 fp1 k fs ts liveC regsC mC fb fsel → Run p i Q ret top rest m0 5660 regs' m') :
    Run p i Q ret top rest m0 5652 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have G := h.g
  have sb := G.sub
  have hk3 := G.h.model.2
  have hmod := G.h.model.1
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := G.heap.budget
  -- the framework's placements and the point, in `m`
  obtain ⟨bs', hbs', bf, btb, rfl, hfw, -, -, -, -, -⟩ := lay_side (Vx.gs_layouts V G) hk3
  rw [show (BitVec.ofNat 64 GenF.Layouts.BusLayout.framework) = 0#64 from rfl, BitVec.add_zero,
    ← sideArgs_layout l B.mid.w B.mid.b fp0 fp1 k] at hfw
  have hbf : ∀ b ∈ bf, b ∈ live := fun b hb =>
    sb.1 b (sb.2.1 b (by simp [sideOwn, bpOwn, clOwn, hbs' b (List.mem_append_left _ hb)]))
  replace hfw : PVecAtH GenF.Layouts.Placement.byteSize PlacementAtH m (layA R0 k) (fwOf l B fp0 fp1 k) bf := hfw
  obtain ⟨hlen, hovf, hne, hel⟩ := pvec_blk hA V.hae hfw hbf (by decide) (sp := spOf R0)
  have nw : ∀ c, c < 0x4c8 → c ∉ wr32L → ¬ Wr32 c := fun c h1 h2 hw => by
    rcases hw with hw | hw
    · exact h2 hw
    · omega
  have hw8 : m.getMem (layA R0 k + 8#64) = mC.getMem (layA R0 k + 8#64) := by
    rw [show layA R0 k + 8#64 = spOf R0 + BitVec.ofNat 64 (0x218 + 56 * k + 8) from ofNat_add2 _ _ _]
    exact G.word (by omega) (nw _ (by omega) (by simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega))
  have hw16 : m.getMem (layA R0 k + 16#64) = mC.getMem (layA R0 k + 16#64) := by
    rw [show layA R0 k + 16#64 = spOf R0 + BitVec.ofNat 64 (0x218 + 56 * k + 16) from ofNat_add2 _ _ _]
    exact G.word (by omega) (nw _ (by omega) (by simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega))
  have hI0 : m.getMem (spOf R0 + 1312#64) = m.getMem (layA R0 k + 8#64) := h.iter.1.trans hw8.symm
  have hI1 : m.getMem (spOf R0 + 1320#64) = m.getMem (layA R0 k + 8#64) +
      BitVec.ofNat 64 (fwOf l B fp0 fp1 k).length <<< 4 := by
    rw [h.iter.2.1, ← hw8, ← hw16, hlen]
  have hI2 : m.getMem (spOf R0 + 1328#64) = spOf R0 + 0x2d8#64 := h.iter.2.2
  have e1328 : spOf R0 + 1312#64 + 16#64 = spOf R0 + 1328#64 := by rw [BitVec.add_assoc]; rfl
  have hRest := (G.h.rest.keep (G.h.heap.budget.choose_spec.1.choose_spec.1)
    (by rw [(chkd_lens hmod.1).1]) (by rw [(chkd_lens hmod.1).2.1]) G.agr
    (fun c hc => nw c (by simp [restOffs] at hc; omega) (by simp [restOffs, wr32L] at hc ⊢; omega))
    (fun b hb => sb.2.1 b (restOwn_sub b hb))).1
  have hpt := esl_evec hA V.hae hRest.kept.point.1 (fun b hb => sb.1 b (sb.2.1 b (by
    simp [sideOwn, bpOwn, clOwn, hb]))) (sp := spOf R0)
  have hIB : (m.getMem (layA R0 k + 8#64) + BitVec.ofNat 64 (fwOf l B fp0 fp1 k).length <<< 4).toNat =
      (m.getMem (layA R0 k + 8#64)).toNat + 16 * (fwOf l B fp0 fp1 k).length :=
    shl4 (by simpa [GenF.Layouts.Placement.byteSize] using hovf)
  have hR : regs .x2 = top + 18446744073709550128#64 := G.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5660] with [hL, hnS] using [hSel (fwOf l B fp0 fp1 k) B.mid.pt live [] τ]
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero,
    Tactic.rf_get_x2, Tactic.rf_get_x11, updReg_apply, reduceCtorEq, ite_false] at *
  all_goals try simp only [e1328, hI0, hI1, hI2]
  · have := V.stk; omega
  · exact V.static G.fr.frame
  · rw [hIB]
  · exact hne
  · exact hel
  · rw [V.frame_toNat (by decide)]; omega
  · exact .inl ⟨by rw [V.frame_toNat (by decide)]; omega, by
      rw [V.frame_toNat (by decide)]; simp only [GenF.Layouts.Vec.byteSize]; omega⟩
  all_goals try simp only [GenF.Layouts.Vec.len, GenF.Layouts.Vec.ptr]
  · exact hpt.1.1
  · exact hpt.1.2.1.1
  · exact hpt.1.2.1.2
  · exact hpt.1.2.2
  · exact hpt.2
  · exact fun pl hpl => Vx.sel_vars V hmod.1 _ _ _ _ k pl (List.mem_append_left _ hpl)
  · exact ⟨g, hA, by simp, hτg⟩
  · intro fr st r' m' hS hacc
    refine V.hstop fr st r' m' ⟨hS.1, .inl (stop_room hS.2 hτ ?_)⟩ hacc
    have e1320 : spOf R0 + 1312#64 + 8#64 = spOf R0 + 1320#64 := by rw [BitVec.add_assoc]; rfl
    simp only [selectorsP, iterBytes, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11, e1320, hI0, hI1]
    rw [hIB, Nat.add_sub_cancel_left, fwOf_len, (chkd_lens hmod.1).2.2.1]
    have := sel_peak1 l bc hk3
    split_ifs at this ⊢ <;> omega
  · have hspL : env.stackLimit.toNat ≤ (spOf R0).toNat := by omega
    obtain ⟨g1, lv1, hA1, hPR1, fsel, hmap, b0, rfl, -, hev, hcap⟩ := hret1_16
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at hev hcap
    have e1320 : spOf R0 + 1312#64 + 8#64 = spOf R0 + 1320#64 := by rw [BitVec.add_assoc]; rfl
    have hD : selectorsD (updReg (Tactic.rf (regs .x0) L.s102.hi (spOf R0) (regs .x3) (regs .x4) (regs .x5)
        (regs .x6) (regs .x7) (regs .x8) (regs .x9) (spOf R0 + 1240#64) (spOf R0 + 1312#64) (regs .x12) (regs .x13)
        (regs .x14) (regs .x15) (regs .x16) (regs .x17) (regs .x18) (regs .x19) (regs .x20) (regs .x21) (regs .x22)
        (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31))
        .x1 (L.base + 11320#64)) m = allocP (16 * (fwOf l B fp0 fp1 k).length) := by
      simp only [selectorsD, iterBytes, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11, e1320, hI0, hI1,
        hIB, Nat.add_sub_cancel_left]
    have H := HeapAt.call G.heap ⟨g, hA, by simp, hτg⟩ hτ hA1 hPR1 rfl
    rw [hD, List.append_nil, Nat.add_zero] at H
    have hf : FrameW (fun x => StepW env live (spOf R0) x ∨ FSb R0 Wr32 x) m m1 := fun a ha => hret1_14 a fun hw => by
      refine ha ?_
      rcases heapW_split hw with h' | ⟨h1, h2⟩
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
        exact .inl h'
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 1240) (by decide)]
          at h1 h2
        exact .inr ⟨a.toNat - (spOf R0).toNat, .inr (by omega), by omega, by omega⟩
    have k01 : ∀ c, c < 0x5d0 → (c + 8 ≤ 0x4d8 ∨ 0x4f0 ≤ c) → m1.getMem (spOf R0 + BitVec.ofNat 64 c) =
        m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' => hret1_14 _ fun hw => by
      have e := V.frame_toNat (c := c) hc
      rcases heapW_split hw with h' | ⟨h1, h2⟩
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
        exact notStep_frame hspL (Nat.le_refl _) (by omega) h'
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 1240) (by decide)]
          at h1 h2
        omega
    refine hk _ _ m1 b0 fsel ⟨Vx.gs_run V G hA sb.1 sb.2.2.2 (fun _ h => h) hf H (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..), ⟨hmap, hev, by
        simpa [GenF.Layouts.Vec.cap] using hcap⟩, ?_, ?_⟩ (by rw [hret1_17]; exact hcd)
    · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := h.words
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [k01 0x170 (by decide) (by decide)]; exact w1
      · rw [k01 0x120 (by decide) (by decide)]; exact w2
      · rw [k01 0x4c8 (by decide) (by decide)]; exact w3
      · rw [k01 0x4d0 (by decide) (by decide)]; exact w4
      · rw [k01 0xe0 (by decide) (by decide)]; exact w5
      · rw [k01 0x168 (by decide) (by decide)]; exact w6
    · simp only [Tactic.rf_get_x18, Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x21, Tactic.rf_get_x19,
        Tactic.rf_get_x20]
      exact h.rg

/-- **Labels 2797 to 2829**: from `SInv k` to `P1` at 2830. -/
theorem Vx.b32_r1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hSel : SelectorsC env p L.asSpecFromIterNestedEMapH0a73a2e7_FromIter.idx nS) (hnS : 0x5d0 + nS ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E}
    (h : SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts)
    (hk : ∀ live' regs' m' fb fsel, P1 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb
      fp0 fp1 k fs ts live regs m fb fsel → Run p i Q ret top rest m0 5660 regs' m') :
    Run p i Q ret top rest m0 5594 regs m :=
  Vx.b32_r1a V h fun _ _ hq => Vx.b32_r1b V hSel hnS hq hk

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b32_r1' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b32_r1

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
