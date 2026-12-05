/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR2

  **Part B32 of `verify_bus_balance`, its second run** (wave B2), labels 2830 to 2840: from `P1`, the tables'
  iterator stored (`Q1` at 2837), then the tables' selectors (`SelectorsC`) into `sp + 0x4f0`; to `P2` at 2841.

  ## Main results

  * `Vx.b32_r2a`: from `P1` to `Q1`
  * `Vx.b32_r2b`: from `Q1` to `P2`
  * `Vx.b32_r2`: both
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

/-- The frame words labels 2830 to 2836 write. -/
def Wq1 (c : Nat) : Prop := c = 0x520 ∨ c = 0x528 ∨ c = 0x530

instance : DecidablePred Wq1 := fun _ => by unfold Wq1; infer_instance

/-- **`Q1` from `P1`** across the stores of the tables' iterator. -/
theorem Vx.q1_mk (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E}
    (h : P1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel)
    {M' : MachineState} (hf : FrameW (FSb R0 Wq1) m M') {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) (r8 : regs' .x8 = regs .x8) (r9 : regs' .x9 = regs .x9)
    (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19)
    (i0 : M'.getMem (spOf R0 + 0x520#64) = mC.getMem (layA R0 k + 32#64))
    (i1 : M'.getMem (spOf R0 + 0x528#64) = mC.getMem (layA R0 k + 32#64) + mC.getMem (layA R0 k + 40#64) <<< 4)
    (i2 : M'.getMem (spOf R0 + 0x530#64) = spOf R0 + 0x2d8#64) :
    Q1 env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel := by
  have G := h.g
  have sb := G.sub
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := G.heap.budget
  have ag := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) (hf.mono fun x hx => .inr hx)
  refine ⟨Vx.gs_store V G (hf.mono fun x ⟨c, hc, h1, h2⟩ => ⟨c, .inr (by unfold Wq1 at hc; omega), h1, h2⟩)
    r2 r24 r26 r27, ?_, ?_, ⟨i0, i1, i2⟩, ?_⟩
  · obtain ⟨f1, f2, f3⟩ := h.fsel
    refine ⟨f1, evec_keep f2 (ag.hk (by decide) (by decide)) (ag.blk sb.2.2.1), ?_⟩
    rw [← f3]; exact ag.word (c := 0x4d8) (by decide) (by decide)
  · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := h.words
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← w1]; exact ag.word (c := 0x170) (by decide) (by decide)
    · rw [← w2]; exact ag.word (c := 0x120) (by decide) (by decide)
    · rw [← w3]; exact ag.word (c := 0x4c8) (by decide) (by decide)
    · rw [← w4]; exact ag.word (c := 0x4d0) (by decide) (by decide)
    · rw [← w5]; exact ag.word (c := 0xe0) (by decide) (by decide)
    · rw [← w6]; exact ag.word (c := 0x168) (by decide) (by decide)
  · obtain ⟨-, g8, g9, g21, g19, -⟩ := h.rg
    exact ⟨r8.trans g8, r9.trans g9, r21.trans g21, r19.trans g19⟩

set_option rv_sym.heap true in
/-- **Labels 2830 to 2836**: the tables' iterator stored; to `Q1` at 2837. -/
theorem Vx.b32_r2a (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E}
    (h : P1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel)
    (hk : ∀ regs' m', Q1 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts
      liveC regsC mC fb fsel → Run p i Q ret top rest m0 5674 regs' m') :
    Run p i Q ret top rest m0 5660 regs m := by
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
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := G.heap.budget
  have nw : ∀ c, c < 0x4c8 → c ∉ wr32L → ¬ Wr32 c := fun c h1 h2 hw => by
    rcases hw with hw | hw
    · exact h2 hw
    · omega
  have e40 : layA R0 k + 40#64 = spOf R0 + BitVec.ofNat 64 (0x218 + 56 * k + 40) := ofNat_add2 _ _ _
  have e32 : layA R0 k + 32#64 = spOf R0 + BitVec.ofNat 64 (0x218 + 56 * k + 32) := ofNat_add2 _ _ _
  have w40 : m.getMem (layA R0 k + 40#64) = mC.getMem (layA R0 k + 40#64) := by
    rw [e40]
    exact G.word (by omega) (nw _ (by omega) (by simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega))
  have w32 : m.getMem (layA R0 k + 32#64) = mC.getMem (layA R0 k + 32#64) := by
    rw [e32]
    exact G.word (by omega) (nw _ (by omega) (by simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega))
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x18 = layA R0 k := ⟨G.fr.sp.trans V.sp_eq, h.rg.1⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5674] with [hL] using []
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  · rw [e40]; exact Vx.blk_win V (by omega)
  · rw [e40]; exact Vx.blk_al V (by omega) (by omega)
  · rw [e32]; exact Vx.blk_win V (by omega)
  · rw [e32]; exact Vx.blk_al V (by omega) (by omega)
  refine hk _ _ (Vx.q1_mk V h ?_ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..)
    ?_ ?_ ?_) (by simpa only [MachineState.code_setMem] using hcd)
  · iterate 3 refine FrameW.setMem ?_ (Vx.blk_fsw V (by decide) (by decide))
    exact FrameW.refl _ _
  all_goals simp (disch := decide) only [blk_gs_ne, MachineState.getMem_setMem_eq, w32, w40,
    h.rg.2.2.2.2.2]
/-- **Side `k`'s tables' placements**: one a block. -/
theorem tabOf_len (l : Model.LayoutRust) (V : Bcv) (fp0 fp1 : List E) (k : Nat) :
    (tabOf l V fp0 fp1 k).length = (sideBlocks l k).length := by
  rw [tabOf, sideArgs_layout]
  simp [Model.busLayoutRust, Model.stackOffsetsRust_length]

/-- The frame words the tables' selectors call writes. -/
def Wp2 (c : Nat) : Prop := 0x4f0 ≤ c ∧ c < 0x508

set_option maxHeartbeats 790000 in -- one executor run: the tables' selectors call
set_option rv_sym.heap true in
/-- **Labels 2837 to 2840**: the tables' selectors into `sp + 0x4f0`; to `P2` at 2841. -/
theorem Vx.b32_r2b (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hSel : SelectorsC env p L.asSpecFromIterNestedEMapH0a73a2e7_FromIter.idx nS) (hnS : 0x5d0 + nS ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E}
    (h : Q1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel)
    (hk : ∀ live' regs' m' tb' tsel, P2 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb
      fp0 fp1 k fs ts liveC regsC mC fb fsel tb' tsel → Run p i Q ret top rest m0 5682 regs' m') :
    Run p i Q ret top rest m0 5674 regs m := by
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
  -- the tables' placements and the point, in `m`
  obtain ⟨bs', hbs', bf, btb, rfl, -, htb, -, -, -, -⟩ := lay_side (Vx.gs_layouts V G) hk3
  rw [show (BitVec.ofNat 64 GenF.Layouts.BusLayout.tables) = 24#64 from rfl,
    ← sideArgs_layout l B.mid.w B.mid.b fp0 fp1 k] at htb
  have hbt : ∀ b ∈ btb, b ∈ live := fun b hb =>
    sb.1 b (sb.2.1 b (by simp [sideOwn, bpOwn, clOwn, hbs' b (List.mem_append_right _ hb)]))
  replace htb : PVecAtH GenF.Layouts.Placement.byteSize PlacementAtH m (layA R0 k + 24#64) (tabOf l B fp0 fp1 k)
    btb := htb
  obtain ⟨hlen, hovf, hne, hel⟩ := pvec_blk hA V.hae htb hbt (by decide) (sp := spOf R0)
  have e8 : layA R0 k + 24#64 + 8#64 = layA R0 k + 32#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : layA R0 k + 24#64 + 16#64 = layA R0 k + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [e8] at hovf hne hel
  rw [e16] at hlen
  have nw : ∀ c, c < 0x4c8 → c ∉ wr32L → ¬ Wr32 c := fun c h1 h2 hw => by
    rcases hw with hw | hw
    · exact h2 hw
    · omega
  have hw32 : m.getMem (layA R0 k + 32#64) = mC.getMem (layA R0 k + 32#64) := by
    rw [show layA R0 k + 32#64 = spOf R0 + BitVec.ofNat 64 (0x218 + 56 * k + 32) from ofNat_add2 _ _ _]
    exact G.word (by omega) (nw _ (by omega) (by simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega))
  have hw40 : m.getMem (layA R0 k + 40#64) = mC.getMem (layA R0 k + 40#64) := by
    rw [show layA R0 k + 40#64 = spOf R0 + BitVec.ofNat 64 (0x218 + 56 * k + 40) from ofNat_add2 _ _ _]
    exact G.word (by omega) (nw _ (by omega) (by simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega))
  have hI0 : m.getMem (spOf R0 + 1312#64) = m.getMem (layA R0 k + 32#64) := h.iter.1.trans hw32.symm
  have hI1 : m.getMem (spOf R0 + 1320#64) = m.getMem (layA R0 k + 32#64) +
      BitVec.ofNat 64 (tabOf l B fp0 fp1 k).length <<< 4 := by
    rw [h.iter.2.1, ← hw32, ← hw40, hlen]
  have hI2 : m.getMem (spOf R0 + 1328#64) = spOf R0 + 0x2d8#64 := h.iter.2.2
  have e1328 : spOf R0 + 1312#64 + 16#64 = spOf R0 + 1328#64 := by rw [BitVec.add_assoc]; rfl
  have hRest := (G.h.rest.keep (G.h.heap.budget.choose_spec.1.choose_spec.1)
    (by rw [(chkd_lens hmod.1).1]) (by rw [(chkd_lens hmod.1).2.1]) G.agr
    (fun c hc => nw c (by simp [restOffs] at hc; omega) (by simp [restOffs, wr32L] at hc ⊢; omega))
    (fun b hb => sb.2.1 b (restOwn_sub b hb))).1
  have hpt := esl_evec hA V.hae hRest.kept.point.1 (fun b hb => sb.1 b (sb.2.1 b (by
    simp [sideOwn, bpOwn, clOwn, hb]))) (sp := spOf R0)
  have hIB : (m.getMem (layA R0 k + 32#64) + BitVec.ofNat 64 (tabOf l B fp0 fp1 k).length <<< 4).toNat =
      (m.getMem (layA R0 k + 32#64)).toNat + 16 * (tabOf l B fp0 fp1 k).length :=
    shl4 (by simpa [GenF.Layouts.Placement.byteSize] using hovf)
  have hR : regs .x2 = top + 18446744073709550128#64 := G.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5682] with [hL, hnS] using [hSel (tabOf l B fp0 fp1 k) B.mid.pt live [] τ]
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
  · exact fun pl hpl => Vx.sel_vars V hmod.1 _ _ _ _ k pl (List.mem_append_right _ hpl)
  · exact ⟨g, hA, by simp, hτg⟩
  · intro fr st r' m' hS hacc
    refine V.hstop fr st r' m' ⟨hS.1, .inl (stop_room hS.2 hτ ?_)⟩ hacc
    have e1320 : spOf R0 + 1312#64 + 8#64 = spOf R0 + 1320#64 := by rw [BitVec.add_assoc]; rfl
    simp only [selectorsP, iterBytes, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11, e1320, hI0, hI1]
    rw [hIB, Nat.add_sub_cancel_left, tabOf_len, fwOf_len, (chkd_lens hmod.1).2.2.1]
    have := sel_peak2 l bc hk3
    split_ifs at this ⊢ <;> omega
  · have hspL : env.stackLimit.toNat ≤ (spOf R0).toNat := by omega
    obtain ⟨g1, lv1, hA1, hPR1, tsel, hmap, b0, rfl, -, hev, hcap⟩ := hret1_16
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at hev hcap
    have e1320 : spOf R0 + 1312#64 + 8#64 = spOf R0 + 1320#64 := by rw [BitVec.add_assoc]; rfl
    have hD : selectorsD (updReg (Tactic.rf (regs .x0) L.s103.hi (spOf R0) (regs .x3) (regs .x4) (regs .x5)
        (regs .x6) (regs .x7) (regs .x8) (regs .x9) (spOf R0 + 1264#64) (spOf R0 + 1312#64) (regs .x12) (regs .x13)
        (regs .x14) (regs .x15) (regs .x16) (regs .x17) (regs .x18) (regs .x19) (regs .x20) (regs .x21) (regs .x22)
        (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31))
        .x1 (L.base + 11364#64)) m = allocP (16 * (tabOf l B fp0 fp1 k).length) := by
      simp only [selectorsD, iterBytes, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11, e1320, hI0, hI1,
        hIB, Nat.add_sub_cancel_left]
    have H := HeapAt.call G.heap ⟨g, hA, by simp, hτg⟩ hτ hA1 hPR1 rfl
    rw [hD, List.append_assoc, Nat.add_assoc] at H
    have hf : FrameW (fun x => StepW env live (spOf R0) x ∨ FSb R0 Wp2 x) m m1 := fun a ha => hret1_14 a fun hw => by
      refine ha ?_
      rcases heapW_split hw with h' | ⟨h1, h2⟩
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
        exact .inl h'
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 1264) (by decide)]
          at h1 h2
        exact .inr ⟨a.toNat - (spOf R0).toNat, ⟨by omega, by omega⟩, by omega, by omega⟩
    have ag := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) hf
    refine hk _ _ m1 b0 tsel ⟨Vx.gs_run V G hA sb.1 sb.2.2.2 (fun c hc => .inr (by unfold Wp2 at hc; omega)) hf H
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..), ?_,
      ⟨hmap, hev, by simpa [GenF.Layouts.Vec.cap] using hcap⟩, ?_, ?_⟩ (by rw [hret1_17]; exact hcd)
    · obtain ⟨f1, f2, f3⟩ := h.fsel
      refine ⟨f1, evec_keep f2 (ag.hk (by decide) (by unfold Wp2; decide)) (ag.blk sb.2.2.1), ?_⟩
      rw [← f3]; exact ag.word (c := 0x4d8) (by decide) (by unfold Wp2; decide)
    · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := h.words
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← w1]; exact ag.word (c := 0x170) (by decide) (by unfold Wp2; decide)
      · rw [← w2]; exact ag.word (c := 0x120) (by decide) (by unfold Wp2; decide)
      · rw [← w3]; exact ag.word (c := 0x4c8) (by decide) (by unfold Wp2; decide)
      · rw [← w4]; exact ag.word (c := 0x4d0) (by decide) (by unfold Wp2; decide)
      · rw [← w5]; exact ag.word (c := 0xe0) (by decide) (by unfold Wp2; decide)
      · rw [← w6]; exact ag.word (c := 0x168) (by decide) (by unfold Wp2; decide)
    · simp only [Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x21, Tactic.rf_get_x19]
      exact h.rg

/-- **Labels 2830 to 2840**: from `P1` to `P2` at 2841. -/
theorem Vx.b32_r2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hSel : SelectorsC env p L.asSpecFromIterNestedEMapH0a73a2e7_FromIter.idx nS) (hnS : 0x5d0 + nS ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E}
    (h : P1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel)
    (hk : ∀ live' regs' m' tb' tsel, P2 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb
      fp0 fp1 k fs ts liveC regsC mC fb fsel tb' tsel → Run p i Q ret top rest m0 5682 regs' m') :
    Run p i Q ret top rest m0 5660 regs m :=
  Vx.b32_r2a V h fun _ _ hq => Vx.b32_r2b V hSel hnS hq hk

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b32_r2' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b32_r2

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
