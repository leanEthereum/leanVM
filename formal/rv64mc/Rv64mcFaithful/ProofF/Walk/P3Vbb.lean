/-
  Rv64mcFaithful.ProofF.Walk.P3Vbb

  **P3's bus balance** (labels 273 to 284, 340 to 345): from `S273`, `verify_bus_balance` (277); its `Err` forwarded
  into the slot (to `E477`); else the point's length, `table_rows`' pointer and `ALLOC + 8` stored in the frame, to
  `S285`.

  ## Main results

  * `segVbb`
-/

import Rv64mcFaithful.ProofF.Walk.P3VbbL

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Walk.Cut (E477 Bk)
open Rv64mc.ProofF.Layout.Tables (getMem_sl_ne)

variable {V : Ent} {L : Link} {need : Nat}

set_option maxHeartbeats 900000 in -- one executor run over `verify_bus_balance`'s call, then the post's two Model cases
set_option rv_sym.heap true in
/-- **Labels 273 to 284, 340 to 345**: from `S273`, `verify_bus_balance`, to `E477` (its `Err`) or `S285`. -/
theorem segVbb (hO : Ok V L need) (hK : ∀ v k lv r M, S285 V v k lv r M → At V 570 r M) (hE : KE477 V)
    (v : Cut.V) (k : Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) (hS : S273 V v k lv r M) :
    At V 546 r M := by
  obtain ⟨hfr, hrun, hcm, hro, hn2F, h23, ⟨h25, h20⟩, hann, hrows, h90, hwords, htr, hlay, hroot, hhv, hhc, h19,
    h22, hoodW, hheap⟩ := hS
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nB, hvb, hnB⟩ := hO.callees.vbb
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hst : V.env.Static M := hfr.static
  have hpre := hO.fx.pre
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have htA : TranscriptAtH V.env M (V.sp + 248#64) v.t3 V.pbs := etA ▸ htr.at_
  have hq : M.getMem (V.sp + 576#64) = V.R0 .x13 := by
    have := htr.proof; rw [etA] at this; unfold proofAddr at this; rwa [addK_addK] at this
  obtain ⟨τ, hτ, hbud⟩ := hheap.budget
  have hroom : τ + vbbP v.l V.bc ≤ V.τ + walkP V.bc V.pi V.pf := by
    have h5 := Cut.RunA.walkCosts_get5 hrun
    have := Cut.budget_call hbud hheap.charged (Cut.walkCosts_lt_length h5)
    rwa [Cut.walkCosts_getElem h5] at this
  have hblk : ∀ b ∈ V.bbs ++ V.pbs, b ∈ V.live ∧ InHeapB V.env b := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hq13 := hpre.2.2.2.2.2.1
  have hq11 := hpre.2.2.2.1
  have hq10 := hpre.2.2.1
  have hlen := hpre.2.2.2.2.2.2.2.2.2.2.1
  clear hpre htr
  rw [hO.fx.r0sp] at hq13 hq11 hq10
  unfold OnCallerStack at hq13 hq11 hq10
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Bytecode.byteSize, GenF.Layouts.ResultSummary.byteSize]
    at hq13 hq11 hq10
  have hal16 : V.sp.toNat % 16 = 0 := by have := hO.fx.ctx.al; omega
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hly := V.env.layout
  have hlv : ∀ b ∈ V.bbs ++ V.pbs, b ∈ lv := fun b hb =>
    hheap.perm.symm.subset (List.mem_append_right _ (hblk b hb).1)
  have hab : ∀ b ∈ V.bbs ++ V.pbs, (BitVec.ofNat 64 b.addr).toNat + b.size ≤ V.env.alloc.top := fun b hb => by
    have := (hblk b hb).2; unfold InHeapB at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hLm : ∀ b ∈ k.bL, b ∈ lv ∧ InHeapB V.env b := fun b hb =>
    ⟨hheap.perm.symm.subset (List.mem_append_left _ (by simp [hb])), (hheap.fresh b (by simp [hb])).2⟩
  have hLA : LayoutAtH M (V.sp + 1264#64) v.l (V.R0 .x11) k.bL := by
    have := hlay; unfold Cut.LayAt at this; rwa [hO.sl_eq] at this
  obtain ⟨-, -, -, -, -, l1, l2, l3, l4, l5, l6, lrest⟩ := hLA
  have hbw : M.getMem (V.sp + 1408#64) = V.R0 .x11 := by
    simp only [GenF.Layouts.Layout.bytecode, addK_addK, Nat.reduceAdd] at l3; exact l3
  have hdep := Obligations.vbbPre _ _ _ _ hrows.1 hrun.built
  have e1264 := hO.sl_toNat (o := 1264) (by decide)
  have hbc := hfr.bytecode
  -- hidden from the executor's `omega`, which would split on the entry's apartness facts inside them
  have stash : True → Ok V L need ∧ Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M :=
    fun _ => ⟨hO, hfr⟩
  clear hfr hO
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h23 h19)
  rv_introT hR
  rv_symTH hp stop [570, 954] with [hL, hnB] using [hvb v.l V.bc v.t3 V.pbs k.bL V.bbs lv [] τ]
  · exact fun b hb => hlv b (List.mem_append_right _ hb)
  · rw [hq]; simp only [GenF.Layouts.Proof.byteSize]
    refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · exact fun b hb => .inl (by have := hab b (List.mem_append_right _ hb); rw [e248]; omega)
  · exact .inr (.inl ⟨.inr (by rw [e248]; omega), .inr (by rw [e248]; omega)⟩)
  · rw [hq]; exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
  · exact .inr (.inl ⟨.inr (by rw [e1048]; omega), .inr (by rw [e1048]; omega)⟩)
  · exact fun b hb => .inl (by have := hab b (List.mem_append_right _ hb); rw [e1048]; omega)
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact l1
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact l2
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact l4
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact l5
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact l6
  · exact .inl ⟨by rw [e1264]; omega, by rw [e1264]; simp only [GenF.Layouts.Layout.byteSize]; omega⟩
  · exact fun x h1 _ => (stash trivial).1.mw_frame (by rw [e1264] at h1; omega) id
  · exact fun b hb => ⟨(hLm b hb).1, (hLm b hb).2.2.2⟩
  · exact hdep.1
  · exact hdep.2.1
  · exact hdep.2.2.1
  · exact hdep.2.2.2
  · rw [hbw]; exact hbc
  · rw [hbw]; simp only [GenF.Layouts.Bytecode.byteSize]; exact .inl ⟨by omega, by omega⟩
  · exact fun x h1 _ => (stash trivial).1.mw_frame (by rw [hbw] at h1; omega) id
  · exact fun b hb => ⟨hlv b (List.mem_append_left _ hb), (hblk b (List.mem_append_left _ hb)).2.2.2⟩
  · intro b hb
    have hab' : (BitVec.ofNat 64 b.addr).toNat + b.size ≤ V.env.alloc.top := by
      rcases List.mem_append.1 hb with hb | hb
      · have := (hLm b hb).2; unfold InHeapB at this
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · exact hab b (List.mem_append_left _ hb)
    exact ⟨.inl (by rw [e1048]; omega), .inl (by rw [e248]; omega)⟩
  · exact hτ
  · intro fr st r' m' hs hacc
    refine (stash trivial).1.hstop fr st r' m' ⟨hs.1, ?_⟩ hacc
    rcases hs.2 with h | h
    · -- Budget note: `verify_bus_balance`'s `HeapStop` goes to `¬ Room` for `walkP`, by `Cut.budget_call` at
      -- `j = 5` (`RunA.walkCosts_get5`).
      exact .inl fun hR => h (by unfold Room at hR ⊢; omega)
    · -- Budget note: `verify_bus_balance`'s `Fail` at `t3` is `walkFail`'s disjunct after `read_ood`.
      exact .inr (.inr ⟨_, _, hrun.ann_eq, .inr ⟨_, _, hcm, .inr ⟨_, _, hro, .inl h⟩⟩⟩)
  all_goals obtain ⟨hO, hfr⟩ := stash trivial
  all_goals obtain ⟨g', lv', hA', hP', hpost⟩ := hret1_16
  all_goals have hc1 : FrameW (W277 V lv) M m1 := hret1_14
  all_goals obtain ⟨hl3, hr3, hw3, hd3, ho3, -⟩ := vbb_keep hO hheap hlay hrows hwords hroot hoodW hc1
  all_goals rcases hvb2 : (Model.verifyBusBalanceRust v.l V.bc).run v.t3 with _ | ⟨bus, t4⟩
  all_goals try (obtain ⟨hnf, hperm, htag⟩ := vbb_none (V := V) rfl hvb2 hpost
                 first
                 | exact absurd htag hc
                 | exact hE _ _ _ _ _ lv' _ _ (vbb_err hO hfr hc1 hret1_15 hret1_17 hheap hτ hbud hrun hcm hn2F hro
                     hl3 hrows hann hhv hhc ho3.1 ho3.2.1 ho3.2.2.2.1 h25 h20 hA' hP' hperm hvb2 hnf
                     (Tactic.rf_get_x2 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x26 ..)
                     (Tactic.rf_get_x27 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x8 ..) _ _))
  all_goals obtain ⟨hnf, bufs, hperm, hnew, hbus, hcap, htr', hpa⟩ := vbb_some (V := V) rfl rfl hvb2 hpost
  all_goals try exact absurd hc (busResult_ne_err hbus)
  have hq' : proofAddr M (V.sp + 248#64) = V.R0 .x13 := by unfold proofAddr; rw [addK_addK]; exact hq
  exact hK _ _ lv' _ _ (vbb_ok hO hfr hc1 hret1_15 hret1_17 hheap hτ hbud hrun hcm hn2F hro hvb2 hnf hann hhv hhc
    h90 h25 h20 h22 hl3 hr3 hw3 hd3 ho3 hA' hP' hperm hnew hbus hcap htr' (hpa.trans hq') (Tactic.rf_get_x2 ..)
    (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
    (Tactic.rf_get_x21 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x8 ..))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.segVbb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.segVbb

end Rv64mc.ProofF.Walk
