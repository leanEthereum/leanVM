/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartD

  **Part B26 of `verify_bus_balance`, the bytecode sumcheck's call** (wave B2), labels 2321 to 2333: from `Ss`,
  `sumcheck(sp + 0x3c0, tr, share, 3, [None; 4])` (`SumcheckC`, the four `None`s in the static data): to `Sk` at
  2334, or to `E57` at 2357 on its `Err`.

  ## Main results

  * `s2a1`: the run
  * `s2a`: labels 2319 to 2333, from `Sh`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartC

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl d_c96_2ea9ab91_words)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The sumcheck's drift, four `E`s, within its peak. -/
theorem alloc_le_sc : allocP (GenF.Layouts.E.byteSize * 4) ≤ sumcheckP 3 4 := by
  unfold sumcheckP
  split <;> omega

set_option linter.unusedTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 250000 in -- one executor run: the sumcheck call and its `Err` branch
/-- **Labels 2321 to 2333**: `sumcheck(sp + 0x3c0, tr, share, 3, [None; 4])`; to `Sk` at 2334, or to `E57` at
2357 on its `Err`. -/
theorem s2a1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hSC : SumcheckC env p L.sumcheck.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hD : DataWords env L.d_c96_2ea9ab91.addr d_c96_2ea9ab91_words)
    (hNB : L.d_c96_2ea9ab91.addr.toNat + 96 ≤ env.stackLimit.toNat)
    {bL wb bp bm bk : List Hole} {M : Mid} {tf ts : Model.TState} {sh : E}
    (h : Ss env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf sh ts)
    (hk : ∀ live' regs' m' slot claim tc,
      Sk env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk M tf sh ts slot claim tc →
      Run p i Q ret top rest m0 4668 regs' m')
    (hx : ∀ live' regs' m', E57 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb M.w →
      Run p i Q ret top rest m0 4714 regs' m') :
    Run p i Q ret top rest m0 4642 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hlim := V.lim
  have hx2 := V.x2
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have hpre := V.pre.2.1.2.1
  have hq := V.pre.2.1
  have C := h.h
  have hg : Ground0 ts := nextScalar_ground0 C.step
  have hN4 := V.vbb_nones hD hNB (V.static C.fr.frame) hw live
  have htp : TranscPre env (top + 18446744073709550128#64) (R0 .x12) ts bs m :=
    ⟨C.transcript, hpre.2.1.of_sp_le (by rw [V.x2, ← V.sp_eq]; omega),
      by rw [C.fr.proof]; exact hpre.2.2.1.of_sp_le (by rw [V.x2, ← V.sp_eq]; omega), hpre.2.2.2⟩
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨g3c0, a3c0⟩ := hdr_win V (c := 0x3c0) hnd hw (by decide) (by decide)
  obtain ⟨g3c8, a3c8⟩ := hdr_win V (c := 0x3c8) hnd hw (by decide) (by decide)
  obtain ⟨g3d0, a3d0⟩ := hdr_win V (c := 0x3d0) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g3c0 a3c0 g3c8 a3c8 g3d0 a3d0
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := C.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => C.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x20 = R0 .x12 := ⟨C.fr.sp.trans V.sp_eq, C.tr⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4668, 4714] with [hL, hnS] using [hSC ts bs sh (List.replicate 4 none) live [] τ]
  all_goals subst hP
  all_goals try first
    | with_reducible exact g3c0 | with_reducible exact a3c0 | with_reducible exact g3c8
    | with_reducible exact a3c8 | with_reducible exact g3d0 | with_reducible exact a3d0
  all_goals try first
    | with_reducible exact C.transcript
    | (rw [C.fr.proof]; exact hq.2.1.2.2.1.of_sp_le (by rw [hx2, ← V.sp_eq]; omega))
    | with_reducible exact hq.2.1.2.2.2
    | exact hq.2.2.1.mono hl0
    | (rw [C.fr.proof]; exact hq.2.2.2.1.mono hl0)
    | with_reducible exact congrArg Prod.fst C.share
    | with_reducible exact congrArg Prod.snd C.share
    | (rw [hL.d_c96_2ea9ab91]; exact hN4.1.1)
    | (rw [hL.d_c96_2ea9ab91]; exact hN4.1.2.1)
    | (rw [hL.d_c96_2ea9ab91]; exact hN4.2.1)
    | (rw [hL.d_c96_2ea9ab91]; exact hN4.2.2)
    | with_reducible exact ⟨g, hA, by simp, hτg⟩
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static C.fr.frame
  · exact fun b hb => hl0 b (hq.1 b hb)
  · exact hpre.2.2.2
  · rw [e3c0]; exact .inr (.inl ⟨.inr (by rw [f3c0]; omega), .inr (by rw [f3c0]; omega)⟩)
  · have hr := hpre.2.2.1
    rw [hx2] at hr
    rw [C.fr.proof, e3c0]
    simp only [GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Proof.byteSize, ReadOk] at hr ⊢
    rw [f3c0]
    rcases hr with hr | ⟨-, hr | hr⟩ <;> omega
  · intro b hb
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hl0 _ (hq.1 b hb))
    have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
    refine Or.inl ?_
    rw [e, e3c0, f3c0]; omega
  · rfl
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.al; omega
  · intro fr st r' m' ⟨h2, hS⟩ hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x14, Tactic.rf_get_x16] at hS
    refine V.hstop fr st r' m' ⟨h2, .inl ?_⟩ hacc
    rcases hS with hr | hF
    · exact stop_room hr hτ (by
      show spentTo l bc 10 + sumcheckP 3 4 ≤ _
      rw [← spentTo_eleven]; exact spentTo_le l bc (by decide))
    · exact absurd hF (not_sumcheckFail hg)
  all_goals
    have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    simp only [e3c0, e3c8, e3d0, show (3#64 : Word).toNat = 3 from rfl, show (4#64 : Word).toNat = 4 from rfl]
      at hret1_14 hret1_16 hc ⊢
    obtain ⟨g', lv', hA', hPR, hpost⟩ := hret1_16
    have hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) m m1 := by
      rw [← V.sp_eq] at hret1_14; exact hret1_14
    have hown : ∀ b ∈ clOwn bL wb bp bm bk R0 m, b ∈ live :=
      fun b hb => C.heap.perm.symm.subset (List.mem_append_left _ hb)
    have kf : ∀ c, c < 0x3c0 → m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
      fun c hc => by
        have e := V.frame_toNat (R0 := R0) (c := c) (by omega)
        exact hf _ (V.sc_nf f3c0 (Nat.le_refl _) (by omega) (by omega) (by omega))
    have hag : Agr R0 (clOwn bL wb bp bm bk R0 m) ClW m m1 :=
      ⟨fun c _ hn => kf c (by unfold ClW at hn; omega),
        fun b hb y h1 h2 => hf _ (V.sc_nb hA C.heap.perm f3c0 hb h1 (by simpa only [Hole.stop] using h2))⟩
    have hH : HeapPre env.alloc live [] τ m := ⟨g, hA, by simp, hτg⟩
    rcases hsc : StateT.run (Model.TM.sumcheck sh 3 (List.replicate 4 none)) ts with _ | ⟨⟨xs, cl⟩, tc⟩ <;>
      rw [hsc] at hpost
  · obtain ⟨hlp, -, hword, -⟩ := hpost
    unfold ErrWordOk at hword
    simp only [GenF.Layouts.ResultVecEE.Err.f0, BitVec.add_assoc, BitVec.reduceAdd] at hword
    obtain ⟨K1, ecl⟩ := V.clk_move C.k hA hag fun b hb => hlp.symm.subset (hown b hb)
    have H1 := HeapAt.callP C.heap hH hτ hA' hPR (new := []) (by simpa using hlp)
    rw [List.append_nil, ← ecl] at H1
    exact hx lv' _ _ (e57_of
      (V.frE_sc C.fr.toFrE hf hl0 f3c0 (Nat.le_refl _) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm))
      (vbb_sc C.model C.k.pt_mem C.k.pt_bc C.step hsc) ((Tactic.rf_get_x25 ..).trans C.res)
      ((Tactic.rf_get_x26 ..).trans C.alloc) (Tactic.rf_get_x10 ..) hword K1 H1
      ((Nat.add_le_add_left (alloc_le_sc) _).trans (by rw [← spentTo_eleven]; exact spentTo_le l bc (by decide))))
      (hret1_17.trans hcd)
  · exfalso
    obtain ⟨bufs, -, -, -, hcp, -⟩ := hpost
    simp only [GenF.Layouts.VecEE.f0, GenF.Layouts.Vec.cap, Nat.add_zero, BitVec.add_zero,
      TableSumcheck.sumcheck_length hsc, List.length_replicate] at hcp
    rw [hcp] at hc
    exact absurd hc (by decide)
  · have t0 : m1.getMem (spOf R0 + 960#64) = _ := (congrArg (MachineState.getMem m1) (BitVec.add_zero _).symm).trans
      hpost.2.1
    exact absurd t0 hc
  · obtain ⟨bufs, hlp, -, hev, hcp, hcl, htr, hpr⟩ := hpost
    have hl4 : xs.length = 4 := by simpa using TableSumcheck.sumcheck_length hsc
    simp only [GenF.Layouts.VecEE.f0, GenF.Layouts.VecEE.f1, GenF.Layouts.Vec.cap, Nat.add_zero, BitVec.add_zero,
      hl4] at hev hcp hcl
    obtain ⟨cap, ptr, hc0, hp8, hl16, hle, hlt, hbuf, hes⟩ := evec_point hev
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hl4] at hp8 hl16 hle
    have hcap : cap = 4 := by
      rw [hc0] at hcp
      have := congrArg BitVec.toNat hcp
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hlt] at this
      omega
    subst hcap hbuf
    obtain ⟨K1, ecl⟩ := V.clk_move C.k hA hag fun b hb => hlp.symm.subset (List.mem_append_right _ (hown b hb))
    have hbl : ∀ b ∈ eBuf ptr 4, b ∈ lv' := fun b hb => hlp.symm.subset (List.mem_append_left _ hb)
    have hal : ptr.toNat % 8 = 0 :=
      (allocAt_block hA' (b := ⟨ptr.toNat, alignSize (16 * 4)⟩) (hbl _ (by simp [eBuf, vBuf]))).2.2
    have H1 := HeapAt.callP C.heap hH hτ hA' hPR hlp
    rw [← ecl] at H1
    obtain ⟨τ1, hτa, hτ1⟩ := H1.budget
    have hsk : spentTo l bc 10 + allocP (GenF.Layouts.E.byteSize * 4) ≤ spentTo l bc 11 := by
      rw [spentTo_eleven]; exact Nat.add_le_add_left alloc_le_sc _
    unfold EAtH at hcl
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at hcl
    refine hk lv' _ _ xs cl tc
      ⟨V.fr_sc C.fr hf hl0 f3c0 (Nat.le_refl _) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) hpr,
      K1, (Tactic.rf_get_x25 ..).trans C.res, (Tactic.rf_get_x27 ..).trans C.la, (Tactic.rf_get_x26 ..).trans C.alloc,
      (Tactic.rf_get_x23 ..).trans C.mf, (Tactic.rf_get_x8 ..).trans (C.point_ptr.trans (kf 0x2e0 (by decide)).symm),
      Tactic.rf_get_x20 .., ⟨?_, ?_, ?_⟩, (Tactic.rf_get_x12 ..).trans hc0, ?_, (Tactic.rf_get_x9 ..).trans hl16,
      Prod.ext hcl.1 hcl.2,
      by rw [Tactic.rf_get_x11, hp8]; exact ⟨H1.perm, H1.allocator, ⟨τ1, hτa, by omega⟩⟩, htr, C.model, C.step,
      hsc⟩
      (hret1_17.trans hcd)
    · rw [show (0x320#64 : Word) = BitVec.ofNat 64 0x320 from rfl,
        show (0x328#64 : Word) = BitVec.ofNat 64 0x328 from rfl,
        kf 0x320 (by decide), kf 0x328 (by decide)]
      exact C.mi
    · rw [show (0x330#64 : Word) = BitVec.ofNat 64 0x330 from rfl,
        show (0x338#64 : Word) = BitVec.ofNat 64 0x338 from rfl,
        kf 0x330 (by decide), kf 0x338 (by decide)]
      exact C.bi
    · rw [show (0x340#64 : Word) = BitVec.ofNat 64 0x340 from rfl,
        show (0x348#64 : Word) = BitVec.ofNat 64 0x348 from rfl,
        kf 0x340 (by decide), kf 0x348 (by decide)]
      exact h.stored
    · rw [Tactic.rf_get_x11, hp8]
      exact ⟨.inr ⟨hbl, Nat.le_refl _, hal⟩, hes⟩

/-- **Labels 2319 to 2333**: `bytecode_share` stored, `sumcheck(sp + 0x3c0, tr, share, 3, [None; 4])`; to `Sk` at
2334, or to `E57` at 2357 on its `Err`. -/
theorem s2a (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hSC : SumcheckC env p L.sumcheck.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hD : DataWords env L.d_c96_2ea9ab91.addr d_c96_2ea9ab91_words)
    (hNB : L.d_c96_2ea9ab91.addr.toNat + 96 ≤ env.stackLimit.toNat)
    {bL wb bp bm bk : List Hole} {M : Mid} {tf ts : Model.TState} {sh : E}
    (h : Sh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf sh ts)
    (hk : ∀ live' regs' m' slot claim tc,
      Sk env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk M tf sh ts slot claim tc →
      Run p i Q ret top rest m0 4668 regs' m')
    (hx : ∀ live' regs' m', E57 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb M.w →
      Run p i Q ret top rest m0 4714 regs' m') :
    Run p i Q ret top rest m0 4638 regs m :=
  s2a0 V h fun _ _ h1 => s2a1 V hSC hnS hD hNB h1 hk hx

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.s2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.s2a

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.s2a1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.s2a1
