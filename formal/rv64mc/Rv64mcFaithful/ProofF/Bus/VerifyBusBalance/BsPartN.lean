/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartN

  **Part B26 of `verify_bus_balance`, `bytecode_share`** (wave B2), labels 2305 to 2318: from `I2`,
  `bytecode_share = next_scalar()` (`NextScalarC`): to `Sh` at 2319, or its `Err` written into the slot and to `E60`
  at 2360.

  ## Main results

  * `s1c`: the run
  * `s1`: labels 2293 to 2318, from `Cl`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartS

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

set_option linter.unusedTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 250000 in -- one executor run: the `next_scalar` call and its `Err` branch
/-- **Labels 2305 to 2318**: from `I2`, `bytecode_share = next_scalar()`; to `Sh` at 2319, or to `E60` at 2360 on
its `Err`. -/
theorem s1c (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hNS : NextScalarC env p L.nextScalar.idx nS) (hnS : 0x5d0 + nS ≤ need)
    {bL wb bp bm bk : List Hole} {M : Mid} {tf : Model.TState}
    (h : I2 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf)
    (hk : ∀ regs' m' sh ts, Sh env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk M tf sh ts →
      Run p i Q ret top rest m0 4638 regs' m')
    (hx : ∀ regs' m', E60 env l t live0 R0 m0 τ0 live regs' m' bc bL wb M.w →
      Run p i Q ret top rest m0 4720 regs' m') :
    Run p i Q ret top rest m0 4610 regs m := by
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
  have C := h.i1.cl
  obtain ⟨tm, t1, t2, -, -, -, h3⟩ := fin_dec C.model
  have hg2 : Ground0 tf := nextScalar_ground0 h3
  have htp : TranscPre env (top + 18446744073709550128#64) (R0 .x12) tf bs m :=
    ⟨C.transcript, hpre.2.1.of_sp_le (by rw [V.x2, ← V.sp_eq]; omega),
      by rw [C.fr.proof]; exact hpre.2.2.1.of_sp_le (by rw [V.x2, ← V.sp_eq]; omega), hpre.2.2.2⟩
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨g160, a160⟩ := hdr_win V (c := 0x160) hnd hw (by decide) (by decide)
  obtain ⟨g3c0, a3c0⟩ := hdr_win V (c := 0x3c0) hnd hw (by decide) (by decide)
  obtain ⟨g3c8, a3c8⟩ := hdr_win V (c := 0x3c8) hnd hw (by decide) (by decide)
  obtain ⟨g3d0, a3d0⟩ := hdr_win V (c := 0x3d0) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g160 a160 g3c0 a3c0
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g3c8 a3c8 g3d0 a3d0
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have w0 := V.res_win (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w8 := V.res_win (x := R0 .x10 + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w16 := V.res_win (x := R0 .x10 + 16#64) (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have hal : (R0 .x10).toNat % 8 = 0 := V.pre.2.1.2.2.2.2.2.1
  have hal8 : (R0 .x10 + 8#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
  have hal16 : (R0 .x10 + 16#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
  have e160 : top + 18446744073709550480#64 = spOf R0 + 0x160#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := C.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => C.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x25 = R0 .x10 ∧
      m.getMem (top + 18446744073709550480#64) = R0 .x12 :=
    ⟨C.fr.sp.trans V.sp_eq, C.hd.res, by rw [e160]; exact C.hd.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  generalize hsr : R0 .x10 = sr at hR
  rv_introT hR
  rv_symTH hp stop [4638, 4720] with [hL, hnS] using [hNS tf bs]
  all_goals subst hP hsr
  all_goals try first
    | with_reducible exact g160 | with_reducible exact a160
    | with_reducible exact g3c0 | with_reducible exact a3c0 | with_reducible exact g3c8
    | with_reducible exact a3c8 | with_reducible exact g3d0 | with_reducible exact a3d0
    | with_reducible exact w0 | with_reducible exact w8
    | with_reducible exact w16 | with_reducible exact hal | with_reducible exact hal8 | with_reducible exact hal16
    | with_reducible exact (hw.after hret1_17).noCodeAt w0 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt w8 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt w16 (by decide)
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static C.fr.frame
  · rw [hR_3]; exact htp.1
  · rw [hR_3]; exact htp.2.2.1
  · rw [hR_3]; exact htp.2.2.2
  · have hr := hpre.2.2.1
    rw [hx2] at hr
    rw [hR_3, C.fr.proof, e3c0]
    simp only [GenF.Layouts.ResultE.byteSize, GenF.Layouts.Proof.byteSize, ReadOk] at hr ⊢
    rw [f3c0]
    rcases hr with hr | ⟨-, hr | hr⟩ <;> omega
  · intro b hb
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hl0 _ (V.pre.2.1.1 b hb))
    have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
    refine Or.inl ?_
    rw [e, e3c0, f3c0]; omega
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.al; omega
  · intro fr st r' m' hS _
    exact absurd hS.2 (not_nextScalarFail hg2)
  all_goals
    have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    rw [hR_3] at hret1_14 hret1_16
    simp only [e3c0, e3c8, e3d0] at hret1_14 hret1_16 hc ⊢
    have hown : ∀ b ∈ clOwn bL wb bp bm bk R0 m, b ∈ live :=
      fun b hb => C.heap.perm.symm.subset (List.mem_append_left _ hb)
    have hf : FrameW (fun x => (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨
        ((spOf R0).toNat + 0x320 ≤ x.toNat ∧ x.toNat < top.toNat) ∨
        ((R0 .x12).toNat ≤ x.toNat ∧ x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize)) m m1 :=
      fun x hx => hret1_14 x fun hw => hx (by
        rcases hw with ⟨h1, h2⟩ | (⟨h1, h2⟩ | h3)
        · exact .inl ⟨h1, by rw [V.sp_eq]; exact h2⟩
        · rw [f3c0] at h1 h2; simp only [GenF.Layouts.ResultE.byteSize] at h2; exact .inr (.inl ⟨by omega, by omega⟩)
        · exact .inr (.inr h3))
    have hf' : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) m m1 :=
      fun x hx => hret1_14 x fun hw => hx (by
        rcases hw with ⟨h1, h2⟩ | (⟨h1, h2⟩ | h3)
        · exact .inl ⟨h1, by rw [V.sp_eq]; exact h2⟩
        · exact .inr (.inl (.inl ⟨h1, by simp only [GenF.Layouts.ResultE.byteSize,
            GenF.Layouts.ResultVecEE.byteSize] at h2 ⊢; omega⟩))
        · exact .inr (.inl (.inr h3)))
    have kf : ∀ c, c < 0x3c0 → m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
      fun c hc => hret1_14 _ fun hw => by
        have e := V.frame_toNat (R0 := R0) (c := c) (by omega)
        rcases hw with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩
        · rw [← V.sp_eq] at h2; omega
        · rw [f3c0] at h1; omega
        · have := V.ta_off h1 h2; omega
    obtain ⟨hag, H1⟩ := V.agr_far C.heap hf fun x hx => hx
    obtain ⟨K1, ecl⟩ := V.clk_move C.clk hA hag hown
    rcases hns : StateT.run Model.TM.nextScalar tf with _ | ⟨⟨sh, ts⟩⟩ <;> rw [hns] at hret1_16
  · have t0 : m1.getMem (spOf R0 + 960#64) = _ :=
      (congrArg (MachineState.getMem m1) (BitVec.add_zero _).symm).trans hret1_16.1.1
    rw [t0] at hc
    exact absurd hc (by decide)
  · obtain ⟨⟨-, r8, r16⟩, hT3, hpr⟩ := hret1_16
    simp only [Rv64mc.Layouts.E.c0, Rv64mc.Layouts.E.c1, Rv64mc.Layouts.ResultE.Ok.f0, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.add_zero] at r8 r16
    refine hk _ _ sh ts ⟨V.fr_sc C.fr hf' hl0 f3c0 (Nat.le_refl _) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) hpr,
      K1, Tactic.rf_get_x25 .., (Tactic.rf_get_x27 ..).trans C.hd.la, (Tactic.rf_get_x26 ..).trans C.hd.alloc.1,
      (Tactic.rf_get_x23 ..).trans (congrArg Prod.fst C.fin.mf),
      (Tactic.rf_get_x8 ..).trans (C.point_ptr.trans (kf 0x2e0 (by decide)).symm),
      (Tactic.rf_get_x20 ..).trans hR_3, ?_, ?_, ?_, by rw [ecl]; exact H1, hT3, C.model, hns⟩ (hret1_17.trans hcd)
    · rw [show (0x320#64 : Word) = BitVec.ofNat 64 0x320 from rfl,
        show (0x328#64 : Word) = BitVec.ofNat 64 0x328 from rfl,
        kf 0x320 (by decide), kf 0x328 (by decide)]
      exact h.i1.mi
    · rw [show (0x330#64 : Word) = BitVec.ofNat 64 0x330 from rfl,
        show (0x338#64 : Word) = BitVec.ofNat 64 0x338 from rfl,
        kf 0x330 (by decide), kf 0x338 (by decide)]
      exact h.bi
    · rw [Tactic.rf_get_x12, Tactic.rf_get_x13, r8, r16]
  · obtain ⟨-, hword, -⟩ := hret1_16
    unfold ErrWordOk at hword
    rw [BitVec.add_assoc, show (960#64 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0 : Word) = 968#64 from rfl]
      at hword
    obtain ⟨_, g1, hA1, -, -⟩ := H1.allocator
    obtain ⟨H2, ag2, F2, hw2, hwd2⟩ := V.err3 H1 (V.frE_sc C.fr.toFrE hf' hl0 f3c0 (Nat.le_refl _) (regs' := regs)
      C.fr.sp) (regs' := Tactic.rf (r1 .x0) (r1 .x1) (top + 18446744073709550128#64) (r1 .x3) (r1 .x4) (r1 .x5)
        (r1 .x6) (r1 .x7) (regs .x8) (regs .x9) 18446744073709551615#64 (r1 .x11)
        (m1.getMem (spOf R0 + 0x3c8#64)) (m1.getMem (spOf R0 + 0x3d0#64)) (r1 .x14) (r1 .x15) (r1 .x16) (r1 .x17)
        (regs .x18) (regs .x19) (m.getMem (top + 18446744073709550480#64)) (regs .x21) (regs .x22) (regs .x23)
        (regs .x24) (R0 .x10) (regs .x26)
        (regs .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31)) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (v2 := m1.getMem (spOf R0 + 0x3d0#64)) hword
    rw [← ecl] at H2 ag2
    obtain ⟨K2, ecl2⟩ := V.clk_move K1 hA1 (ag2.mono (fun _ h => h.elim) fun _ h => h)
      fun b hb => H2.perm.symm.subset (List.mem_append_left _ hb)
    exact hx _ _ (e60_mk F2 (vbb_share C.model C.pt_mem C.pt_bc hns) ((Tactic.rf_get_x26 ..).trans C.hd.alloc.1)
      hw2 hwd2 K2 (by rw [ecl2]; exact H2) (spentTo_le l bc (by decide)))
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · have t0 : m1.getMem (spOf R0 + 960#64) = _ :=
      (congrArg (MachineState.getMem m1) (BitVec.add_zero _).symm).trans hret1_16.1.1
    exact absurd (t0.trans (by decide)) hc

/-- **Labels 2293 to 2318**: from `Cl`, `memory_index`, `bytecode_index` and `bytecode_share`; to `Sh` at 2319, or
to `E60` at 2360 on the share's `Err`. -/
theorem s1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nI nS : Nat}
    (hI : Contracts.IndexMleC env p L.indexMle.idx nI) (hnI : 0x5d0 + nI ≤ need)
    (hNS : NextScalarC env p L.nextScalar.idx nS) (hnS : 0x5d0 + nS ≤ need)
    {bL wb bp bm bk : List Hole} {M : Mid} {tf : Model.TState}
    (h : Cl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf)
    (hk : ∀ regs' m' sh ts, Sh env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk M tf sh ts →
      Run p i Q ret top rest m0 4638 regs' m')
    (hx : ∀ regs' m', E60 env l t live0 R0 m0 τ0 live regs' m' bc bL wb M.w →
      Run p i Q ret top rest m0 4720 regs' m') :
    Run p i Q ret top rest m0 4586 regs m :=
  s1a V hI hnI h fun _ _ h1 => s1b V hI hnI h1 fun _ _ h2 => s1c V hNS hnS h2 hk hx

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.s1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.s1

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.s1c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.s1c
