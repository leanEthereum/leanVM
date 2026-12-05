/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartF

  **Part B26 of `verify_bus_balance`, `bytecode_value`** (wave B2), labels 2341 to 2350: from `Sv`,
  `bytecode_value = next_scalar()` (`NextScalarC`): to `Bs` at 2403, or on its `Err` to `Bn` at 2351, the slot's
  address in `x11`.

  ## Main definitions

  * `Bn`: the state at label 2351, the `Err` in `x10`, `x27`, `x25` and the point's buffer still owned

  ## Main results

  * `s2b1`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartE

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`Bn`, label 2351**: `bytecode_value`'s `Err` (its tag in `x10`, its payload in `x27`, `x25`) to write at the
slot's address in `x11`; the bytecode sumcheck's point at `sp + 0xb0` still to free. -/
structure Bn (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk : List Hole) (M : Mid) (pP cL : Word) : Prop where
  fr : FrE env live0 R0 m0 regs m
  k : Clk env l R0 m0 live m bL wb bp bm bk M pP cL
  model : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t
  alloc : regs .x26 = allocW env
  tag : regs .x10 = 18446744073709551615#64
  slot : regs .x11 = R0 .x10
  word : (regs .x27).toNat < errVariants
  cap : m.getMem (spOf R0 + 0xb0#64) = 4#64
  heap : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m ++ eBuf (m.getMem (spOf R0 + 0xb8#64)) 4)
    (spentTo l bc 11)

set_option linter.unusedTactic false in
set_option maxRecDepth 8000 in
/-- **Labels 2341 to 2350**: `bytecode_value = next_scalar()`; to `Bs` at 2403, or to `Bn` at 2351 on its `Err`. -/
theorem s2b1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hNS : NextScalarC env p L.nextScalar.idx nS) (hnS : 0x5d0 + nS ≤ need)
    {bL wb bp bm bk : List Hole} {M : Mid} {tf ts tc : Model.TState} {sh claim : E} {slot : List E}
    (h : Sv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf sh ts slot claim tc)
    (hk : ∀ regs' m' B tb, Bs env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk B tb →
      Run p i Q ret top rest m0 4806 regs' m')
    (hx : ∀ regs' m' pP cL, Bn env l t live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk M pP cL →
      Run p i Q ret top rest m0 4702 regs' m') :
    Run p i Q ret top rest m0 4682 regs m := by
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
  have C := h
  have hg : Ground0 tc := sumcheck_ground0 (nextScalar_ground0 C.step) C.sc
  have htp : TranscPre env (top + 18446744073709550128#64) (R0 .x12) tc bs m :=
    ⟨C.transcript, hpre.2.1.of_sp_le (by rw [V.x2, ← V.sp_eq]; omega),
      by rw [C.fr.proof]; exact hpre.2.2.1.of_sp_le (by rw [V.x2, ← V.sp_eq]; omega), hpre.2.2.2⟩
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨g10, a10⟩ := hdr_win V (c := 0x10) hnd hw (by decide) (by decide)
  obtain ⟨g3c0, a3c0⟩ := hdr_win V (c := 0x3c0) hnd hw (by decide) (by decide)
  obtain ⟨g3c8, a3c8⟩ := hdr_win V (c := 0x3c8) hnd hw (by decide) (by decide)
  obtain ⟨g3d0, a3d0⟩ := hdr_win V (c := 0x3d0) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g10 a10 g3c0 a3c0
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g3c8 a3c8 g3d0 a3d0
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := C.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => C.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x20 = R0 .x12 := ⟨C.fr.sp.trans V.sp_eq, C.tr⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4806, 4702] with [hL, hnS] using [hNS tc bs]
  all_goals subst hP
  all_goals try first
    | with_reducible exact g10 | with_reducible exact a10
    | with_reducible exact g3c0 | with_reducible exact a3c0 | with_reducible exact g3c8
    | with_reducible exact a3c8 | with_reducible exact g3d0 | with_reducible exact a3d0
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static C.fr.frame
  · exact htp.1
  · exact htp.2.2.1
  · exact htp.2.2.2
  · have hr := hpre.2.2.1
    rw [hx2] at hr
    rw [C.fr.proof, e3c0]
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
    exact absurd hS.2 (not_nextScalarFail hg)
  all_goals
    have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e10 : top + 18446744073709550144#64 = spOf R0 + 0x10#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    simp only [e3c0, e3c8, e3d0, e10] at hret1_14 hret1_16 hc ⊢
    have hown : ∀ b ∈ clOwn bL wb bp bm bk R0 m ++
        eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat, b ∈ live :=
      fun b hb => C.heap.perm.symm.subset (List.mem_append_left _ hb)
    have hf : FrameW (fun x => (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨
        ((spOf R0).toNat + 0x320 ≤ x.toNat ∧ x.toNat < top.toNat) ∨
        ((R0 .x12).toNat ≤ x.toNat ∧ x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize)) m m1 :=
      fun x hx => hret1_14 x fun hw => hx (by
        rcases hw with ⟨h1, h2⟩ | (⟨h1, h2⟩ | h3)
        · exact .inl ⟨h1, by rw [V.sp_eq]; exact h2⟩
        · rw [f3c0] at h1 h2; simp only [GenF.Layouts.ResultE.byteSize] at h2
          exact .inr (.inl ⟨by omega, by omega⟩)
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
    have k10 : m1.getMem (spOf R0 + 0x10#64) = m.getMem (spOf R0 + 0x10#64) := kf 0x10 (by decide)
    have k18 : m1.getMem (spOf R0 + 0x18#64) = m.getMem (spOf R0 + 0x18#64) := kf 0x18 (by decide)
    have kb0 : m1.getMem (spOf R0 + 0xb0#64) = m.getMem (spOf R0 + 0xb0#64) := kf 0xb0 (by decide)
    have kb8 : m1.getMem (spOf R0 + 0xb8#64) = m.getMem (spOf R0 + 0xb8#64) := kf 0xb8 (by decide)
    obtain ⟨hag, H1⟩ := V.agr_far C.heap hf fun x hx => hx
    obtain ⟨K1, ecl⟩ := V.clk_move C.k hA (hag.mono (fun _ h => h) fun b hb => List.mem_append_left _ hb)
      fun b hb => hown b (List.mem_append_left _ hb)
    have H1' : HeapAt env live0 τ0 live m1 (clOwn bL wb bp bm bk R0 m1 ++ eBuf (m1.getMem (spOf R0 + 0xb8#64)) 4)
        (spentTo l bc 11) := by
      rw [kb8, ecl]; rw [C.slot_point.1] at H1; exact H1
    rcases hns : StateT.run Model.TM.nextScalar tc with _ | ⟨⟨v, tb⟩⟩ <;> rw [hns] at hret1_16
  · have t0 : m1.getMem (spOf R0 + 960#64) = _ :=
      (congrArg (MachineState.getMem m1) (BitVec.add_zero _).symm).trans hret1_16.1.1
    rw [t0] at hc
    exact absurd hc (by decide)
  · obtain ⟨⟨-, r8, r16⟩, hT3, hpr⟩ := hret1_16
    simp only [Rv64mc.Layouts.E.c0, Rv64mc.Layouts.E.c1, Rv64mc.Layouts.ResultE.Ok.f0, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.add_zero] at r8 r16
    have hl4 : slot.length = 4 := by simpa using TableSumcheck.sumcheck_length C.sc
    have hmf : regs .x23 = (Model.limbs M.mf).1 := congrArg Prod.fst C.fin.mf
    refine hk _ _ ⟨M, sh, slot, claim, v⟩ tb ⟨V.fr_sc C.fr hf' hl0 f3c0 (Nat.le_refl _)
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) hpr,
      ⟨K1.ta, k10.trans C.hd.res, (Tactic.rf_get_x21 ..).trans C.hd.la,
        ⟨(Tactic.rf_get_x26 ..).trans C.hd.alloc.1, K1.alloc8⟩, K1.lm, K1.lb, K1.beta⟩,
      K1.kept, K1.memory, K1.claims, ⟨by rw [Tactic.rf_get_x23]; exact Prod.ext hmf K1.mf, K1.bf⟩,
      ShareAt.mk ?_ ?_ ?_, ⟨kb0.trans C.slot_point.1, by rw [kb8]; exact C.slot_point.2.1, by
        rw [kb8]; exact bufLive_esAt hA C.slot_point.2.1 hl4.le C.slot_point.2.2
          (hag.blk fun b hb => List.mem_append_right _ (by rw [C.slot_point.1]; exact hb))⟩,
      by rw [Tactic.rf_get_x19, Tactic.rf_get_x18]; exact C.sc_claim,
      by rw [Tactic.rf_get_x27, Tactic.rf_get_x25, r8, r16],
      (Tactic.rf_get_x8 ..).trans (C.point_ptr.trans (kf 0x2e0 (by decide)).symm),
      (Tactic.rf_get_x9 ..).trans C.slot_len, Tactic.rf_get_x20 .., by rw [k18]; exact K1.blocks, K1.values_len,
      K1.layouts, by rw [kb0, C.slot_point.1]; exact H1', hT3, bv_run C.model C.step C.sc hns, K1.pt_mem, K1.pt_bc,
      K1.mem_len⟩ (hret1_17.trans hcd)
    · rw [show (0x320#64 : Word) = BitVec.ofNat 64 0x320 from rfl,
        show (0x328#64 : Word) = BitVec.ofNat 64 0x328 from rfl, kf 0x320 (by decide), kf 0x328 (by decide)]
      exact C.share.mi
    · rw [show (0x330#64 : Word) = BitVec.ofNat 64 0x330 from rfl,
        show (0x338#64 : Word) = BitVec.ofNat 64 0x338 from rfl, kf 0x330 (by decide), kf 0x338 (by decide)]
      exact C.share.bi
    · rw [show (0x340#64 : Word) = BitVec.ofNat 64 0x340 from rfl,
        show (0x348#64 : Word) = BitVec.ofNat 64 0x348 from rfl, kf 0x340 (by decide), kf 0x348 (by decide)]
      exact C.share.share
  · obtain ⟨-, hword, -⟩ := hret1_16
    unfold ErrWordOk at hword
    rw [BitVec.add_assoc, show (960#64 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0 : Word) = 968#64 from rfl]
      at hword
    exact hx _ _ _ _ ⟨V.frE_sc C.fr.toFrE hf' hl0 f3c0 (Nat.le_refl _) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm),
      K1, vbb_bv C.model K1.pt_mem K1.pt_bc C.step C.sc hns, (Tactic.rf_get_x26 ..).trans C.hd.alloc.1,
      Tactic.rf_get_x10 .., (Tactic.rf_get_x11 ..).trans (k10.trans C.hd.res), by rw [Tactic.rf_get_x27]; exact hword,
      kb0.trans C.slot_point.1, H1'⟩ (hret1_17.trans hcd)
  · have t0 : m1.getMem (spOf R0 + 960#64) = _ :=
      (congrArg (MachineState.getMem m1) (BitVec.add_zero _).symm).trans hret1_16.1.1
    exact absurd (t0.trans (by decide)) hc

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.s2b1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.s2b1
