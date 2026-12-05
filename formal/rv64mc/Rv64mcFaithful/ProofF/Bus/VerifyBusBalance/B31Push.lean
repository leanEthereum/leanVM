/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Push

  **Part B31 of `verify_bus_balance`, its first run** (wave B2), labels 2668 to 2698: from `Chkd`, the captures at
  `sp + 0x368`, `pow` (`EPowC`) for the pull side's `pc` and closure 2 (`FrameworkC`) for the push side's
  fingerprints; to `S1` at 2699.

  ## Main results

  * `Vx.b31_r1`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Base

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.B31

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.Framework Rv64mc.ProofF.Shared.Contracts

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

set_option maxHeartbeats 1260000 in -- one executor run: the captures' stores, the `pow` and closure 2 calls
set_option rv_sym.heap true in
set_option linter.unusedSimpArgs false in
/-- **Labels 2668 to 2698**: from `Chkd`, the captures stored, `pow(GEN, 2^lb - 1)` for the pull side's `pc`, and
closure 2 for the push side's fingerprints into `sp + 0x3c0`; to `S1` at 2699. -/
theorem Vx.b31_r1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nP nF : Nat}
    (hPw : EPowC env p L.pow.idx nP) (hnP : 0x5d0 + nP ≤ need)
    (hFw : FrameworkC env p L.closure2.idx nF) (hnF : 0x5d0 + nF ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Chkd env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb)
    (hk : ∀ live' regs' m' b0 fp0, S1 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb live regs m
      b0 fp0 → Run p i Q ret top rest m0 5398 regs' m') :
    Run p i Q ret top rest m0 5336 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hown : ∀ b ∈ bpOwn bL wb bp bm bk bb R0 m, b ∈ live :=
    fun b hb => h.heap.perm.symm.subset (List.mem_append_left _ hb)
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hlb := b31_lb h.model h.pt_bc
  have e2c0 : top + 18446744073709550832#64 = spOf R0 + 0x2c0#64 := Vx.b31_e V _ rfl
  have e2f0 : top + 18446744073709550880#64 = spOf R0 + 0x2f0#64 := Vx.b31_e V _ rfl
  have e320 : top + 18446744073709550928#64 = spOf R0 + 0x320#64 := Vx.b31_e V _ rfl
  have e330 : top + 18446744073709550944#64 = spOf R0 + 0x330#64 := Vx.b31_e V _ rfl
  have e340 : top + 18446744073709550960#64 = spOf R0 + 0x340#64 := Vx.b31_e V _ rfl
  have e368 : top + 18446744073709551000#64 = spOf R0 + 0x368#64 := Vx.b31_e V _ rfl
  have e370 : top + 18446744073709551008#64 = spOf R0 + 0x370#64 := Vx.b31_e V _ rfl
  have e378 : top + 18446744073709551016#64 = spOf R0 + 0x378#64 := Vx.b31_e V _ rfl
  have e380 : top + 18446744073709551024#64 = spOf R0 + 0x380#64 := Vx.b31_e V _ rfl
  have e388 : top + 18446744073709551032#64 = spOf R0 + 0x388#64 := Vx.b31_e V _ rfl
  have e128 : top + 18446744073709550424#64 = spOf R0 + 0x128#64 := Vx.b31_e V _ rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := Vx.b31_e V _ rfl
  have esp : top + 18446744073709550128#64 = spOf R0 := V.sp_eq.symm
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  have al : ∀ c, c < 0x5d0 → c % 8 = 0 → (spOf R0 + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c hc h8 => by
    rw [V.frame_toNat hc]; omega
  have hspL : env.stackLimit.toNat ≤ (spOf R0).toNat := by omega
  have nW : ∀ c, (c ≠ 0x68 ∧ c ≠ 0x128 ∧ c ≠ 0x130 ∧ c ≤ 0x360) → ¬ Wr c := fun c hc hw => by
    unfold Wr at hw; omega
  have inB : ∀ X : List Hole, (∀ b ∈ X, b ∈ bpOwn bL wb bp bm bk bb R0 m) → ∀ b ∈ X, b ∈ live :=
    fun X hX b hb => hown b (hX b hb)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5398] with [hL, hnP, hnF] using [hPw, hFw B.mid.w B.mid.mem wb bm (B.mid.mi l) (B.mid.bi l) B.sh
    (Model.gpowRust 0) 1 1 live [] τ]
  all_goals subst hP
  all_goals simp only [e2c0, e2f0, e320, e330, e340, e368, e370, e378, e380, e388, e128, e3c0, esp, cap,
    updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11,
    Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16,
    Tactic.rf_get_x17] at *
  -- the premises
  · have := V.stk; omega
  · refine V.static (V.fr_keep (regs' := regs) h.fr (W := FS R0 Wr) ?_ (fun x hx => ?_) hl0 (Nat.le_refl _)
      h.fr.sp).frame
    · iterate 5 refine FrameW.setMem ?_ (Vx.b31_fs V (by decide) (by decide))
      exact FrameW.refl _ _
    · obtain ⟨c, -, hc, he⟩ := hx
      exact .inr (.inl ⟨by omega, by omega⟩)
  all_goals
    -- the stores and `pow`'s stack
    have hf01 : FrameW (fun x => (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨ FS R0 Wr x) m
        m1 := by
      refine FrameW.trans ?_ (hret1_14 : FrameW (StackW env (spOf R0) fun _ => False) _ m1) ?_
      · iterate 5 refine FrameW.setMem ?_ (.inr (Vx.b31_fs V (by decide) (by decide)))
        exact FrameW.refl _ _
      · rintro a (h' | h')
        · exact .inl h'
        · exact h'.elim
    have hA1 : AllocAt env.alloc m1 g live := allocAt_frameW (sp := env.stackLimit) hA hf01 fun x hx =>
      notStep_frame (Nat.le_refl _) (Nat.le_refl _) (by
        rcases hx with ⟨h1, -⟩ | ⟨c, -, -, he⟩
        · exact h1
        · omega)
    have ag1 : Agr R0 live Wr m m1 := Vx.b31_agr V hA (fun _ h' => h') (Nat.le_refl _)
      (hf01.mono fun x hx => hx.imp_left .inl)
    have k01 : ∀ c, c < 0x5d0 → m1.getMem (spOf R0 + BitVec.ofNat 64 c) =
        (((((m.setMem (spOf R0 + 872#64) (spOf R0 + 704#64)).setMem (spOf R0 + 880#64) (spOf R0 + 800#64)).setMem
          (spOf R0 + 888#64) (spOf R0 + 752#64)).setMem (spOf R0 + 896#64) (spOf R0 + 816#64)).setMem
          (spOf R0 + 904#64) (spOf R0 + 832#64)).getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
      hret1_14 _ fun hw => by
        rcases hw with ⟨-, h2⟩ | h2
        · rw [V.frame_toNat hc] at h2; omega
        · exact h2
    have cp : ∀ k, k < 5 → m1.getMem (spOf R0 + 872#64 + BitVec.ofNat 64 (8 * k)) =
        spOf R0 + BitVec.ofNat 64 ([704, 800, 752, 816, 832].getD k 0) := by
      intro k hk
      rw [BitVec.add_assoc, show (872#64 : Word) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (872 + 8 * k) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add], k01 _ (by omega)]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [Nat.reduceMul, Nat.reduceAdd, b31_gs_ne, MachineState.getMem_setMem_eq,
          List.getD_cons_zero, List.getD_cons_succ]
    have rd : ∀ c, c + 8 ≤ 0x5d0 → ∀ n, n ≤ 24 → c + n ≤ 0x5d0 →
        (spOf R0).toNat ≤ (spOf R0 + BitVec.ofNat 64 c).toNat ∧
          (spOf R0 + BitVec.ofNat 64 c).toNat + n ≤ 3221225472 := fun c hc n hn hcn => by
      rw [V.frame_toNat (by omega)]; omega
    have wd' : ∀ c o, c + o < 0x5d0 → ¬ Wr (c + o) →
        m1.getMem (spOf R0 + BitVec.ofNat 64 c + BitVec.ofNat 64 o) =
        m.getMem (spOf R0 + BitVec.ofNat 64 (c + o)) := fun c o hc hw => by
      rw [ofNat_add2]; exact ag1.word hc hw
    have H1 := b31_heapFr h.heap hf01 fun x hx => by
      rcases hx with ⟨h1, -⟩ | ⟨c, -, -, he⟩
      · exact h1
      · omega
    obtain ⟨c0, c1, c2, c3, c4⟩ : m1.getMem (spOf R0 + 872#64 + BitVec.ofNat 64 (8 * 0)) = spOf R0 + 704#64 ∧
        m1.getMem (spOf R0 + 872#64 + BitVec.ofNat 64 (8 * 1)) = spOf R0 + 800#64 ∧
        m1.getMem (spOf R0 + 872#64 + BitVec.ofNat 64 (8 * 2)) = spOf R0 + 752#64 ∧
        m1.getMem (spOf R0 + 872#64 + BitVec.ofNat 64 (8 * 3)) = spOf R0 + 816#64 ∧
        m1.getMem (spOf R0 + 872#64 + BitVec.ofNat 64 (8 * 4)) = spOf R0 + 832#64 :=
      ⟨cp 0 (by decide), cp 1 (by decide), cp 2 (by decide), cp 3 (by decide), cp 4 (by decide)⟩
  · have := V.stk; omega
  · rw [c0]; exact al 704 (by decide) (by decide)
  · rw [c0]; exact .inl (rd 704 (by decide) _ (by decide) (by decide))
  · rw [c0]
    have hE : EVecAtH m1 (spOf R0 + 704#64) (B.mid.w.map Model.limbs) wb :=
      evec_keep h.kept.weights.1 (ag1.hk (c := 704) (by decide) ⟨nW _ (by decide), nW _ (by decide),
      nW _ (by decide)⟩) (ag1.blk (inB wb fun b hb => by simp [bpOwn, clOwn, hb]))
    simpa [EVecAtH, PVecAtH, VecAtH] using hE
  · exact fun b hb => ⟨inB wb (fun b hb => by simp [bpOwn, clOwn, hb]) b hb,
      (allocAt_block hA1 (inB wb (fun b hb => by simp [bpOwn, clOwn, hb]) b hb)).2.2⟩
  · rw [c1]; exact al 800 (by decide) (by decide)
  · rw [c1]; exact .inl (rd 800 (by decide) _ (by decide) (by decide))
  · rw [c1]; exact (wd' 800 0 (by decide) (nW _ (by decide))).trans (congrArg Prod.fst h.share.mi)
  · rw [c1]; exact (wd' 800 8 (by decide) (nW _ (by decide))).trans (congrArg Prod.snd h.share.mi)
  · rw [c2]; exact al 752 (by decide) (by decide)
  · rw [c2]; exact .inl (rd 752 (by decide) _ (by decide) (by decide))
  · rw [c2]
    have hE : EVecAtH m1 (spOf R0 + 752#64) (B.mid.mem.map Model.limbs) bm :=
      evec_keep h.memory.1 (ag1.hk (c := 752) (by decide) ⟨nW _ (by decide), nW _ (by decide),
      nW _ (by decide)⟩) (ag1.blk (inB bm fun b hb => by simp [bpOwn, clOwn, hb]))
    simpa [EVecAtH, PVecAtH, VecAtH] using hE
  · exact fun b hb => ⟨inB bm (fun b hb => by simp [bpOwn, clOwn, hb]) b hb,
      (allocAt_block hA1 (inB bm (fun b hb => by simp [bpOwn, clOwn, hb]) b hb)).2.2⟩
  · rw [c3]; exact al 816 (by decide) (by decide)
  · rw [c3]; exact .inl (rd 816 (by decide) _ (by decide) (by decide))
  · rw [c3]; exact (wd' 816 0 (by decide) (nW _ (by decide))).trans (congrArg Prod.fst h.share.bi)
  · rw [c3]; exact (wd' 816 8 (by decide) (nW _ (by decide))).trans (congrArg Prod.snd h.share.bi)
  · rw [c4]; exact al 832 (by decide) (by decide)
  · rw [c4]; exact .inl (rd 832 (by decide) _ (by decide) (by decide))
  · rw [c4]; exact (wd' 832 0 (by decide) (nW _ (by decide))).trans (congrArg Prod.fst h.share.share)
  · rw [c4]; exact (wd' 832 8 (by decide) (nW _ (by decide))).trans (congrArg Prod.snd h.share.share)
  · exact b31_gpow0.symm
  · exact ⟨g, hA1, by simp, hτg⟩
  · intro fr st r' m' hS hacc
    refine V.hstop fr st r' m' ⟨hS.1, hS.2.imp (fun hr => stop_room hr hτ ?_) fun hF => b31_fail h.model (.inl hF)⟩
      hacc
    have := b31_spent15 l bc
    have := spentTo_le l bc (k := 15) (by decide)
    simp only [frameworkP, fwA] at *
    omega
  -- `closure 2`'s writes
  have k12 : ∀ c, (c < 0x3c0 ∨ (0x3d8 ≤ c ∧ c < 0x5d0)) → m2.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc => hret2_14 _ fun hw => by
    have e := V.frame_toNat (c := c) (by omega)
    rcases heapW_split hw with h' | ⟨h1, h2⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
      exact notStep_frame hspL (Nat.le_refl _) (by omega) h'
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 960) (by decide)]
        at h1 h2
      omega
  have hf12 : FrameW (fun x => StepW env live (spOf R0) x ∨ FS R0 Wr x) m1 m2 := fun a ha => hret2_14 a fun hw => by
    refine ha ?_
    rcases heapW_split hw with h' | ⟨h1, h2⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
      exact .inl h'
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 960) (by decide)]
        at h1 h2
      exact .inr (b31_fsI (lo := 960) (hi := 984) h1 (by omega) (by decide) (by decide))
  have hf02 : FrameW (fun x => StepW env live (spOf R0) x ∨ FS R0 Wr x) m m2 :=
    (hf01.mono fun x hx => hx.imp_left .inl).trans hf12 fun _ h' => h'

  obtain ⟨g2, lv2, hA2, hPR, v, hv, b0, rfl, -, hev, hcap⟩ := hret2_16
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at hev hcap
  refine hk _ _ m2 b0 v ⟨Vx.gh_run V (gh_init h) hA (fun _ h' => h') (fun _ h' => h') hl0 (fun _ h' => h') hf02
    (HeapAt.call H1 ⟨g, hA1, by simp, hτg⟩ hτ hA2 hPR rfl) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x21 ..)
    (Tactic.rf_get_x22 ..) (Tactic.rf_get_x26 ..), ⟨hev, by simpa [GenF.Layouts.Vec.cap] using hcap, hv⟩, ?_, ?_,
    ?_, Tactic.rf_get_x23 ..⟩ (by rw [hret2_17, hret1_18]; simp only [MachineState.code_setMem]; exact hcd)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [k12 _ (by decide), k01 _ (by decide)]
      simp (disch := decide) only [b31_gs_ne, MachineState.getMem_setMem_eq]
  · rw [Tactic.rf_get_x9, Tactic.rf_get_x20, h.hd.lb, b31_exp hlb, b31_gpow]
    simp [fwPc]
  · rw [Tactic.rf_get_x24]; exact h.mf_lo.trans (congrArg Prod.fst h.fin.mf)

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.B31.Vx.b31_r1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.b31_r1

end Rv64mc.ProofF.Bus.VerifyBusBalance.B31
