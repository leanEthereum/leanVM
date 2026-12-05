/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Pull

  **Part B31 of `verify_bus_balance`, its second run** (wave B2), labels 2699 to 2716: the push fingerprints moved
  out of closure 2's output slot, then closure 2 again for the pull side's fingerprints, its `pc` the generator's
  power `pow` left in `x9`, `x20`.

  ## Main results

  * `Vx.b31_r2`: `S1` to `S2`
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

set_option maxHeartbeats 450000 in -- one executor run: the fingerprints' moves and closure 2's call
set_option rv_sym.heap true in
set_option linter.unusedSimpArgs false in
/-- **Labels 2699 to 2716**: the push fingerprints moved to `sp + 0x508`, closure 2 for the pull side (`pc` from
`pow`, `memory_final` and `bytecode_final`), to `S2`; its allocator stop or a fingerprint's failure halts. -/
theorem Vx.b31_r2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nF : Nat}
    (hFw : FrameworkC env p L.closure2.idx nF) (hnF : 0x5d0 + nF ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {b0 : List Hole} {fp0 : List E}
    (h : S1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC b0 fp0)
    (hk : ∀ live' regs' m' b1 fp1, S2 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC
      regsC mC b0 b1 fp0 fp1 → Run p i Q ret top rest m0 5434 regs' m') :
    Run p i Q ret top rest m0 5398 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  obtain ⟨hsC, hoC, hown, hl0⟩ := h.g.sub
  obtain ⟨τ0', ⟨g, hA, -, -⟩, -⟩ := h.g.heap.budget
  have hspL : env.stackLimit.toNat ≤ (spOf R0).toNat := by omega
  have nW : ∀ c, (c ≠ 0x68 ∧ c ≠ 0x128 ∧ c ≠ 0x130 ∧ c ≤ 0x360) → ¬ Wr c := fun c hc hw => by
    unfold Wr at hw; omega
  have al : ∀ c, c < 0x5d0 → c % 8 = 0 → (spOf R0 + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c hc h8 => by
    rw [V.frame_toNat hc]; omega
  have rd : ∀ c, c + 8 ≤ 0x5d0 → ∀ n, n ≤ 24 → c + n ≤ 0x5d0 →
      (spOf R0).toNat ≤ (spOf R0 + BitVec.ofNat 64 c).toNat ∧
        (spOf R0 + BitVec.ofNat 64 c).toNat + n ≤ 3221225472 := fun c hc n hn hcn => by
    rw [V.frame_toNat (by omega)]; omega
  obtain ⟨M1, hM1⟩ : ∃ M1 : MachineState, M1 = ((m.setMem (spOf R0 + 1288#64) (m.getMem (spOf R0 + 960#64))).setMem
      (spOf R0 + 1296#64) (m.getMem (spOf R0 + 968#64))).setMem (spOf R0 + 1304#64) (m.getMem (spOf R0 + 976#64)) :=
    ⟨_, rfl⟩
  have hfS : FrameW (FS R0 Wr) m M1 := by
    rw [hM1]
    iterate 3 refine FrameW.setMem ?_ (Vx.b31_fs V (by decide) (by decide))
    exact FrameW.refl _ _
  have kS : ∀ c, c < 0x5d0 → (c < 0x508 ∨ 0x520 ≤ c) → M1.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' => by
    rw [hM1, Vx.b31_rd_ne V hc (d := 1304) (by decide) (by omega), Vx.b31_rd_ne V hc (d := 1296) (by decide)
      (by omega), Vx.b31_rd_ne V hc (d := 1288) (by decide) (by omega)]
  have F1 : Fr env live0 R0 m0 regs M1 := V.fr_keep (regs' := regs) h.g.fr hfS (fun x ⟨c, _, hc, he⟩ =>
    .inr (.inl ⟨by omega, by omega⟩)) hl0 (Nat.le_refl _) h.g.fr.sp
  have H1 := b31_heapFr h.g.heap hfS fun x ⟨c, _, _, he⟩ => by omega
  obtain ⟨τ, ⟨g1, hA1, -, hτg⟩, hτ⟩ := H1.budget
  have ag1 : Agr R0 liveC Wr mC M1 := Vx.gh_agr V h.g hA (hfS.mono fun x hx => .inr hx)
  have wd' : ∀ c o, c + o < 0x5d0 → ¬ Wr (c + o) →
      M1.getMem (spOf R0 + BitVec.ofNat 64 c + BitVec.ofNat 64 o) = mC.getMem (spOf R0 + BitVec.ofNat 64 (c + o)) :=
    fun c o hc hw => by rw [ofNat_add2]; exact ag1.word hc hw
  have cp : ∀ k, k < 5 → M1.getMem (spOf R0 + 872#64 + BitVec.ofNat 64 (8 * k)) =
      spOf R0 + BitVec.ofNat 64 ([704, 800, 752, 816, 832].getD k 0) := by
    intro k hk
    rw [BitVec.add_assoc, show (872#64 : Word) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (872 + 8 * k) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add], kS _ (by omega) (by omega)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · exact h.caps.1
    · exact h.caps.2.1
    · exact h.caps.2.2.1
    · exact h.caps.2.2.2.1
    · exact h.caps.2.2.2.2
  have inC : ∀ X : List Hole, (∀ b ∈ X, b ∈ bpOwn bL wb bp bm bk bb R0 mC) → ∀ b ∈ X, b ∈ live :=
    fun X hX b hb => hsC b (hoC b (hX b hb))
  have hR : regs .x2 = top + 18446744073709550128#64 := h.g.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5434] with [hL, hnF] using [hFw B.mid.w B.mid.mem wb bm (B.mid.mi l) (B.mid.bi l) B.sh
    (Model.gpowRust ((1#64 <<< (l.logBytecode % 64)) - 1#64)) B.mid.mf B.mid.bf live [] τ]
  all_goals subst hP
  all_goals try simp only [Vx.b31_top V, BitVec.reduceAdd, BitVec.add_zero, cap,
    updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11,
    Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16,
    Tactic.rf_get_x17] at ⊢
  all_goals try simp only [← hM1] at ⊢
  · have := V.stk; omega
  · exact V.static F1.frame
  · rw [cp 0 (by decide)]; exact al 704 (by decide) (by decide)
  · rw [cp 0 (by decide)]; exact .inl (rd 704 (by decide) _ (by decide) (by decide))
  · rw [cp 0 (by decide)]
    have hE : EVecAtH _ (spOf R0 + 704#64) (B.mid.w.map Model.limbs) wb :=
      evec_keep h.g.h.kept.weights.1 (ag1.hk (c := 704) (by decide) ⟨nW _ (by decide), nW _ (by decide),
        nW _ (by decide)⟩) (ag1.blk (fun b hb => hoC b (by simp [bpOwn, clOwn, hb])))
    simpa [EVecAtH, PVecAtH, VecAtH] using hE
  · exact fun b hb => ⟨inC wb (fun b hb => by simp [bpOwn, clOwn, hb]) b hb,
      (allocAt_block hA1 (inC wb (fun b hb => by simp [bpOwn, clOwn, hb]) b hb)).2.2⟩
  · rw [cp 1 (by decide)]; exact al 800 (by decide) (by decide)
  · rw [cp 1 (by decide)]; exact .inl (rd 800 (by decide) _ (by decide) (by decide))
  · rw [cp 1 (by decide)]; exact (ag1.word (c := 800) (by decide) (nW _ (by decide))).trans (congrArg Prod.fst
      h.g.h.share.mi)
  · rw [cp 1 (by decide)]; exact (wd' 800 8 (by decide) (nW _ (by decide))).trans (congrArg Prod.snd h.g.h.share.mi)
  · rw [cp 2 (by decide)]; exact al 752 (by decide) (by decide)
  · rw [cp 2 (by decide)]; exact .inl (rd 752 (by decide) _ (by decide) (by decide))
  · rw [cp 2 (by decide)]
    have hE : EVecAtH _ (spOf R0 + 752#64) (B.mid.mem.map Model.limbs) bm :=
      evec_keep h.g.h.memory.1 (ag1.hk (c := 752) (by decide) ⟨nW _ (by decide), nW _ (by decide),
        nW _ (by decide)⟩) (ag1.blk (fun b hb => hoC b (by simp [bpOwn, clOwn, hb])))
    simpa [EVecAtH, PVecAtH, VecAtH] using hE
  · exact fun b hb => ⟨inC bm (fun b hb => by simp [bpOwn, clOwn, hb]) b hb,
      (allocAt_block hA1 (inC bm (fun b hb => by simp [bpOwn, clOwn, hb]) b hb)).2.2⟩
  · rw [cp 3 (by decide)]; exact al 816 (by decide) (by decide)
  · rw [cp 3 (by decide)]; exact .inl (rd 816 (by decide) _ (by decide) (by decide))
  · rw [cp 3 (by decide)]; exact (ag1.word (c := 816) (by decide) (nW _ (by decide))).trans (congrArg Prod.fst
      h.g.h.share.bi)
  · rw [cp 3 (by decide)]; exact (wd' 816 8 (by decide) (nW _ (by decide))).trans (congrArg Prod.snd h.g.h.share.bi)
  · rw [cp 4 (by decide)]; exact al 832 (by decide) (by decide)
  · rw [cp 4 (by decide)]; exact .inl (rd 832 (by decide) _ (by decide) (by decide))
  · rw [cp 4 (by decide)]; exact (ag1.word (c := 832) (by decide) (nW _ (by decide))).trans (congrArg Prod.fst
      h.g.h.share.share)
  · rw [cp 4 (by decide)]; exact (wd' 832 8 (by decide) (nW _ (by decide))).trans (congrArg Prod.snd h.g.h.share.share)
  · have e := h.pc; simp only [fwPc] at e; exact e
  · rw [h.mf, h.g.agr.word (c := 488) (by decide) (nW _ (by decide))]
    exact Prod.ext rfl (congrArg Prod.snd h.g.h.fin.mf :)
  · rw [h.g.agr.word (c := 496) (by decide) (nW _ (by decide)),
      h.g.agr.word (c := 504) (by decide) (nW _ (by decide))]
    exact h.g.h.fin.bf
  · exact ⟨g1, hA1, by simp, hτg⟩
  · intro fr st r' m' hS hacc
    refine V.hstop fr st r' m' ⟨hS.1, hS.2.imp (fun hr => stop_room hr hτ ?_) fun hF => b31_fail h.g.h.model
      (.inr hF)⟩ hacc
    have := b31_spent15 l bc
    have := spentTo_le l bc (k := 15) (by decide)
    simp only [frameworkP, fwA] at *
    omega
  simp only [Vx.b31_top V, BitVec.reduceAdd, BitVec.add_zero, cap,
    updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11,
    Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16,
    Tactic.rf_get_x17, ← hM1] at hret1_14 hret1_16 hret1_17 hret1_4 hret1_5
  have k12 := fun c (hc : c < 0x520 ∨ (0x538 ≤ c ∧ c < 0x5d0)) => hret1_14 (spOf R0 + BitVec.ofNat 64 c) fun hw => by
    have e := V.frame_toNat (c := c) (by omega)
    rcases heapW_split hw with h' | ⟨h1, h2⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
      exact notStep_frame hspL (Nat.le_refl _) (by omega) h'
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 1312) (by decide)]
        at h1 h2
      omega
  have hf12 : FrameW (fun x => StepW env live (spOf R0) x ∨ FS R0 Wr x) _ m1 := fun a ha => hret1_14 a fun hw => by
    refine ha ?_
    rcases heapW_split hw with h' | ⟨h1, h2⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
      exact .inl h'
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 1312) (by decide)]
        at h1 h2
      exact .inr (b31_fsI (lo := 1312) (hi := 1336) h1 (by omega) (by decide) (by decide))
  have hf02 : FrameW (fun x => StepW env live (spOf R0) x ∨ FS R0 Wr x) m m1 :=
    (hfS.mono fun x hx => .inr hx).trans hf12 fun _ h' => h'
  have ag2 : Agr R0 live Wr m m1 := Vx.b31_agr V hA (fun _ h' => h') (Nat.le_refl _) hf02
  obtain ⟨g2, lv2, hA2, hPR, v, hv, b1, rfl, -, hev, hcap⟩ := hret1_16
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at hev hcap
  have HH := HeapAt.call H1 ⟨g1, hA1, by simp, hτg⟩ hτ hA2 hPR rfl
  have e : ∀ r mm, spentTo l bc 14 + fwA + frameworkP r mm = spentTo l bc 14 + 2 * fwA := fun r mm => by
    simp only [frameworkP, fwA]; omega
  rw [e, List.append_assoc] at HH
  refine hk _ _ m1 b1 v ⟨Vx.gh_run V h.g hA (fun _ h' => h') hsC hl0 (fun _ h' => h') hf02 HH (Tactic.rf_get_x2 ..)
    (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x26 ..), ⟨?_, ?_, h.fw.2.2⟩,
    ⟨hev, by simpa [GenF.Layouts.Vec.cap] using hcap, hv⟩, ⟨?_, ?_⟩, ?_⟩
    (by rw [hret1_17, hM1]; simp only [MachineState.code_setMem]; exact hcd)
  · refine EVecAtH.move h.fw.1 (fun o ho => ?_) (ag2.blk hown)
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl | rfl <;>
    · rw [ofNat_add2, ofNat_add2, k12 _ (by decide)]
      simp (disch := decide) only [hM1, Nat.reduceAdd, b31_gs_ne, MachineState.getMem_setMem_eq]
  · rw [k12 1288 (by decide)]
    simp (disch := decide) only [hM1, b31_gs_ne, MachineState.getMem_setMem_eq]
    exact h.fw.2.1
  · rw [Tactic.rf_get_x18]; exact h.g.agr.word (c := 712) (by decide) (nW _ (by decide))
  · rw [Tactic.rf_get_x19]; exact h.g.agr.word (c := 720) (by decide) (nW _ (by decide))
  · rw [Tactic.rf_get_x23]; exact h.x23

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.B31.Vx.b31_r2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.b31_r2

end Rv64mc.ProofF.Bus.VerifyBusBalance.B31
