/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Row

  **Part B31 of `verify_bus_balance`, its third run** (wave B2), labels 2717 to 2741: both fingerprints into the
  side records, the empty totals, and `from_elem<Form>` for one table's row of three empty forms.

  ## Main results

  * `Vx.b31_r3`: `S2` to `S3`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Base

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.B31

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.FromElemForm Rv64mc.ProofF.Shared.Contracts

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

set_option rv_sym.heap true in
set_option linter.unusedSimpArgs false in
/-- **Labels 2717 to 2741**: the fingerprints into the records at `sp + 0x3d0` and `sp + 0x420`, the empty totals,
`from_elem<Form>` for the row `vec![Form::default(); 3]`, to `S3`; its allocator stop halts. -/
theorem Vx.b31_r3 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nE : Nat}
    (hE : FromElemFormC env p L.form_AsSpecFromElem_FromElemGlobal.idx nE) (hnE : 0x5d0 + nE ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {b0 b1 : List Hole} {fp0 fp1 : List E}
    (h : S2 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC b0 b1 fp0 fp1)
    (hk : ∀ live' regs' m' rb, S3 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC
      regsC mC b0 b1 fp0 fp1 rb → Run p i Q ret top rest m0 5484 regs' m') :
    Run p i Q ret top rest m0 5434 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  obtain ⟨hsC, hoC, hown, hl0⟩ := h.g.sub
  obtain ⟨-, ⟨g, hA, -, -⟩, -⟩ := h.g.heap.budget
  have hspL : env.stackLimit.toNat ≤ (spOf R0).toNat := by omega
  have nW : ∀ c, (c ≠ 0x68 ∧ c ≠ 0x128 ∧ c ≠ 0x130 ∧ c ≤ 0x360) → ¬ Wr c := fun c hc hw => by
    unfold Wr at hw; omega
  obtain ⟨M1, hM1⟩ : ∃ M1 : MachineState, M1 = ((((((((((((m.setMem (spOf R0 + 1056#64) (m.getMem (spOf R0 +
      1312#64))).setMem (spOf R0 + 1064#64) (m.getMem (spOf R0 + 1320#64))).setMem (spOf R0 + 1072#64) (m.getMem (spOf
      R0 + 1328#64))).setMem (spOf R0 + 976#64) (m.getMem (spOf R0 + 1288#64))).setMem (spOf R0 + 984#64) (m.getMem
      (spOf R0 + 1296#64))).setMem (spOf R0 + 992#64) (m.getMem (spOf R0 + 1304#64))).setMem (spOf R0 + 912#64)
      (0#64)).setMem (spOf R0 + 920#64) (8#64)).setMem (spOf R0 + 928#64) (0#64)).setMem (spOf R0 + 1312#64)
      (0#64)).setMem (spOf R0 + 1320#64) (8#64)).setMem (spOf R0 + 1328#64) (0#64)) := ⟨_, rfl⟩
  have hfS : FrameW (FS R0 Wr) m M1 := by
    rw [hM1]
    iterate 12 refine FrameW.setMem ?_ (Vx.b31_fs V (by decide) (by decide))
    exact FrameW.refl _ _
  have F1 : Fr env live0 R0 m0 regs M1 := V.fr_keep (regs' := regs) h.g.fr hfS (fun x ⟨c, _, hc, he⟩ =>
    .inr (.inl ⟨by omega, by omega⟩)) hl0 (Nat.le_refl _) h.g.fr.sp
  have H1 := b31_heapFr h.g.heap hfS fun x ⟨c, _, _, he⟩ => by omega
  obtain ⟨τ, ⟨g1, hA1, -, hτg⟩, hτ⟩ := H1.budget
  have hR : regs .x2 = top + 18446744073709550128#64 := h.g.fr.sp.trans V.sp_eq
  subst hM1
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5484] with [hL, hnE] using [hE [] live [] τ]
  all_goals subst hP
  all_goals try simp only [Vx.b31_top V, BitVec.reduceAdd, BitVec.add_zero] at ⊢
  · have := V.stk; omega
  · exact V.static F1.frame
  · exact ⟨0, 8#64, [], [], rfl, rfl, rfl, Nat.le_refl _, by decide, by decide, .inl ⟨rfl, rfl⟩, rfl,
      fun k hk => absurd hk (by simp), rfl⟩
  · simp
  · exact ⟨g1, hA1, by simp, hτg⟩
  · intro fr st r' m' hS hacc
    refine V.hstop fr st r' m' ⟨hS.1, .inl (stop_room hS.2 hτ ?_)⟩ hacc
    have := b31_spent16 l bc
    have := spentTo_le l bc (k := 16) (by decide)
    simp only [fromElemFormP, fwA] at *
    omega
  simp only [Vx.b31_top V, BitVec.reduceAdd, BitVec.add_zero, updReg_apply, reduceCtorEq, ite_false,
    Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11] at hret1_14 hret1_16 hret1_17
  have k12 := fun c (hc : c < 0x508 ∨ (0x520 ≤ c ∧ c < 0x5d0)) => hret1_14 (spOf R0 + BitVec.ofNat 64 c) fun hw => by
    have e := V.frame_toNat (c := c) (by omega)
    rcases heapW_split hw with h' | ⟨h1, h2⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
      exact notStep_frame hspL (Nat.le_refl _) (by omega) h'
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 1288) (by decide)]
        at h1 h2
      omega
  have hf12 : FrameW (fun x => StepW env live (spOf R0) x ∨ FS R0 Wr x) _ m1 := fun a ha => hret1_14 a fun hw => by
    refine ha ?_
    rcases heapW_split hw with h' | ⟨h1, h2⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
      exact .inl h'
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 1288) (by decide)]
        at h1 h2
      exact .inr (b31_fsI (lo := 1288) (hi := 1312) h1 (by omega) (by decide) (by decide))
  have hf02 : FrameW (fun x => StepW env live (spOf R0) x ∨ FS R0 Wr x) m m1 :=
    (hfS.mono fun x hx => .inr hx).trans hf12 fun _ h' => h'
  have ag2 : Agr R0 live Wr m m1 := Vx.b31_agr V hA (fun _ h' => h') (Nat.le_refl _) hf02
  obtain ⟨g2, lv2, hA2, hPR, rb, rfl, -, hrow, hcap, hterm⟩ := hret1_16
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, Tactic.rf_get_x11] at hrow hcap hterm
  have HH := HeapAt.call (new := [rb]) H1 ⟨g1, hA1, by simp, hτg⟩ hτ hA2 hPR rfl
  have e : ∀ r mm, spentTo l bc 14 + 2 * fwA + fromElemFormP r mm =
      spentTo l bc 14 + (2 * fwA + alignSize (3 * GenF.Layouts.Form.byteSize)) := fun r mm => by
    simp only [fromElemFormP]; omega
  rw [e, List.append_assoc (bpOwn bL wb bp bm bk bb R0 mC)] at HH
  have rd : ∀ c, (c < 0x508 ∨ (0x520 ≤ c ∧ c < 0x5d0)) → ∀ v, ((((((((((((m.setMem (spOf R0 + 1056#64) (m.getMem (spOf
      R0 + 1312#64))).setMem (spOf R0 + 1064#64) (m.getMem (spOf R0 + 1320#64))).setMem (spOf R0 + 1072#64) (m.getMem
      (spOf R0 + 1328#64))).setMem (spOf R0 + 976#64) (m.getMem (spOf R0 + 1288#64))).setMem (spOf R0 + 984#64)
      (m.getMem (spOf R0 + 1296#64))).setMem (spOf R0 + 992#64) (m.getMem (spOf R0 + 1304#64))).setMem (spOf R0 +
      912#64) (0#64)).setMem (spOf R0 + 920#64) (8#64)).setMem (spOf R0 + 928#64) (0#64)).setMem (spOf R0 + 1312#64)
      (0#64)).setMem (spOf R0 + 1320#64) (8#64)).setMem (spOf R0 + 1328#64) (0#64)).getMem (spOf R0 + BitVec.ofNat 64
      c) = v →
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) = v := fun c hc v hv => (k12 c hc).trans hv
  refine hk _ _ m1 rb ⟨Vx.gh_run V h.g hA (fun _ h' => h') hsC hl0 (fun _ h' => h') hf02 HH (Tactic.rf_get_x2 ..)
    (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x26 ..), ⟨⟨?_, ?_, h.fw0.2.2⟩, ⟨?_, ?_, h.fw1.2.2⟩,
    ⟨?_, ?_, ?_⟩⟩, ⟨hrow, by simpa [GenF.Layouts.Vec.cap] using hcap, fun i hi => ?_⟩, ⟨?_, ?_⟩,
    ⟨by rw [Tactic.rf_get_x18]; exact h.w.1, by rw [Tactic.rf_get_x19]; exact h.w.2⟩,
    Tactic.rf_get_x20 .., by rw [Tactic.rf_get_x23]; exact h.x23⟩
    (by rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd)
  · refine EVecAtH.move h.fw0.1 (fun o ho => ?_) (ag2.blk fun b hb => hown b (List.mem_append_left _ hb))
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl | rfl <;>
    · rw [ofNat_add2, ofNat_add2, k12 _ (by decide)]
      simp (disch := decide) only [Nat.reduceAdd, b31_gs_ne, MachineState.getMem_setMem_eq]
  · rw [k12 976 (by decide)]
    simp (disch := decide) only [b31_gs_ne, MachineState.getMem_setMem_eq]
    exact h.fw0.2.1
  · refine EVecAtH.move h.fw1.1 (fun o ho => ?_) (ag2.blk fun b hb => hown b (List.mem_append_right _ hb))
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl | rfl <;>
    · rw [ofNat_add2, ofNat_add2, k12 _ (by decide)]
      simp (disch := decide) only [Nat.reduceAdd, b31_gs_ne, MachineState.getMem_setMem_eq]
  · rw [k12 1056 (by decide)]
    simp (disch := decide) only [b31_gs_ne, MachineState.getMem_setMem_eq]
    exact h.fw1.2.1
  · rw [k12 912 (by decide)]; simp (disch := decide) only [b31_gs_ne, MachineState.getMem_setMem_eq]
  · rw [k12 920 (by decide)]; simp (disch := decide) only [b31_gs_ne, MachineState.getMem_setMem_eq]
  · rw [k12 928 (by decide)]; simp (disch := decide) only [b31_gs_ne, MachineState.getMem_setMem_eq]
  · have := hterm i hi
    simp (disch := decide) only [GenF.Layouts.Vec.ptr, GenF.Layouts.Form.byteSize, GenF.Layouts.Form.terms,
      GenF.Layouts.Vec.cap, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, b31_gs_ne,
      MachineState.getMem_setMem_eq] at this
    exact this.trans (by split <;> rfl)
  · rw [Tactic.rf_get_x8]; exact h.g.agr.word (c := 712) (by decide) (nW _ (by decide))
  · rw [Tactic.rf_get_x9]; exact h.g.agr.word (c := 720) (by decide) (nW _ (by decide))

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.B31.Vx.b31_r3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.b31_r3

end Rv64mc.ProofF.Bus.VerifyBusBalance.B31
