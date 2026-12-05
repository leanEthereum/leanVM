/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Forms

  **Part B31 of `verify_bus_balance`, its fourth run** (wave B2), labels 2742 to 2747: `from_elem<Vec<Form>>`
  consuming the row into `forms = vec![row; tables.len()]`.

  ## Main results

  * `Vx.b31_r4`: `S3` to `S4`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Base

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.B31

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.FromElemForms Rv64mc.ProofF.Shared.Contracts

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

set_option rv_sym.heap true in
set_option linter.unusedSimpArgs false in
/-- **Labels 2742 to 2747**: `|tables|` at `sp + 0x130`, `from_elem<Vec<Form>>` consuming the row into `forms0 l`
at `sp + 0x3a8`, to `S4`; its allocator stop halts. -/
theorem Vx.b31_r4 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hS : FromElemFormsC env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx nS) (hnS : 0x5d0 + nS ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {b0 b1 : List Hole} {fp0 fp1 : List E} {rb : Hole}
    (h : S3 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC b0 b1 fp0 fp1 rb)
    (hk : ∀ live' regs' m' bfm, S4 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC
      regsC mC b0 b1 fp0 fp1 bfm → Run p i Q ret top rest m0 5496 regs' m') :
    Run p i Q ret top rest m0 5484 regs m := by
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
  have hnd : (bpOwn bL wb bp bm bk bb R0 mC ++ (b0 ++ b1 ++ [rb]) ++ live0).Nodup :=
    h.g.heap.perm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hnr : ∀ b, (b ∈ bpOwn bL wb bp bm bk bb R0 mC ∨ b ∈ b0 ++ b1 ∨ b ∈ live0) → b ≠ rb := fun b hb =>
    b31_ne_rb hnd hb
  obtain ⟨htl, htb⟩ := Vx.b31_tables V
  have hv : m.getMem (regs .x21 + 16#64) = BitVec.ofNat 64 l.tables.length := by
    rw [h.g.x21, ← htl]; exact V.lay_word h.g.fr.frame (c := 16) (by decide)
  have htl64 : l.tables.length < 2 ^ 64 := by omega
  obtain ⟨M1, hM1⟩ : ∃ M1 : MachineState, M1 = m.setMem (spOf R0 + 304#64) (BitVec.ofNat 64 l.tables.length) :=
    ⟨_, rfl⟩
  have hfS : FrameW (FS R0 Wr) m M1 := by
    rw [hM1]
    exact (FrameW.refl _ _).setMem ⟨0x130, .inr (.inr (.inl rfl)), by decide, V.frame_toNat (by decide)⟩
  have F1 : Fr env live0 R0 m0 regs M1 := V.fr_keep (regs' := regs) h.g.fr hfS (fun x ⟨c, _, hc, he⟩ =>
    .inr (.inl ⟨by omega, by omega⟩)) hl0 (Nat.le_refl _) h.g.fr.sp
  have H1 := b31_heapFr h.g.heap hfS fun x ⟨c, _, _, he⟩ => by omega
  obtain ⟨τ, ⟨g1, hA1, -, hτg⟩, hτ⟩ := H1.budget
  have ag1 : Agr R0 live Wr m M1 := Vx.b31_agr V hA (fun _ h' => h') (Nat.le_refl _) (hfS.mono fun x hx => .inr hx)
  have kS : ∀ c, c < 0x5d0 → c ≠ 0x130 → M1.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' => by
    rw [hM1, Vx.b31_rd_ne V hc (d := 304) (by decide) hc']
  have hrb : rb ∈ live := hown rb (by simp)
  have hrow1 : FormsAtH M1 (spOf R0 + 0x508#64) (List.replicate 3 {}) [rb] :=
    forms_keep h.row.1 (fun o ho => by
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons,
        List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;>
      · rw [ofNat_add2]; exact kS _ (by decide) (by decide)) (ag1.blk fun b hb => by simp at hb; exact hb ▸ hrb)
  have hR : regs .x2 = top + 18446744073709550128#64 := h.g.fr.sp.trans V.sp_eq
  have hR : regs .x2 = top + 18446744073709550128#64 := h.g.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5496] with [hL, hnS] using [hS (List.replicate 3 {}) [rb] live [rb] τ]
  all_goals subst hP
  all_goals try simp only [Vx.b31_top V, BitVec.reduceAdd, BitVec.add_zero, hv, ← hM1] at ⊢
  · rw [h.g.x21]; exact (V.lay_win (c := 16) (by decide) (by decide)).1
  · rw [h.g.x21]; exact (V.lay_win (c := 16) (by decide) (by decide)).2
  · have := V.stk; omega
  · exact V.static F1.frame
  · simp
  · have r0 : M1.getMem (spOf R0 + 1288#64) = m.getMem (spOf R0 + 1288#64) := kS 1288 (by decide) (by decide)
    have r8 : M1.getMem (spOf R0 + 1288#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = m.getMem (spOf R0 + 1296#64) := by
      rw [ofNat_add2]; exact kS 1296 (by decide) (by decide)
    have r16 : M1.getMem (spOf R0 + 1288#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len) =
        m.getMem (spOf R0 + 1304#64) := by
      rw [ofNat_add2]; exact kS 1304 (by decide) (by decide)
    simpa [FormsAtH, VecAtH, r0, r8, r16] using hrow1
  · simp
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl64]; simp only [GenF.Layouts.Vec.byteSize]; omega
  · exact ⟨g1, hA1, by simpa using hrb, hτg⟩
  · intro fr st r' m' hS' hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x12, hv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htl64, List.length_replicate] at hS'
    refine V.hstop fr st r' m' ⟨hS'.1, .inl (stop_room hS'.2 hτ ?_)⟩ hacc
    have := b31_spent17 l bc
    have := spentTo_le l bc (k := 17) (by decide)
    omega
  simp only [Vx.b31_top V, BitVec.reduceAdd, BitVec.add_zero, ← hM1, updReg_apply, reduceCtorEq, ite_false,
    Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, hv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt htl64, List.length_replicate] at hret1_14 hret1_16 hret1_17
  have hsub : ∀ b ∈ live.filter (fun b => decide (b ∉ [rb])), b ∈ live := fun b hb => (List.mem_filter.1 hb).1
  have inF : ∀ b, b ∈ live → b ≠ rb → b ∈ live.filter (fun b => decide (b ∉ [rb])) := fun b hb hne =>
    List.mem_filter.2 ⟨hb, by simpa using hne⟩
  have k12 := fun c (hc : c < 0x3a8 ∨ (0x3c0 ≤ c ∧ c < 0x5d0)) => hret1_14 (spOf R0 + BitVec.ofNat 64 c) fun hw => by
    have e := V.frame_toNat (c := c) (by omega)
    rcases b31_heapW hw with h' | ⟨h1, h2⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
      exact notStep_frame hspL (Nat.le_refl _) (by omega) h'
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 936) (by decide)]
        at h1 h2
      omega
  have hf12 : FrameW (fun x => StepW env (live.filter (fun b => decide (b ∉ [rb]))) (spOf R0) x ∨ FS R0 Wr x) M1
      m1 := fun a ha => hret1_14 a fun hw => by
    refine ha ?_
    rcases b31_heapW hw with h' | ⟨h1, h2⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
      exact .inl h'
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, V.frame_toNat (c := 936) (by decide)]
        at h1 h2
      exact .inr (b31_fsI (lo := 936) (hi := 960) h1 (by omega) (by decide) (by decide))
  have hf02 : FrameW (fun x => StepW env (live.filter (fun b => decide (b ∉ [rb]))) (spOf R0) x ∨ FS R0 Wr x) m
      m1 := (hfS.mono fun x hx => .inr hx).trans hf12 fun _ h' => h'
  have ag2 := Vx.b31_agr V hA hsub (Nat.le_refl _) hf02
  obtain ⟨g2, lv2, hA2, hPR, bfm, hfb, hfv, -, -, hcap, -, hterm⟩ := hret1_16
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl64] at hfv hcap hterm
  rw [← List.append_assoc (bpOwn bL wb bp bm bk bb R0 mC) (b0 ++ b1) [rb]] at H1
  have HH := b31_consume H1 ⟨g1, hA1, by simpa using hrb, hτg⟩ hτ hA2 hPR hfb
  rw [List.append_assoc, Nat.add_assoc] at HH
  have hb01 : ∀ b ∈ b0 ++ b1, b ∈ live.filter (fun b => decide (b ∉ [rb])) := fun b hb =>
    inF b (hown b (List.mem_append_left _ hb)) (hnr b (.inr (.inl hb)))
  have kk : ∀ c, c < 0x3a8 ∨ (0x3c0 ≤ c ∧ c < 0x5d0) → c ≠ 0x130 →
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' =>
    (k12 c hc).trans (kS c (by omega) hc')
  have hk3 : ∀ c, c + 24 ≤ 0x3a8 ∨ (0x3c0 ≤ c ∧ c + 24 ≤ 0x5d0) → c ≠ 0x130 → c + 8 ≠ 0x130 → c + 16 ≠ 0x130 →
      HK m m1 (spOf R0 + BitVec.ofNat 64 c) := fun c hc h1 h2 h3 o ho => by
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons,
      List.not_mem_nil, or_false] at ho
    rw [ofNat_add2]
    rcases ho with rfl | rfl | rfl
    · exact kk _ (by omega) (by omega)
    · exact kk _ (by omega) (by omega)
    · exact kk _ (by omega) (by omega)
  refine hk _ _ m1 bfm ⟨Vx.gh_run V h.g hA hsub (fun b hb => ?_) (fun b hb => inF b (hl0 b hb)
    (hnr b (.inr (.inr hb)))) (fun _ h' => h') hf02 HH (Tactic.rf_get_x2 ..) (Tactic.rf_get_x21 ..)
    (Tactic.rf_get_x22 ..) (Tactic.rf_get_x26 ..),
    ⟨⟨evec_keep h.fps.fw0.1 (hk3 0x3d0 (by decide) (by decide) (by decide) (by decide))
        (ag2.blk fun b hb => hb01 b (List.mem_append_left _ hb)),
      (kk 0x3d0 (by decide) (by decide)).trans h.fps.fw0.2.1, h.fps.fw0.2.2⟩,
     ⟨evec_keep h.fps.fw1.1 (hk3 0x420 (by decide) (by decide) (by decide) (by decide))
        (ag2.blk fun b hb => hb01 b (List.mem_append_right _ hb)),
      (kk 0x420 (by decide) (by decide)).trans h.fps.fw1.2.1, h.fps.fw1.2.2⟩,
     ⟨(kk 0x390 (by decide) (by decide)).trans h.fps.totals.1, (kk 0x398 (by decide) (by decide)).trans
        h.fps.totals.2.1, (kk 0x3a0 (by decide) (by decide)).trans h.fps.totals.2.2⟩⟩,
    ⟨⟨hfv, fun b hb => hfb.1.symm.subset (List.mem_append_left _ hb), by simpa [GenF.Layouts.Vec.cap] using hcap⟩,
      ?_⟩, ?_, ⟨by rw [Tactic.rf_get_x8]; exact h.w.1, by rw [Tactic.rf_get_x9]; exact h.w.2⟩,
    ⟨by rw [Tactic.rf_get_x18]; exact h.w0.1, by rw [Tactic.rf_get_x19]; exact h.w0.2⟩,
    by rw [Tactic.rf_get_x20]; exact h.x20, by rw [Tactic.rf_get_x23]; exact h.x23⟩
    (by rw [hret1_17, hM1]; simp only [MachineState.code_setMem]; exact hcd)
  · rcases List.mem_append.1 (h.g.h.heap.perm.subset hb) with h' | h'
    · exact inF b (hsC b hb) (hnr b (.inl h'))
    · exact inF b (hsC b hb) (hnr b (.inr (.inr h')))
  · show FormCapsAt m1 _ (List.replicate l.tables.length (List.replicate 3 0))
    intro i hi j hj
    simp only [List.length_replicate, List.getElem_replicate] at hi hj ⊢
    have ht := hterm i hi j hj
    have hlast : M1.getMem (M1.getMem (spOf R0 + 1288#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
        BitVec.ofNat 64 (GenF.Layouts.Form.byteSize * j) +
        BitVec.ofNat 64 (GenF.Layouts.Form.terms + GenF.Layouts.Vec.cap)) = 0#64 := by
      have r := b31_vecRd h.row.1 (k := j) (o := 0) (by simpa using hj) (by decide) (ag1.blk fun b hb => by
        simp at hb; exact hb ▸ hrb)
      have e8 : M1.getMem (spOf R0 + 1288#64 + 8#64) = m.getMem (spOf R0 + 1288#64 + 8#64) := by
        rw [BitVec.add_assoc]; exact kS 1296 (by decide) (by decide)
      have hz := h.row.2.2 j hj
      simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Form.byteSize, GenF.Layouts.Form.terms,
        GenF.Layouts.Vec.cap, Nat.add_zero, BitVec.add_zero] at r ⊢
      rw [e8, r, BitVec.add_assoc]
      exact hz
    rw [hlast] at ht
    simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.byteSize, GenF.Layouts.Form.byteSize,
      GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, Nat.add_zero, BitVec.add_zero] at ht
    exact ht.trans (by split <;> rfl)
  · rw [k12 304 (by decide), hM1, MachineState.getMem_setMem_eq]

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.B31.Vx.b31_r4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.b31_r4

end Rv64mc.ProofF.Bus.VerifyBusBalance.B31
