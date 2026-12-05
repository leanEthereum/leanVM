/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideEv

  **Part B36's calls** (wave B2), labels 3253 to 3277: `block_form.evaluate(padding)` (its failure the contract's
  panic, `ev_fail`), then the product of the selector times the padding weight with the value plus one, as three
  `clmul` calls (Karatsuba; the reduction comes at 2886 to 2926), the form's length and buffer and the partial total's
  low word loaded; to label 3278.

  ## Main definitions

  * `PR`: the product's carry-less words and the partial total's low word, in the registers the reduction reads

  ## Main results

  * `Vx.b36_eval`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideEt

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.VerifyBusBalance.Bf (Core)
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.ProofF.Layout.FormEval (FormFail FormEvalC)
open Rv64mc.Spec.Field (lo128 hi128)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **The registers the reduction at 2886 reads**: the three carry-less products of `a` (the selector times the
padding weight) and `c` (the value plus one), the middle one of `a`'s and `c`'s summed halves, and the partial
total's low word. -/
def PR (a c : Word × Word) (pr : E) (r : Reg → Word) : Prop :=
  r .x8 = lo128 (Model.clmul a.1 c.1) ∧ r .x25 = hi128 (Model.clmul a.1 c.1) ∧
    r .x18 = lo128 (Model.clmul a.2 c.2) ∧ r .x21 = hi128 (Model.clmul a.2 c.2) ∧
    r .x24 = lo128 (Model.clmul (a.2 ^^^ a.1) (c.1 ^^^ c.2)) ∧
    r .x22 = hi128 (Model.clmul (a.2 ^^^ a.1) (c.1 ^^^ c.2)) ∧
    r .x20 = (Model.limbs pr).1

/-- `PR` read through registers that agree on its seven. -/
theorem PR.congr {a c : Word × Word} {pr : E} {r r' : Reg → Word} (h : PR a c pr r) (h8 : r' .x8 = r .x8)
    (h25 : r' .x25 = r .x25) (h18 : r' .x18 = r .x18) (h21 : r' .x21 = r .x21) (h24 : r' .x24 = r .x24)
    (h22 : r' .x22 = r .x22) (h20 : r' .x20 = r .x20) : PR a c pr r' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h
  exact ⟨h8.trans e1, h25.trans e2, h18.trans e3, h21.trans e4, h24.trans e5, h22.trans e6, h20.trans e7⟩

set_option maxHeartbeats 780000 in -- one executor run: the `Form::evaluate` call and three `clmul` calls
set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
/-- **Labels 3253 to 3277**: from `EvCall`, `Form::evaluate` (its failure the contract's panic) and the product's
three carry-less halves; to label 3278 with `Core` over the form's blocks, the form, its value not failing, `PR`,
the form's length in `x10`, its buffer in `x23` and the frame's words kept. -/
theorem Vx.b36_eval (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nF nC : Nat}
    (hFE : FormEvalC env p L.form_Evaluate.idx nF) (hnF : 0x5d0 + nF ≤ need)
    (hC : ClmulC env p L.clmul.idx nC) (hnC : 0x5d0 + nC ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {b : BusBlock}
    {fj : List (List Form)} {pr : E}
    (h : EvCall env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b
      fj pr)
    (hk : ∀ regs' m', Core env l bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k
        ts S (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
          (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
        (blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k))
          ((sideBlocks l k).drop (j + 1)) + alignSize (4 * GenF.Layouts.E.byteSize)) →
      FormAtH m' (spOf R0 + 0x520#64) (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) bfb →
      ¬ FormFail (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding →
      PR (Model.limbs (S.tsel.getD j 0 * Model.paddingWeightRust (B.mid.pt.take b.logRows) (BitVec.ofNat 64 b.rows)))
        ((Model.limbs (Model.formEvaluateRust (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
          (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding)).1 ^^^ 1#64,
          (Model.limbs (Model.formEvaluateRust (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
          (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding)).2) pr regs' →
      regs' .x10 = m'.getMem (spOf R0 + 0x530#64) → regs' .x23 = m'.getMem (spOf R0 + 0x528#64) →
      (∀ c, c < 0x5d0 → m'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c)) →
      Run p i Q ret top rest m0 6556 regs' m') :
    Run p i Q ret top rest m0 6506 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  have e530 : top + 18446744073709551456#64 = spOf R0 + 0x530#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e528 : top + 18446744073709551448#64 = spOf R0 + 0x528#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e198 : top + 18446744073709550536#64 = spOf R0 + 0x198#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have wS : ∀ c, c + 8 ≤ 0x5d0 → inWindow (spOf R0 + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    hw.stack (by rw [V.frame_toNat (by omega)]; omega) (by rw [V.frame_toNat (by omega)]; omega)
  obtain ⟨bs', hpre⟩ := h.pre
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6556] with [hL, hnF, hnC] using [hFE (Model.blockFormRust b
    (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1 (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2)
    (l.tables.getD b.owner default).padding bs', hC]
  all_goals subst hP
  all_goals try (rw [hspc]; have := V.stk; omega)
  · exact V.static h.fr.frame
  · have h' := hpre.2.1
    unfold Layout.FormEval.FormAtH VecAtH at h'
    simpa [GenF.Layouts.Form.terms] using h'
  · exact hpre.2.2.1
  · rw [← hR_1]; exact hpre.2.2.2.2.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11]; exact hpre.2.2.2.2.2
  · intro fr st r' m' hS hacc
    exact V.hstop fr st r' m' ⟨hS.1, .inr (ev_fail h.model h.block h.blk.2 hS.2)⟩ hacc
  have nS : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → ¬ StackW env (spOf R0) (fun _ => False) x := fun x hx hw' => by
    rcases hw' with ⟨-, h'⟩ | h'
    · omega
    · exact h'
  have hge : ∀ c, c < 0x5d0 → (spOf R0).toNat ≤ (spOf R0 + BitVec.ofNat 64 c).toNat := fun c hc => by
    rw [V.frame_toNat hc]; omega
  have f4 : FrameW (StackW env (spOf R0) fun _ => False) m m4 := by
    have g1 : FrameW (StackW env (spOf R0) fun _ => False) m m1 := by rw [V.sp_eq]; exact hret1_14
    have g2 : FrameW (StackW env (spOf R0) fun _ => False) m1 m2 := by rw [V.sp_eq]; exact hret2_14
    have g3 : FrameW (StackW env (spOf R0) fun _ => False) m2 m3 := by rw [V.sp_eq]; exact hret3_14
    have g4 : FrameW (StackW env (spOf R0) fun _ => False) m3 m4 := by rw [V.sp_eq]; exact hret4_14
    exact ((g1.trans g2 fun _ h => h).trans g3 fun _ h => h).trans g4 fun _ h => h
  have hcd4 : m4.code = m0.code := by rw [hret4_18, hret3_18, hret2_18, hret1_19]; exact hcd
  have fk : ∀ c, c < 0x5d0 → m4.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => f4 _ (nS _ (hge c hc))
  have hk3 := h.model.2.1
  have hmod := h.model.1
  have hlens := chkd_lens hmod.1
  have hfn := shp_blocksTo (l := l) (pt := B.mid.pt) (k := k) (sw := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1)
    (sb := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (S := S) (bl := sideBlocks l k)
    (shp_sidesTo hmod.2.2.2).1 (j + 1)
  have sc := shp_caps hfn (shp_capsTo l k (j + 1))
  obtain ⟨τ, g, hA, -, -⟩ := h.allocator
  have hbf : ∀ x ∈ bfb, x ∈ live := fun x hx =>
    h.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hx))
  have hf' : FrameW (fun x => StepW env live (spOf R0) x ∨ FSb R0 (fun _ => False) x) m m4 :=
    f4.mono fun x hx => .inl (hx.elim .inl False.elim)
  have ag : Agr R0 live (fun _ => False) m m4 := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) hf'
  refine hk _ m4 ?_ (form_keep h.form (ag.hk (c := 0x520) (by decide) ⟨id, id, id⟩) (ag.blk hbf)) hret1_16 ?_ ?_ ?_
    fk hcd4
  · exact Bf.Vx.core_keep V (core_of_ev h) (Nat.le_refl _) (f4.mono fun x hx => .inl hx)
      (wr := fun _ => False) (fun _ h => h.elim) hk3 (by rw [hlens.1]) (by rw [hlens.2.1]) sc.1 sc.2
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
  · rw [← h.weight]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Tactic.rf_get_x8, Tactic.rf_get_x25, Tactic.rf_get_x18, Tactic.rf_get_x21, Tactic.rf_get_x24,
        Tactic.rf_get_x22, Tactic.rf_get_x20]
    rw [e198, fk 0x198 (by decide), ← h.part]
  · simp only [Tactic.rf_get_x10]; rw [e530]
  · simp only [Tactic.rf_get_x23]; rw [e528]

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
