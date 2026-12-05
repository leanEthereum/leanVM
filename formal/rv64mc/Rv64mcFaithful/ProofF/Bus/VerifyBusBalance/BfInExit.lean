/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInExit

  **Part B33's exit** (wave B2, labels 3007 to 3013): from `Fe`, the block's form built, to `AsForm` at 3014, before
  the `set x1` of `forms[owner][side].add_scaled(&block_form, selector)`. The target's header is in its row's buffer
  (`formVecs_modify`); the block's form at `sp + 0x520` is `blockFormRust` (`partialForm_all`), its blocks apart from
  the target's; the chain charged in full (`restP_all`), the top within `asX`.

  ## Main results

  * `own_mid`: the loop's own blocks around the forms'
  * `Vx.in_exit`: labels 3007 to 3013
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInLoop

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
open Rv64mc.ProofF.Shared.Contracts (AddScaledPre)
open Rv64mc.ProofF.Layout (live_disj)

/-- **The loop's own blocks around the forms'**: the forms' blocks between two lists. -/
theorem own_mid (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole) (k : Nat)
    (R0 : Reg → Word) (m : MachineState) : ∃ X Y : List Hole, loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m = X ++ bfm ++
        Y :=
  ⟨bpOwn bL wb bp bm bk bb R0 m ++ bfs.flatten, bt ++
    (eBuf (m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64))
      (m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k))).toNat ++
    eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat ++
    eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat ++
    eBuf (m.getMem (spOf R0 + 0xd0#64)) (m.getMem (spOf R0 + 0x508#64)).toNat),
    by simp only [loopOwn, sideOwn, List.append_assoc]⟩

/-- The code's `8 a`. -/
theorem sh8 (a : Nat) : BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (8 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
/-- **Labels 3007 to 3013**: from `Fe` to `AsForm` at 3014, the target `forms[owner][side]` in `x10`, the block's form
in `x11`, the selector in `x12`, `x13`. -/
theorem Vx.in_exit (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {bfm bfb : List Hole}
    {fj : List (List Form)} {pr : E} {b : BusBlock}
    (h : Fe env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj pr)
    (hk : ∀ live' regs' m' bfm' bfb b, AsForm env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm'
      bt bfb B tb fp0 fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6028 regs' m') :
    Run p i Q ret top rest m0 6014 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hB := h.bk
  have hk3 : k < 3 := hB.model.2.1
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hbud⟩ := hB.core.budget
  rw [restP_all, Nat.zero_add] at hbud
  obtain ⟨hsf, hsj⟩ := bm_shp hB.model
  have ho : b.owner < fj.length := by have := hB.blk_owner; rw [hsj.1, ← hsf.1]; omega
  have hk' : k < fj[b.owner].length := by rw [hsj.2 _ ho]; omega
  have hlnd : live.Nodup := canon_nodup hA.1.2.2.1
  have hnd := hB.core.perm.nodup_iff.1 hlnd
  obtain ⟨X, Y, hXY⟩ := own_mid bL wb bp bm bk bb bfs bfm bt k R0 m
  have hbfm : ∀ x ∈ bfm, x ∈ live := hB.core.forms.forms.2.1
  have hbfm_lo : ∀ x ∈ bfm, x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m := fun x hx => by
    rw [hXY]; exact List.mem_append_left _ (List.mem_append_right _ hx)
  have hbnd : bfm.Nodup := by
    have := hnd.of_append_left.of_append_left
    rw [hXY] at this
    exact this.of_append_left.of_append_right
  have hlo_nb : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m, x ∉ bfb :=
    fun x hx hx' => List.disjoint_of_nodup_append hnd.of_append_left hx hx'
  have hbfb_l : ∀ x ∈ bfb, x ∈ live :=
    fun x hx => hB.core.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hx))
  have hdj : ∀ x ∈ bfm, ∀ y ∈ bfm, x ≠ y → Disj x y := fun x hx y hy hne =>
    live_disj hA (hbfm x hx) (hbfm y hy) hne
  obtain ⟨pre, own, post, rb, e, hfo, hrb, hrb1, hrb2, -⟩ := formVecs_modify hB.core.forms.forms.1 hbnd hdj ho hk'
  have hown_m : ∀ x ∈ own, x ∈ bfm := fun x hx => by rw [e]; simp [hx]
  have hrb_m : rb ∈ bfm := by rw [e]; simp [hrb]
  have hown_nd : own.Nodup := by rw [e] at hbnd; exact hbnd.of_append_left.of_append_right
  have hrb_no : rb ∉ own := fun hx => by
    rw [e] at hbnd
    exact List.disjoint_of_nodup_append hbnd.of_append_left hrb hx
  have hfj : fj[b.owner][k] = (fj.getD b.owner []).getD k {} := by
    rw [List.getD_eq_getElem _ _ ho, List.getD_eq_getElem _ _ hk']
  rw [hfj] at hfo
  -- the target's capacity
  have hol : b.owner < l.tables.length := by have := hB.blk_owner; rw [hsf.1] at this; omega
  have sc := shp_capsTo l k j
  have hco : b.owner < (capsTo l k j).length := by rw [sc.1]; exact hol
  have hck : k < (capsTo l k j)[b.owner].length := by rw [sc.2 _ hco]; omega
  have hcap := hB.core.forms.caps b.owner hco k hck
  obtain ⟨-, -, -, -, w168, w170⟩ := hB.core.loop.words
  obtain ⟨-, r8, r72, -⟩ := in_row hA hw hB.core.forms hsj hol
  rw [← hB.row] at r8 r72
  have e3b0 : spOf R0 + 0x3a8#64 + 8#64 = spOf R0 + 0x3b0#64 := by rw [BitVec.add_assoc]; rfl
  have hX2 : hdrAt m (spOf R0 + 0x3a8#64) b.owner k = regs .x9 + BitVec.ofNat 64 (24 * k) := by
    unfold hdrAt
    rw [e3b0, hB.row, add_ofNat2 (m.getMem (spOf R0 + 0x3b0#64)) (24 * b.owner) 8]
  have hX : regs .x9 + (m.getMem (spOf R0 + 368#64) + regs .x24 <<< 3) = hdrAt m (spOf R0 + 0x3a8#64) b.owner k := by
    rw [hX2, w170, hB.side, sh8, ← BitVec.ofNat_add, show 16 * k + 8 * k = 24 * k by omega]
  have hXn : (hdrAt m (spOf R0 + 0x3a8#64) b.owner k).toNat = (regs .x9).toNat + 24 * k := by
    rw [hX2]; exact toNat_add_ofNat (by omega)
  have hcw : m.getMem (hdrAt m (spOf R0 + 0x3a8#64) b.owner k) =
      BitVec.ofNat 64 (((capsTo l k j).getD b.owner []).getD k 0) := by
    rw [List.getD_eq_getElem _ _ hco, List.getD_eq_getElem _ _ hck]
    have h1 := hcap
    dsimp only at h1
    rw [add_ofNat2 (m.getMem (spOf R0 + 0x3a8#64 + 8#64)) (24 * b.owner) 8] at h1
    exact h1
  have e1312 : (spOf R0 + 1312#64).toNat = (spOf R0).toNat + 1312 := V.frame_toNat (c := 1312) (by decide)
  have h16 := V.al
  have hR : regs .x2 = top + 18446744073709550128#64 := hB.core.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6028] with [hL]
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  · exact Blk.Vx.blk_win V (c := 368) (by decide)
  · exact Blk.Vx.blk_win V (c := 424) (by decide)
  · exact Blk.Vx.blk_win V (c := 416) (by decide)
  refine hk live _ m bfm bfb b ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨own, τ, ?_⟩, ?_, hB.block, ?_, ⟨?_, hB.blk.2⟩, ?_,
    hB.sel, ?_, hB.core.loop, hB.core.records, hB.core.layouts, hB.core.rest, hB.core.forms, hB.core.totals,
    hB.core.perm, hB.core.allocator, ⟨τ, ⟨g, hA, by simp, hτg⟩, ?_⟩, hB.core.transcript, hB.model, hB.early,
    hB.sides_ok, hB.blocks_ok, hB.blk_owner, hB.blk_side, h.blk_coords⟩ hcd
  · exact (Core.withRegs hB.core ((Tactic.rf_get_x2 ..).trans hR_1.symm) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)).fr
  · simp only [Tactic.rf_get_x10]; rw [hX, hdrAt, e3b0]
  · simp only [Tactic.rf_get_x10]; rw [hX]; exact hcw
  · simp only [Tactic.rf_get_x11]
  · simp only [Tactic.rf_get_x11]; exact hB.form.2.1
  · simp only [Tactic.rf_get_x12, Tactic.rf_get_x13]; exact hB.sel
  · unfold AddScaledPre
    simp only [Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11]
    rw [hX]
    refine ⟨⟨by omega, .inr ⟨rb, hbfm rb hrb_m, hrb_no, hrb1, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩,
      hfo, hown_nd, ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩, bfb,
      by rw [← partialForm_all]; exact hB.form.1, fun x hx => ⟨hbfb_l x hx,
        fun hxo => hlo_nb x (hbfm_lo x (hown_m x hxo)) hx, ?_⟩⟩
    have hne : rb ≠ x := fun he => hlo_nb rb (hbfm_lo rb hrb_m) (he ▸ hx)
    have hd := live_disj hA (hbfm rb hrb_m) (hbfb_l x hx) hne
    unfold Disj at hd
    simp only [GenF.Layouts.Form.byteSize]
    omega
  · exact (Core.withRegs hB.core ((Tactic.rf_get_x2 ..).trans hR_1.symm) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)).sd
  · simp only [Tactic.rf_get_x8]; rw [hB.bptr, w168]
  · simp only [Tactic.rf_get_x23]; exact hB.blk.1
  · simp only [Tactic.rf_get_x25]; exact hB.part
  · rw [← partialForm_all]; exact hB.form.1
  · unfold asX at hbud; omega

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn.Vx.in_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.in_exit

end Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn
