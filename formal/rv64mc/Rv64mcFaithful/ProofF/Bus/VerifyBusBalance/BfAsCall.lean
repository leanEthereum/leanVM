/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsCall

  **Part B34 of `verify_bus_balance`, the call** (wave B2), label 3015: `forms[owner][side].add_scaled(&block_form,
  selector)` from `AsForm`, to `Ac` at 3016. Its stop is the contract's: the call's peak is `asFormP`'s first term
  (`asP_eq`, the code's form holding the budget's monomials), within the cut's top. On return the forms are
  `blocksTo`'s past the block (`forms_succ`) at `capsTo`'s capacities (`caps_succ`), the target's blocks swapped for
  the call's (`formVecs_modify`, `call_perm`), the rest of `Core` kept (`Vx.core_call`), the top within the rest.

  ## Main definitions

  * `Ac`: the block's state after the call, label 3016

  ## Main results

  * `Vx.as_call`: the call
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsBase
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfShareV

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
open Rv64mc.ProofF.Shared.Contracts (AddScaledC AddScaledPre)
open Rv64mc.ProofF.Layout (InBlocks live_disj)
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail)
open Rv64mc.ProofF.Layout.FormEval (FormFail)

section

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **`Ac`, label 3016**: side `k`'s block `j` (`b`) after its `add_scaled`: `Core` at the forms past the block
(`blocksTo` at `j + 1`, capacities `capsTo` at `j + 1`) and the top within the rest of the side's blocks, the block
at `x8`, `j` at `x23`, the partial total `pr` at `sp + 0x198` and `x25`, the selector at `sp + 0x1a8`, `sp + 0x1a0`,
the block's form at `sp + 0x520`, and `AsForm`'s Model and checks. -/
structure Ac (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole))
    (bfm bt bfb : List Hole) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form))
    (ts : List E) (S : SideVals) (j : Nat) (b : BusBlock) (fj : List (List Form)) (pr : E) : Prop where
  core : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb V tb fp0 fp1 k ts S
    (blocksTo l V.mid.pt k (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
    (blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
      alignSize (4 * GenF.Layouts.E.byteSize))
  block : (sideBlocks l k)[j]? = some b
  bptr : regs .x8 = m.getMem (spOf R0 + 0x168#64) + BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * j)
  blk : regs .x23 = BitVec.ofNat 64 j ∧ j < min S.tsel.length (sideBlocks l k).length
  part : (m.getMem (spOf R0 + 0x198#64), regs .x25) = Model.limbs pr
  sel : (m.getMem (spOf R0 + 0x1a8#64), m.getMem (spOf R0 + 0x1a0#64)) = Model.limbs (S.tsel.getD j 0)
  form : FormAtH m (spOf R0 + 0x520#64) (Model.blockFormRust b (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) bfb ∧
    m.getMem (spOf R0 + 0x520#64) = BitVec.ofNat 64 (partialCap b b.coordinates.length)
  model : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2
  blocks_ok : ∀ b' ∈ (sideBlocks l k).take j, ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
    V.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding)
  blk_owner : ¬ fs.length ≤ b.owner
  blk_side : ¬ (fs.getD b.owner []).length ≤ k
  blk_coords : ¬ (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b.coordinates.length

end

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- In a list of distinct blocks `A ++ F ++ C`, the blocks of `A` and `C` are not those of `F`. -/
theorem nd_sep {A F C : List Hole} (h : (A ++ F ++ C).Nodup) {x y : Hole} (hx : x ∈ A ++ C) (hy : y ∈ F) :
    x ≠ y := by
  rintro rfl
  rcases List.mem_append.1 hx with h1 | h1
  · exact List.disjoint_of_nodup_append h.of_append_left h1 hy
  · exact List.disjoint_of_nodup_append h (List.mem_append_right _ hy) h1

-- one executor run: the `set` and the `add_scaled` call
set_option maxHeartbeats 130000 in
set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
/-- **Labels 3014 and 3015**: `add_scaled` from `AsForm`, to `Ac` at 3016. -/
theorem Vx.as_call (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nA : Nat}
    (hAS : AddScaledC env p L.addScaled.idx nA) (hnA : 0x5d0 + nA ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} :
    ∀ j live regs m bfm bfb b fj pr, AsForm env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt
      bfb B tb fp0 fp1 k fs ts S j b fj pr →
      (∀ live' regs' m' bfm', Ac env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt bfb B tb
        fp0 fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6032 regs' m') →
      Run p i Q ret top rest m0 6028 regs m := by
  intro j live regs m bfm bfb b fj pr h hk hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  obtain ⟨own, τp, hpre⟩ := h.pre
  obtain ⟨τ, ⟨g, hA, -, hhi⟩, hbud⟩ := h.budget
  have hmod := h.model
  have hk3 := hmod.2.1
  have hjS := h.blk.2
  have hf := fmn_blocks hmod (by omega)
  have hc := caps_lt hf b.owner k hpre.2.1
  have hmem : memNat m (regs .x10).toNat = ((capsTo l k j).getD b.owner []).getD k 0 := by
    simp only [memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, h.self.2, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hc
  have hsplit := asFormP_split (l := l) (k := k) (j := j) h.block
  have hP := asP_eq hf (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (mn_blockForm b _ _) (((capsTo l k j).getD b.owner []).getD k 0)
  have hsp := spentTo_le l bc (k := 18 + k) (by omega)
  have hlnd : live.Nodup := canon_nodup hA.1.2.2.1
  obtain ⟨X, Y, hXY⟩ := loopOwn_mid bL wb bp bm bk bb bfs bt k R0 m
  have hperm := h.perm
  rw [hXY] at hperm
  have hnd := hperm.nodup_iff.1 hlnd
  have hbfm : ∀ x ∈ bfm, x ∈ live := h.forms.forms.2.1
  have hbnd : bfm.Nodup := hnd.of_append_left.of_append_left.of_append_left.of_append_right
  have hdj : ∀ x ∈ bfm, ∀ y ∈ bfm, x ≠ y → Disj x y := fun x hx y hy hne =>
    live_disj hA (hbfm x hx) (hbfm y hy) hne
  -- the target's place in the forms
  have hbj : blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs j = (fj, pr) := by
    have hb : blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideArgs l B.mid.w B.mid.b fp0 fp1 k).1 fs j = (fj, pr) :=
      hmod.2.2.2
    rwa [sideArgs_blocks] at hb
  have hshp : Shp l.tables.length fj := by
    have := shp_blocksTo (l := l) (pt := B.mid.pt) (k := k) (sw := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1)
      (sb := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (S := S) (bl := sideBlocks l k)
      (shp_sidesTo hmod.1.2.2.2).1 j
    rwa [hbj] at this
  have hfs := (shp_sidesTo hmod.1.2.2.2).1
  have ho : b.owner < fj.length := by have := h.blk_owner; rw [hshp.1, ← hfs.1]; omega
  have hk' : k < fj[b.owner].length := by rw [hshp.2 _ ho]; omega
  obtain ⟨pre, own', post, rb, e, hfo, hrb, hrb1, hrb2, hkeep⟩ := formVecs_modify h.forms.forms.1 hbnd hdj ho hk'
  have hx10 : regs .x10 = hdrAt m (spOf R0 + 0x3a8#64) b.owner k := by
    rw [h.self.1, hdrAt, BitVec.add_assoc]; rfl
  have hfj : fj[b.owner][k] = (fj.getD b.owner []).getD k {} := by
    rw [List.getD_eq_getElem _ _ ho, List.getD_eq_getElem _ _ hk']
  rw [hfj, ← hx10] at hfo
  have hown : own = own' := FormAtH.unique hpre.2.1 hfo
  subst hown
  have hown_l : ∀ x ∈ own, x ∈ live := fun x hx => hbfm x (by rw [e]; simp [hx])
  have hrb_l : rb ∈ live := hbfm rb (by rw [e]; simp [hrb])
  rw [e] at hnd hbnd
  generalize hP' : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6032] with [hL, hnA] using [hAS ((fj.getD b.owner []).getD k {})
    (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) live own τ]
  all_goals subst hP'
  · rw [hspc]; have := V.stk; omega
  · exact V.static h.fr.frame
  · rw [← hR_1]; exact hpre.1.2
  · simpa [FormAtH, VecAtH] using hpre.2.1
  · exact hpre.2.2.1
  · rw [← hR_1]; exact hpre.2.2.2.1.2
  · exact hpre.2.2.2.2
  · exact ⟨g, hA, hown_l, hhi⟩
  · intro fr st r' m' hS hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at hS
    rw [hmem, hP] at hS
    refine V.hstop fr st r' m' ⟨hS.1, .inl ?_⟩ hacc
    have := hS.2
    unfold Room at this ⊢
    omega
  obtain ⟨g', live', hA', hPR, bufs, hpost, hlp, -, hcap⟩ := hret1_16
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13]
    at hpost hcap
  rw [h.weight, Model.ofLimbsW_limbs] at hpost hcap
  rw [hmem] at hcap hPR
  -- the blocks the call keeps
  have hZ : (X ++ (pre ++ own ++ post) ++ (Y ++ bfb ++ live0)).Nodup := by simpa only [List.append_assoc] using hnd
  have hout' : ∀ x, x ∈ X ++ (Y ++ bfb ++ live0) → x ∉ own ∧ x ≠ rb := fun x hx =>
    ⟨fun hx' => nd_sep hZ hx (List.mem_append_left _ (List.mem_append_right _ hx')) rfl,
      nd_sep hZ hx (List.mem_append_left _ (List.mem_append_left _ hrb))⟩
  have hlive : ∀ x, x ∈ X ++ (Y ++ bfb ++ live0) → x ∈ live := fun x hx => hperm.symm.subset (by
    simp only [List.mem_append] at hx ⊢; rcases hx with hx | ((hx | hx) | hx) <;> simp [hx])
  have hpo : ∀ x, x ∈ pre ++ post → x ∉ own := fun x hx hx' => nd_sep hbnd hx hx' rfl
  have hpo_l : ∀ x, x ∈ pre ++ post → x ∈ live := fun x hx => hbfm x (by
    rw [e]; rcases List.mem_append.1 hx with hx | hx <;> simp [hx])
  have inF : ∀ x ∈ live, x ∉ own → x ≠ rb → x ∈ live.filter fun b => decide (b ∉ own ∧ b ∉ [rb]) :=
    fun x hx h1 h2 => List.mem_filter.2 ⟨hx, by simpa using ⟨h1, h2⟩⟩
  have hsub : ∀ x ∈ live.filter (fun b => decide (b ∉ own ∧ b ∉ [rb])), x ∈ live :=
    fun x hx => (List.mem_filter.1 hx).1
  have F2 := call_frame (W := FSb R0 fun _ => False) hA (sp := spOf R0) (ex := [rb]) (by
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2]; exact V.sp_eq.symm)
    (by simpa using hrb_l) (fun a ha => .inr ⟨rb, List.mem_singleton_self _, by
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, hx10, GenF.Layouts.Form.byteSize] at ha
      unfold Hole.Mem; omega⟩) hret1_14
  have F1 := call_frame (W := Win (hdrAt m (spOf R0 + 0x3a8#64) b.owner k)) hA (sp := spOf R0) (ex := []) (by
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2]; exact V.sp_eq.symm)
    (by simp) (fun a ha => .inl (by
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, hx10, GenF.Layouts.Form.byteSize] at ha
      exact ha)) hret1_14
  have ag : Agr R0 _ (fun _ => False) m m1 := Vx.blk_agr V hA hsub (Nat.le_refl _) F2
  have hC0 : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S fj
      (capsTo l k j) (asFormP k ((sideBlocks l k).take j |>.foldl (blockStep k) (fcAt l k)) b
        ((sideBlocks l k).drop (j + 1)) + alignSize (4 * GenF.Layouts.E.byteSize)) :=
    ⟨h.fr, h.sd, h.loop, h.records, h.layouts, h.rest, h.forms, h.totals, h.perm, h.allocator,
      h.budget.imp fun τ hτ => ⟨hτ.1, by omega⟩, h.transcript⟩
  have hlens := chkd_lens hmod.1.1
  obtain ⟨K, hlo⟩ := Vx.core_call V hC0 (live' := live') (Nat.le_refl _) F2 (fun _ h => h.elim) hk3
    (by rw [hlens.1]) (by rw [hlens.2.1]) hsub
    (fun x hx => by
      rw [hXY, List.append_nil] at hx
      have hx' : x ∈ X ++ (Y ++ bfb ++ live0) := by rcases List.mem_append.1 hx with hx | hx <;> simp [hx]
      exact inF x (hlive x hx') (hout' x hx').1 (hout' x hx').2)
    (fun x hx => by
      have hx' : x ∈ X ++ (Y ++ bfb ++ live0) := by simp [hx]
      exact inF x (hlive x hx') (hout' x hx').1 (hout' x hx').2)
    (fun x hx => hPR.1 x (List.mem_filter.1 hx).1 (by have := (List.mem_filter.1 hx).2; simp at this; exact this.1))
    ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
  -- the forms with the target's sum
  have hpp : ∀ y, InBlocks (pre ++ post) y → ¬ Win (hdrAt m (spOf R0 + 0x3a8#64) b.owner k) y →
      m1.getMem y = m.getMem y := by
    rintro y ⟨x, hx, hm⟩ hnw
    refine F1 y ?_
    rintro (hs | hw')
    · exact notStep_blk hA (fun x hx => (List.mem_filter.1 hx).1)
        (List.mem_filter.2 ⟨hpo_l x hx, by simpa using hpo x hx⟩) hm.1 hm.2 _ hs
    · exact hnw hw'
  have hK := hkeep m1 (ag.hk (c := 0x3a8) (by decide) ⟨id, id, id⟩) hpp
  have hj : j < S.tsel.length := by omega
  have sc := shp_caps hshp (shp_capsTo l k j)
  have hcw : m1.getMem (hdrAt m (spOf R0 + 0x3a8#64) b.owner k) = BitVec.ofNat 64
      (Contracts.capTo (((capsTo l k j).getD b.owner []).getD k 0) (Model.addScaledRust ((fj.getD b.owner []).getD k {})
        (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
          (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (S.tsel.getD j 0)).terms.length) := by
    rw [← hcap, ← hx10]; simp only [memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hFs : FormsAt l R0 live' m1 (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
      (pre ++ bufs ++ post) := by
    rw [forms_succ h.block hj hbj, caps_succ h.block hf _ (mn_blockForm b _ _) (S.tsel.getD j 0)]
    refine ⟨⟨hK.1 _ bufs (by rw [← hx10]; exact hpost), fun x hx => ?_, ?_⟩,
      hK.2 (capsTo l k j) _ sc.1 sc.2 h.forms.caps hcw⟩
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact hPR.1 x (hpo_l x (List.mem_append_left _ hx)) (hpo x (List.mem_append_left _ hx))
        · exact hlp.symm.subset (List.mem_append_left _ hx)
      · exact hPR.1 x (hpo_l x (List.mem_append_right _ hx)) (hpo x (List.mem_append_right _ hx))
    · rw [ag.word (c := 0x3a8) (by decide) id]; exact h.forms.forms.2.2
  have hhi' := call_hi hA hhi hA' hPR
  have hbfb : ∀ x ∈ bfb, x ∈ live.filter fun b => decide (b ∉ own ∧ b ∉ [rb]) := fun x hx => by
    have hx' : x ∈ X ++ (Y ++ bfb ++ live0) := by simp [hx]
    exact inF x (hlive x hx') (hout' x hx').1 (hout' x hx').2
  have w : ∀ c, c < 0x5d0 → m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => ag.word hc id
  refine hk live' _ m1 (pre ++ bufs ++ post) ⟨⟨K.fr, K.sd, K.loop, K.records, K.layouts, K.rest, hFs, K.totals, ?_,
    ⟨_, g', hA', by simp, hhi'⟩, ⟨_, ⟨g', hA', by simp, hhi'⟩, ?_⟩, K.transcript⟩, h.block, ?_, ?_, ?_, ?_,
    ⟨form_keep h.form (ag.hk (c := 0x520) (by decide) ⟨id, id, id⟩) (ag.blk hbfb), ?_⟩, h.model, h.early, h.sides_ok,
    h.blocks_ok, h.blk_owner, h.blk_side, h.blk_coords⟩ (hret1_17.trans hcd)
  · rw [hlo, hXY]
    rw [e] at hperm
    have := call_perm (P := X ++ pre) (S := post ++ (Y ++ bfb ++ live0)) (by simpa only [List.append_assoc] using hperm)
      hlnd hlp
    simpa only [List.append_assoc] using this
  · rw [hP] at hhi' ⊢
    rw [hsplit] at hbud
    omega
  · rw [Tactic.rf_get_x8, w 0x168 (by decide)]; exact h.bptr
  · rw [Tactic.rf_get_x23]; exact h.blk
  · rw [Tactic.rf_get_x25, w 0x198 (by decide)]; exact h.part
  · rw [w 0x1a8 (by decide), w 0x1a0 (by decide)]; exact h.sel
  · rw [w 0x520 (by decide), ← h.other.2, h.other.1]

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Bf.Vx.as_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.as_call

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
