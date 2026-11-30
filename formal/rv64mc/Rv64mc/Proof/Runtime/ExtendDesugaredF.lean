/-
  Rv64mc.Proof.Runtime.ExtendDesugaredF

  `extend_desugared`'s functional total contract (`ExtendDesugaredF.FnT`, `Defs.lean`) holds (`total`): the proof of
  `ExtendDesugaredWT.total` with `on_stack` taken through its functional contract (`OnStackF.FnT`, at the claim the
  loop is at), and its invariants extended by `VInv` (`LInvF`, `PInvF`, the latter with `on_stack`'s answer at its
  slot, `SlotF`): `vinv_keep` carries it across `on_stack`, `exv_push` across a push, `postV_of` gives `PostV`.
  `on_stack`'s values (`OnStackF.PreS`) come from `Fun` at the entry, kept along the loop (`preS_at`).

  ## Main definitions

  * `LInvF`, `PInvF`

  ## Main results

  * `push`, `loop`, `total`
-/

import Rv64mc.Proof.Runtime.ExtendDesugaredF.Defs

namespace Rv64mc.Proof.Runtime.ExtendDesugaredF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Runtime.ExtendDesugaredT
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (LInvW PInvW Ex Elems ex_keep ex_refl pre_live words_of_bytes SlotOk pts_of)
open LeanVM.Protocol.Verifier (ColumnClaim)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Gen.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

/-- `LInvW` and `VInv` of the first `cs.length - k` claims' elements, hidden from the executor. -/
def LInvF (env : Env) (lm : Model.LayoutRust) (cs : List ColumnClaim) (ret top : Word) (regs : Reg → Word)
    (m : MachineState) (e l : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LInvW env ret top regs m e l k R M ∧ (True → VInv env m (regs .x10) (pushed lm cs (cs.length - k)) M)

/-- `PInvW` and, hidden from the executor, `VInv` of some elements `P` and `on_stack`'s answer `o` at its slot
    (`SlotF`), which together are the first `cs.length - k` claims' elements. -/
def PInvF (env : Env) (lm : Model.LayoutRust) (cs : List ColumnClaim) (ret top : Word) (regs : Reg → Word)
    (m : MachineState) (e l : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  PInvW env ret top regs m e l k R M ∧
    (True → ∃ o P, VInv env m (regs .x10) P M ∧ SlotF env M (regs .x10) (top + 18446744073709551480#64) o ∧
      P ++ o.toList = pushed lm cs (cs.length - k))

set_option hygiene false in
/-- `push`'s goals of `memcpy`'s precondition and the head after it, from the element's address `hd`, the buffer's
    facts and `head_ok`'s. -/
local macro "copy_goalsF" hk:ident hcode:ident hstat:ident hf:ident : tactic => `(tactic| (
  · rw [hd]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  · intro _ b h1 h2
    simp only [InRange, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hd, e136] at h1 h2
    omega
  · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, OffStack, hd, e136, e144, inWindow_iff]
    exact .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), .inr ⟨by omega, by omega⟩, .inr (by omega)⟩
  obtain ⟨hM', hV'⟩ := head_ok (out := _) hlim hs hMX hV.1 hV.2.1.2.1 rfl rfl hnc hcX hq1 hq2 hq3 hbX $hf
    (fun a ha => by
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ha
      rw [toNat_alignToDword, hd] at ha
      omega) $hk $hcode $hstat
  refine hhead _ _ (mkF ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, hM', hV'⟩ ?_)))

-- Raised: the executor over `on_stack`'s and `grow_one`'s functional contracts and the pushed claim's copy exceeds
-- the default once the body is elaborated synchronously (`Elab.async false`).
set_option maxHeartbeats 340000 in
set_option rv_sym.heap true in
/-- **After `on_stack`**: nothing for `None`; for `Some`, the growth when full, the copy, the length; back to the loop's
    head. -/
theorem push (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR : Nat} (hnC : 144 + needC ≤ need) (hnR : 144 + needR ≤ need)
    (hmc : MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hdr : DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hst : (regs .x2).toNat ≤ (regs .x10).toNat) (h2 : regs .x2 = top) {e l : Word} {k : Nat}
    (hVm : VecT env m (regs .x10) 80) {lm : Model.LayoutRust} {cs : List ColumnClaim}
    (hhead : ∀ R M, LInvF env lm cs ret top regs m e l k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInvF env lm cs ret top regs m e l k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI0
  obtain ⟨⟨hI, hX⟩, hY⟩ := hI0
  obtain ⟨o, P, hVI, hSl, hPe⟩ := hY trivial
  clear hY
  replace hVI := fun (_ : True) => hVI
  replace hSl := fun (_ : True) => hSl
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h21, hM, hV, hB⟩ := id hI
  rv_introT hI
  rv_symT hp stop [28] through [26, 52] with [hL, hlim] using [hmc, hdr]
  -- `None`: the next claim
  · exact hhead _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, hM, hV, hB⟩,
      fun _ => (hX trivial).1⟩,
      fun _ => vinv_none (hVI trivial) (hSl trivial) hPe hc⟩
  all_goals
    have hEx := (hX trivial).1
    have hlay := env.layout
    have hhe := hW.heapEnd_le
    have hna := hW.nextAddr_ge
    have hnM := hM.1.2.1
    have hnm := hM.1.1
    have hs : top.toNat ≤ (regs .x10).toNat := h2 ▸ hst
    have hwl := hV.1.lt
    have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hB0 := hV.2.1.2.2.1
    have hC0 := hV.2.1.2.2.2
    have hl0 := hV.2.2
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hB0
    rw [Runtime.GrowOne.rvCapAt_eq] at hC0
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq] at hl0
  -- full: `do_reserve_and_handle` grows the buffer to hold one more
  · rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq]; exact hB0.live
  all_goals try
    have hcap1 := hret1_16
    have hF1 := hret1_17
    have hBf1 := hret1_21
    have hC1 := hret1_22
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hF1 hBf1
    rw [Runtime.GrowOne.rvCapAt_eq] at hC1 hcap1
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hcap1 hF1 hBf1 hC1
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hMX : Mem env ret top regs m m1 := hM.call slots (by omega) (by omega) hret1_14 hret1_23 hret1_15
      (fun a ha => Tactic.mw_out (.inl (by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq] at ha
        rcases ha with rfl | rfl
        · exact ⟨Nat.le_refl _, by omega⟩
        · exact ⟨by omega, by omega⟩)))
      fun a h1 h2 => keep1_1 a (Tactic.le_of_toNat (by omega)) fun h => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq] at h
        rcases h with h | h <;> (subst h; omega)
    have hnc : (M.getMem (regs .x10 + 16#64)).toNat + 1 ≤ (m1.getMem (regs .x10)).toNat := hcap1
    have hcX := hC1
    obtain ⟨hq1, hqL, hq3⟩ := hBf1.resolve_left (by omega)
    unfold Env.Live at hqL
    have hq2 : (m1.getMem (regs .x10 + 8#64)).toNat + 80 * (m1.getMem (regs .x10)).toNat ≤ (env.next m1).toNat := by
      omega
    have hbX : (m1.getMem (regs .x10 + 8#64) = vecPtr m (regs .x10) ∧
        m1.getMem (regs .x10) = vecCap m (regs .x10)) ∨ (env.next m).toNat ≤ (m1.getMem (regs .x10 + 8#64)).toNat :=
      .inr (by have := hF1.1; omega)
    have hn1 := hret1_14.2.1
    have hd := dst_toNat (q := m1.getMem (regs .x10 + 8#64)) (n := M.getMem (regs .x10 + 16#64)) (by omega)
  copy_goalsF keep2_1 hret2_19 hret2_15 hret2_14
  · have hb1 := hret1_18
    simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod] at hb1
    have hcn := congrArg BitVec.toNat hc
    have hb2 := hret2_17
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hb2
    rw [Whir.EvaluateBasisT.end80] at hb2
    have hd' := hd
    rw [Whir.EvaluateBasisT.end80] at hd'
    obtain ⟨x, rfl, hS⟩ := slot_some (hSl trivial) hc_1
    rw [← hPe]
    refine exv_push (T := top) hlim hs (by omega) hVm hnm hEx ((hX trivial).2.resolve_left hc_1).1
      ((hX trivial).2.resolve_left hc_1).2 (by omega) (by omega) rfl rfl hnc hcX hq1 hq2 hq3 hret1_14.1
      (fun j hj k hk hk8 => ?_) (fun b h1 h2 => ?_) (fun k hk hk8 => ?_) ?_ rfl
      (fun k hk hk8 => ?_) (fun b h1 h2 => ?_) hret2_14.1 hret2_14.2.1 hV (hVI trivial) hS rfl
      (.inr (by have := hF1.1; omega)) (fun b hb => ?_)
    · rcases hB0 with h0 | ⟨-, hpl, hpa⟩
      · omega
      unfold Env.Live at hpl
      exact words_of_bytes hq3 hpa (by omega) (by omega) hb1 (by omega) (by omega)
    · have := pre_live hVm (by omega)
      refine keep1_2 b (.inl (by omega)) fun h => ?_
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
        Runtime.GrowOne.rvPtrAt_eq] at h
      rcases h with h | h <;> (subst h; omega)
    · have e := toNat_add_ofNat (a := top + 18446744073709551480#64) (k := k) (by rw [e136]; omega)
      refine keep1_1 _ (Tactic.le_of_toNat (by rw [e, e144, e136]; omega)) fun h => ?_
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
        Runtime.GrowOne.rvPtrAt_eq] at h
      rw [e136] at e
      rcases h with h | h <;> (rw [h] at e; omega)
    · rcases Nat.eq_zero_or_pos (vecLen m (regs .x10)).toNat with h0 | h0
      · exact .inl h0
      · have := pre_live hVm (by omega); have := hF1.1; exact .inr (by omega)
    · exact words_of_bytes (by omega) (by omega) (by omega) (by omega) hb2 (by omega) hk8
    · refine keep2_2 b (by rw [e144]; omega) fun ha => ?_
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ha
      rw [toNat_alignToDword, hd] at ha
      omega
    · refine keep1_2 b (.inl hb) fun h => ?_
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
        Runtime.GrowOne.rvPtrAt_eq] at h
      rcases h with h | h <;> (subst h; omega)
  -- room: the element after the last
  all_goals
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hne : (M.getMem (regs .x10 + 16#64)).toNat ≠ (M.getMem (regs .x10)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    have hMX := hM
    have hnc : (M.getMem (regs .x10 + 16#64)).toNat + 1 ≤ (M.getMem (regs .x10)).toNat := by omega
    have hcX := hC0
    obtain ⟨hq1, hqL, hq3⟩ := hB0.resolve_left (by omega)
    unfold Env.Live at hqL
    have hq2 : (M.getMem (regs .x10 + 8#64)).toNat + 80 * (M.getMem (regs .x10)).toNat ≤ (env.next M).toNat := by
      omega
    have hbX : (M.getMem (regs .x10 + 8#64) = vecPtr m (regs .x10) ∧
        M.getMem (regs .x10) = vecCap m (regs .x10)) ∨
        (env.next m).toNat ≤ (M.getMem (regs .x10 + 8#64)).toNat := by
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq] at hB
      exact hB
    have hd := dst_toNat (q := M.getMem (regs .x10 + 8#64)) (n := M.getMem (regs .x10 + 16#64)) (by omega)
  copy_goalsF keep3_1 hret3_19 hret3_15 hret3_14
  · have hb2 := hret3_17
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hb2
    rw [Whir.EvaluateBasisT.end80] at hb2
    have hd' := hd
    rw [Whir.EvaluateBasisT.end80] at hd'
    obtain ⟨x, rfl, hS⟩ := slot_some (hSl trivial) hc_1
    rw [← hPe]
    refine exv_push (T := top) hlim hs (by omega) hVm hnm hEx ((hX trivial).2.resolve_left hc_1).1
      ((hX trivial).2.resolve_left hc_1).2 (by omega) (by omega) rfl rfl hnc hcX hq1 hq2 hq3 (Nat.le_refl _)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ rfl
      (fun k hk hk8 => ?_) (fun b h1 h2 => ?_) hret3_14.1 hret3_14.2.1 hV (hVI trivial) hS rfl
      (.inl ⟨rfl, (Runtime.VecHdrT.vecCap_eq M _).symm⟩) (fun _ _ => rfl)
    · rcases hbX with ⟨h1, -⟩ | h
      · have h1' : M.getMem (regs .x10 + 8#64) = vecPtr m (regs .x10) := h1
        have := hEx.1
        have h16 : (vecLen m (regs .x10)).toNat ≤ (M.getMem (regs .x10 + 16#64)).toNat := this
        rw [h1']
        exact .inr (by omega)
      · rcases Nat.eq_zero_or_pos (vecLen m (regs .x10)).toNat with h0 | h0
        · exact .inl h0
        · have := pre_live hVm (by omega); exact .inr (by omega)
    · exact words_of_bytes (by omega) (by omega) (by omega) (by omega) hb2 (by omega) hk8
    · refine keep3_2 b (by rw [e144]; omega) fun ha => ?_
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ha
      rw [toNat_alignToDword, hd] at ha
      omega

-- One executor run over a pass (`on_stack`'s call, the push and its `reserve` branch) and the closings of both
-- branches in one declaration exceed the default budget.
set_option maxHeartbeats 730000 in
set_option rv_sym.heap true in
/-- **The loop**, from its head: the return when no claim is left, else `on_stack` of the next and `push`; one claim
    fewer left. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needO needC needR : Nat} (hnO : 144 + needO ≤ need) (hnC : 144 + needC ≤ need)
    (hnR : 144 + needR ≤ need)
    (hos : Bus.OnStackF.FnT env p L.onStack.idx needO) (hmc : MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hdr : DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    {lm : Model.LayoutRust} {cs : List ColumnClaim}
    (hk : ∀ r' m', HoldsT.post env (PostF env lm cs) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hst : (regs .x2).toNat ≤ (regs .x10).toNat) (h2 : regs .x2 = top) (hVm : VecT env m (regs .x10) 80)
    {c0 e l : Word}
    (hce : (e.toNat - c0.toNat) % 48 = 0)
    (hcw : e = c0 ∨ InWin env c0 (e.toNat - c0.toNat) ∧ c0.toNat % 8 = 0 ∧
      env.Owned m top c0 (e.toNat - c0.toNat) ∧
      Away m (regs .x10) c0 (e.toNat - c0.toNat))
    (hpt : ∀ c : Word, c0.toNat ≤ c.toNat → c.toNat + 48 ≤ e.toNat → (c.toNat - c0.toNat) % 48 = 0 →
      OwnSlice env m top (m.getMem (c + 8#64)) (m.getMem (c + 16#64)).toNat)
    (hlw : InWin env l 192) (hla : l.toNat % 8 = 0) (hlo : env.Owned m top l 192) (hlA : Away m (regs .x10) l 192)
    (hpl : (m.getMem (l + 112#64)).toNat = 0 ∨
      InWin env (m.getMem (l + 104#64)) (24 * (m.getMem (l + 112#64)).toNat) ∧
      (m.getMem (l + 104#64)).toNat % 8 = 0 ∧
      env.Owned m top (m.getMem (l + 104#64)) (24 * (m.getMem (l + 112#64)).toNat))
    (hcs : e.toNat - c0.toNat = 48 * cs.length)
    (hCl : ArrayAt Layouts.ColumnClaim.byteSize (Spec.Bus.ColumnClaimAt env) m c0 cs)
    (hCa : ∀ k (h : k < cs.length), Away m (regs .x10)
      (vecPtr m (c0 + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) + BitVec.ofNat 64 Layouts.ColumnClaim.point))
      (Layouts.E.byteSize * cs[k].point.length))
    (hpa : Spec.Bus.OnStack.PlacementsAt env m l lm.placements)
    (hpL : (m.getMem (l + 104#64)).toNat + 24 * lm.placements.length ≤ (env.next m).toNat)
    (hplA : Away m (regs .x10) (m.getMem (l + 104#64)) (24 * lm.placements.length))
    (hsl : m.getMem (l + BitVec.ofNat 64 Layouts.Layout.stack_log) = BitVec.ofNat 64 lm.stackLog)
    (hslt : lm.stackLog < 2 ^ 64) (hbd : Bus.OnStackW.Bound lm) (hne : PtNe lm cs)
    (hn0 : (vecLen m (regs .x10)).toNat ≠ 0) :
    ∀ k R M, LInvF env lm cs ret top regs m e l k R M ∧ c0.toNat + 48 * k ≤ e.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k R M hI0 ih => ?_
  obtain ⟨⟨⟨hI1, hX⟩, hY⟩, hck0⟩ := hI0
  have hI := And.intro hI1 hck0
  clear hI1 hck0
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, h11, hM, hV, hB⟩, hck⟩ := id hI
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  -- what `on_stack` reads, kept at the head
  have hplM : True → Spec.Bus.OnStack.PlacementsAt env M l lm.placements := fun _ =>
    pla_keep hpa (by have := hlw.lt; omega) (keeps_of hM (by omega) hlo.1 (away_out hlA))
      (keeps_of hM (by omega) (.inl hpL) (away_out hplA)) hM.1.1
  have hslM : True → M.getMem (l + BitVec.ofNat 64 Layouts.Layout.stack_log) = BitVec.ofNat 64 lm.stackLog :=
    fun _ => by
      have hl1 := hlw.lt
      have e168 : (l + BitVec.ofNat 64 Layouts.Layout.stack_log).toNat = l.toNat + 168 :=
        toNat_add_ofNat (by simp only [Layouts.Layout.stack_log]; omega)
      rw [keeps_of hM (by omega) hlo.1 (away_out hlA) _ ⟨by rw [e168]; omega, by rw [e168]; omega⟩]
      exact hsl
  replace hCl := fun (_ : True) => hCl
  replace hCa := fun (_ : True) => hCa
  replace hpa := fun (_ : True) => hpa
  replace hpL := fun (_ : True) => hpL
  replace hplA := fun (_ : True) => hplA
  replace hsl := fun (_ : True) => hsl
  replace hne := fun (_ : True) => hne
  replace hn0 := fun (_ : True) => hn0
  replace hcw := fun (_ : True) => hcw
  replace hpt := fun (_ : True) => hpt
  replace hlo := fun (_ : True) => hlo
  replace hlA := fun (_ : True) => hlA
  replace hpl := fun (_ : True) => hpl
  have hlay := env.layout
  have hhe := hW.heapEnd_le
  have hnM := hM.1.2.1
  have hnm := hM.1.1
  have hs : top.toNat ≤ (regs .x10).toNat := h2 ▸ hst
  have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rv_introT hI
  rv_symT hp stop [40] with [hL, hlim] using [hos lm (cs.getD (cs.length - k) default)]
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  -- the end: the return
  · refine ⟨?_, hM.1, hM.2.2.1, ⟨⟨hV, hB⟩, by rw [h2]; exact hX trivial⟩, ?_⟩
    · rv_closeT
    · have hk0 : k = 0 := by
        have := congrArg BitVec.toNat hc; omega
      subst hk0
      have hv := hY trivial
      simp only [pushed, Nat.sub_zero, List.take_length] at hv
      exact postV_of hv hV (hn0 trivial)
  -- a claim: `on_stack`'s precondition
  all_goals
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by subst h; omega))
    obtain ⟨hcw1, hca, hco, hcA⟩ := (hcw trivial).resolve_left (fun h => by subst h; omega)
    have hcl := hcw1.lt
    have hko : ∀ b : Word, c0.toNat ≤ b.toNat → b.toNat + 8 ≤ e.toNat → M.getMem b = m.getMem b :=
      fun b h1 h2 =>
      kept hM (by omega) (by rcases hco.1 with h | h <;> omega) (by
        unfold Out InRange; unfold Away at hcA; rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq] at hcA ⊢
        omega)
    have hlko : ∀ b : Word, l.toNat ≤ b.toNat → b.toNat + 8 ≤ l.toNat + 192 → M.getMem b = m.getMem b :=
      fun b h1 h2 => kept hM (by omega) (by rcases (hlo trivial).1 with h | h <;> omega) (by
        have hA := hlA trivial
        unfold Out InRange; unfold Away at hA; rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq] at hA ⊢
        omega)
  · unfold InWin at hcw1; omega
  · omega
  · rcases hco.1 with h | h <;> omega
  · have := hco.2; omega
  · rcases (hlo trivial).1 with h | h <;> omega
  · rcases hco.1 with h | h <;> omega
  · have hl1 := hlw.lt
    rw [hlko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      hlko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    rcases hpl trivial with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, ⟨h3.1.imp (fun h => by omega) (fun h => by omega), h3.2⟩⟩
  · rw [hko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      hko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact Multilinear.OwnSliceT.OwnSlice.frame (hpt trivial (R .x11) (by omega) (by omega) (by omega)) hM.1 (by omega)
  -- `on_stack`'s values: the claim the loop is at, the placements, `stack_log`
  · have hj : cs.length - k < cs.length := by omega
    have hx11 : R .x11 = c0 + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * (cs.length - k)) :=
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat (by simp only [Layouts.ColumnClaim.byteSize]; omega)]
        simp only [Layouts.ColumnClaim.byteSize]; omega)
    have hcj := hCl trivial _ hj
    have hpj := hCa trivial _ hj
    rw [← hx11] at hcj hpj
    have hpl' := hcj.2.2.2.1
    unfold Env.Live at hpl'
    rw [List.getD_eq_getElem _ _ hj]
    apply preS_at <;> try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · exact ⟨.inr (by rw [e144, e136]; omega), by rw [e136]; omega⟩
    · exact ⟨by rcases hco.1 with h | h
                · exact .inl (by omega)
                · exact .inr (by rw [e144]; omega), by omega⟩
    · have hl1 := hlw.lt
      exact ⟨by rcases (hlo trivial).1 with h | h
                · exact .inl (by omega)
                · exact .inr (by rw [e144]; omega), by omega⟩
    · rw [e136]; rcases hco.1 with h | h <;> omega
    · refine cca_keep hcj (by omega) (keeps_of hM (by omega) ?_ fun b hb => away_out hcA b ?_)
        (keeps_of hM (by omega) (.inl hpl') (away_out hpj)) hnm
      · rcases hco.1 with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
      · unfold InRange at hb ⊢; omega
    · exact hplM trivial
    · exact hslM trivial
    · exact hslt
    · exact hbd
  -- after `on_stack`
  · have hho := hret1_14
    have hM1 := (hM.call_at slots (by omega) hlim e144 hret1_14 (fun a ha => by
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.OptionStackClaim.byteSize] at ha
        omega) keep1_1 hret1_18 hret1_15).1
    have kh : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 →
        m1.getMem b = M.getMem b := fun b h1 h2 => keep1_1 b (Tactic.le_of_toNat (by omega)) fun h => by
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.OptionStackClaim.byteSize] at h
      omega
    have hwl := hV.1.lt
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    refine push env p i L hp hL hnC hnR hmc hdr hstop hstk hal hW hst h2 (e := e) (l := l) (k := k - 1) hVm
      (fun R' M' h => ih (k - 1) R' M' (by omega) ⟨h, by omega⟩) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hM1,
        Layout.FormReprT.vecT_keep hV hret1_14.1 kh, ?_⟩, fun _ => ⟨?_, ?_⟩⟩,
        fun _ => ⟨Model.onStackRust lm (cs.getD (cs.length - k) default), pushed lm cs (cs.length - k), ?_, ?_, ?_⟩⟩
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
    · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq, kh _ (by omega) (by omega),
        kh _ (by omega) (by omega), ← Runtime.VecHdrT.vecPtr_eq, ← Runtime.VecHdrT.vecCap_eq]
      exact hB
    · refine ex_keep (hX trivial) hV hnm hVm kh (fun b hb => keep1_2 b (.inl hb) fun h => ?_) hret1_14.1
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.OptionStackClaim.byteSize] at h
      omega
    · exact hret1_16.imp id fun h => ⟨h.1, h.2.1⟩
    · refine vinv_keep (hY trivial) hV kh (fun b hb => keep1_2 b (.inl hb) fun h => ?_) hret1_14.1
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.OptionStackClaim.byteSize] at h
      omega
    · have hj : cs.length - k < cs.length := by omega
      have hmem : cs.getD (cs.length - k) default ∈ cs := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
      have hpo := Bus.OnStackF.postS.mp hret1_17
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hpo
      refine slot_of hpo (fun w v h => hne trivial _ hmem w v h) hV ?_ ?_
      · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, kh _ (by omega) (by omega)]
      · rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, kh _ (by omega) (by omega)]
    · have hj : cs.length - k < cs.length := by omega
      rw [show cs.length - (k - 1) = cs.length - k + 1 by omega, pushed_succ lm cs hj]

set_option rv_sym.heap true in
/-- **`extend_desugared`'s functional contract holds**: the iterator read, the loop from all the claims. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needO needC needR : Nat} (hnO : 144 + needO ≤ need) (hnC : 144 + needC ≤ need)
    (hnR : 144 + needR ≤ need)
    (hos : Bus.OnStackF.FnT env p L.onStack.idx needO) (hmc : MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hdr : DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR) :
    FnT env p i need := by
  intro lm cs
  rv_autoT hp stop [2] with [hL]
  replace hpre_19 := fun (_ : True) => hpre_19
  replace hpre_20 := fun (_ : True) => hpre_20
  replace hpre_21 := fun (_ : True) => hpre_21
  replace hpre_23 := fun (_ : True) => hpre_23
  replace hpre_25 := fun (_ : True) => hpre_25
  replace hpre_26 := fun (_ : True) => hpre_26
  replace hpre_27 := fun (_ : True) => hpre_27
  have hlim144 : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_symT hp stop [28] through [26] with [hL, hlim144]
  have hlay := env.layout
  have hV : VecT env m (regs .x10) 80 := ⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩, hpre_11⟩
  have hwl := hV.1.lt
  have hs : top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_12
  have kp : ∀ b : Word, top.toNat ≤ b.toNat → (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
      (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
      (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).getMem b =
      m.getMem b := fun b hb => pro_keep (by omega) hb
  have hP : Mem env ret top regs m (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
      (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
      (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  have k0 := kp (regs .x10) hs
  have k8 := kp (regs .x10 + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega)
  have hpt0 := hpre_20 trivial
  rw [hpre_2] at hpt0
  obtain ⟨hcs, hCl, hCa, hpa, hsl, hslt, hbd, hplA, hne, hn0⟩ := fun_iff.mp hpre_28
  have e104 : vecPtr m (m.getMem (regs .x11 + 16#64) + BitVec.ofNat 64 Layouts.Layout.placements) =
      m.getMem (m.getMem (regs .x11 + 16#64) + 104#64) := by
    unfold vecPtr; rw [ExtendDesugaredWT.add_add]; rfl
  have e112 : vecLen m (m.getMem (regs .x11 + 16#64) + BitVec.ofNat 64 Layouts.Layout.placements) =
      m.getMem (m.getMem (regs .x11 + 16#64) + 112#64) := by
    unfold vecLen; rw [ExtendDesugaredWT.add_add]; rfl
  have hpL := hpa.2.2
  have hpn := hpa.1.1
  have hpw := hpa.2.1
  rw [e104] at hpL hpn
  rw [e112] at hpw
  unfold Env.Live at hpL
  simp only [Layouts.OptionPlacement.byteSize] at hpL hpn
  have hpw' : (m.getMem (m.getMem (regs .x11 + 16#64) + 112#64)).toNat = lm.placements.length := by
    rw [hpw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hplA' := hplA
  unfold ExtendDesugaredB.PlAway at hplA'
  rw [hpw'] at hplA'
  refine loop env p i L hp hL hnO hnC hnR hos hmc hdr hstop hk hpre_3 hpre_29 hpre_30 hpre_12 hpre_2 hV hpre_18
    (hpre_2 ▸ hpre_19 trivial) (pts_of hpre_17 hpt0) (hpre_21 trivial) hpre_22
    ⟨hpre_2 ▸ hpre_23 trivial, hpre_24⟩ ⟨hpre_25 trivial, hpre_26 trivial⟩ (hpre_2 ▸ hpre_27 trivial)
    hcs hCl hCa hpa hpL hplA' hsl hslt hbd hne hn0
    (((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) / 48) _ _
    ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hP,
      Layout.FormReprT.vecT_keep hV (by rv_closeT) fun b h1 h2 => kp b (by omega), .inl ?_⟩, fun _ => ?_⟩,
      fun _ => ?_⟩, ?_⟩
  · simp only [Tactic.rf]; omega
  · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq,
      k0, k8]
    exact ⟨rfl, rfl⟩
  all_goals
    have hpk := Whir.StackWeightEvaluateT.pro_keep (env := env) (m := m) (top := top) (v1 := ret) (v2 := regs .x8)
      (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19) (v6 := regs .x20) (v7 := regs .x21) (by omega)
    have hnx := hP.1.2.1
    rw [hpk.1] at hnx
  · refine ex_keep (ex_refl id) hV (Nat.le_refl _) hV (fun b h1 h2 => kp b (by omega))
      (fun b hb => hpk.2 b (.inl (by omega))) (by rw [hpk.1])
  · rw [show cs.length - ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) / 48 = 0 by omega]
    have k16 := kp (regs .x10 + 16#64) (by rw [toNat_add_ofNat (by omega)]; omega)
    exact vinv_init hV (by rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, k8])
      (by rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq, k16]) fun b hb => hpk.2 b (.inl (by omega))
  · omega

end Rv64mc.Proof.Runtime.ExtendDesugaredF

/-- info: 'Rv64mc.Proof.Runtime.ExtendDesugaredF.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ExtendDesugaredF.total
