/-
  Rv64mc.Proof.Runtime.FromIterEB

  `<Vec<E> as SpecFromIterNested>::from_iter` over `verify_layer`'s `(s..e).map(|i| a[i / 64] * v[i % 64])` never
  aborts where `e ≤ 1600`, the vector `v` has at least `64` elements and the heap at entry holds its budget
  (`PreB`): the count's bytes fit (`Fits`), so `handle_error` is not called; `alloc` is called under `Fits` and
  `reserve` through its contract with no abort; in the loop the index stays below `1600` and `i % 64` below `v`'s
  length (`loopB`, `tailB`). The proof is `FromIterET`'s.

  ## Main definitions

  * `fieBudget`, `PreB`, `SpecB`

  ## Main results

  * `loopB`, `tailB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Runtime.FromIterET
import Rv64mc.Proof.Runtime.FromElemOptB
import Rv64mc.Proof.Runtime.CloneB

namespace Rv64mc.Proof.Runtime.FromIterEB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.FromElemT (keep_store)
open Rv64mc.Proof.Runtime.FromIterET (count IterT PreT PostT saved hdr LInv cnt_toNat at8 at16 hdr_reads hdr_kept
  hdr_spare saved_frame hdr_frame grow_stack idx_lt arr_ok vec_ok TailRegs)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecB reserveBudget)
open Rv64mc.Gen.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter (Link tmpl)

/-- Unfolds the constant in the goal, failing unless the goal mentions it: a syntactic test, as unifying with the
    goal can exhaust the recursion depth on the executor's terms. -/
local elab "unfold_in " c:ident : tactic => do
  let n ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo c
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  unless (t.find? (·.isConstOf n)).isSome do throwError "unfold_in: no {n}"
  Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq (← Lean.Meta.deltaExpand t (· == n))]

/-- Fails unless the goal is `a * b < c`. -/
local elab "target_mul_lt" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t := (← Lean.instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``LT.lt 4 && t.appFn!.appArg!.isAppOf ``HMul.hMul do throwError "target_mul_lt"
  Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq t]

/-- `from_iter`'s budget, from the range's `n` elements: the block and `reserve`'s charge. -/
def fieBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  64 * count (m.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 24#64)) + 160

/-- `from_iter`'s precondition with no abort: `PreT`, the range's end at most `1600`, the vector at least `64` long,
    `Fits`, and the array allocated before the entry or on the stack (`Placed`, for `HoldsT.within`). -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (m.getMem (regs .x11 + 24#64)).toNat ≤ 1600 ∧
    64 ≤ (m.getMem (m.getMem (regs .x11 + 8#64) + 16#64)).toNat ∧ Fits env fieBudget regs m ∧
    Runtime.WinB.Placed env m (m.getMem (regs .x11)) 400

/-- **`Vec<E>`'s `spec_from_iter_nested` over `verify_layer`'s products with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) SretVecOut

-- As `FromIterET.loop`.
set_option maxHeartbeats 2000000 in
set_option rv_sym.heap true in
/-- **The loop with no abort**, from its head, the bound `1600`, the range's end at most `1600` and the vector at
    least `64` long: neither bounds check fails. -/
theorem loopB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hn : 96 ≤ need) (hnM : 96 + needM ≤ need) (hnP : 96 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m M0 : MachineState}
    {c q A V s e X : Word}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat)
    (hAw : InWin env A 400) (hA8 : A.toNat % 8 = 0) (hVw : InWin env V 24) (hV8 : V.toNat % 8 = 0)
    (hVo : V.toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ V.toNat)
    (hVb : BufT env m (m.getMem V) (m.getMem (V + 8#64)) 16)
    (hVl : (m.getMem (V + 16#64)).toNat ≤ (m.getMem V).toNat)
    (hs : m.getMem (regs .x11 + 16#64) = s) (he : m.getMem (regs .x11 + 24#64) = e)
    (hc : c.toNat = e.toNat - s.toNat) (hlt : s.toNat < e.toNat) (h63 : 16 * c.toNat < 2 ^ 63)
    (hfr : env.Fresh m M0 q (c.toNat * 16)) (hq8 : q.toNat % 8 = 0)
    (hF0 : (env.next M0).toNat ≤ env.heapEnd.toNat) (hX16 : X.toNat = 1600) (he16 : e.toNat ≤ 1600)
    (hv64 : 64 ≤ (m.getMem (V + 16#64)).toNat) :
    ∀ k R M, LInv env m M0 top ret c q A V s e X regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env m M0 top ret c q A V s e X regs) fun k R M hI ih => ?_
  have hlay := env.layout
  have hfr1 := hfr.1
  have hfr2 := hfr.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hk1, hi1, hj1, hx23, hX, hK, hF, hS, hcode, hnM⟩ := id hI
  clear hK
  have hKeep := SpecExtendT.keep_of_frame hF (by omega)
  have hnmM := hF.1
  rv_introT hI
  simp only [hdr, saved] at hI_16
  rv_symT hp stop [124] with [hL, hKeep] using [hmul, hpb]
  -- the bounds checks' failures: not reached
  all_goals try (intro _ _ _ _ _ _
                 exfalso
                 first
                   | (have := congrArg BitVec.toNat hc
                      omega)
                   | (have h1 := BitVec.le_def.1 hc
                      have h2 : (R .x19 &&& 63#64).toNat ≤ 63 := by
                        rw [BitVec.toNat_and]; exact Nat.and_le_right
                      omega))
  all_goals try
    have hi := idx_lt hI_15 hc_2
    first
    | exact (arr_ok hW hAw hA8 hi).1.1
    | exact (arr_ok hW hAw hA8 hi).1.2
    | exact (arr_ok hW hAw hA8 hi).2.1
    | exact (arr_ok hW hAw hA8 hi).2.2
    | exact (vec_ok hW hVb hnx hVl hc).1.1
    | exact (vec_ok hW hVb hnx hVl hc).1.2
    | exact (vec_ok hW hVb hnx hVl hc).2.1
    | exact (vec_ok hW hVb hnx hVl hc).2.2
  · -- back to the head
    have hi1 : (R .x19 + 1#64).toNat = (R .x19).toNat + 1 := toNat_add_ofNat (by have := e.isLt; omega)
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hi1]; subst h0; omega))
    clear hc
    refine ih (k - 1) _ _ (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    all_goals try rv_closeT
    · have hi := idx_lt hI_15 hc_2
      refine Or.inl ⟨?_, by rw [hi1]; omega⟩
      rcases hI_15 with h | h
      · exact h.1
      · exact absurd h hc_2
    · have ht96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
        Multilinear.slot_toNat (by decide) (by omega) (by decide)
      have hj : (R .x9).toNat < c.toNat := by omega
      have h23 : (R .x23).toNat < (top + 18446744073709551520#64).toNat := by
        have := hF.2.1; omega
      have h23' : (R .x23 + 18446744073709551608#64).toNat < (top + 18446744073709551520#64).toNat := by
        rw [CloneT.toNat_add_neg (k := 8) rfl (by omega)]; omega
      exact keep_store (keep_store (fun a ha => (keep3_1 a ha).trans (hI_16 a ha)) h23') h23
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
  all_goals try rv_closeT
  · have hi1 : (R .x19 + 1#64).toNat = (R .x19).toNat + 1 := toNat_add_ofNat (by have := e.isLt; omega)
    have hx9 : (R .x9 + 1#64).toNat = (R .x9).toNat + 1 := toNat_add_ofNat (by have := e.isLt; omega)
    rw [hs, he, hx9, hI_13]
    unfold count
    rw [hc, hi1]
    omega


set_option rv_sym.heap true in
/-- **From `reserve`'s return, with no abort**: an empty range straight to the copy, else into `loopB`. -/
theorem tailB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hn : 96 ≤ need) (hnM : 96 + needM ≤ need) (hnP : 96 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {A V s e nw : Word}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat)
    (hAw : InWin env A 400) (hA8 : A.toNat % 8 = 0) (hVw : InWin env V 24) (hV8 : V.toNat % 8 = 0)
    (hVo : V.toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ V.toNat)
    (hVb : BufT env m (m.getMem V) (m.getMem (V + 8#64)) 16)
    (hVl : (m.getMem (V + 16#64)).toNat ≤ (m.getMem V).toNat)
    (hs : m.getMem (regs .x11 + 16#64) = s) (he : m.getMem (regs .x11 + 24#64) = e)
    (hnw : nw.toNat = e.toNat - s.toNat) (h63 : 16 * nw.toNat < 2 ^ 63)
    (R : Reg → Word) (M : MachineState) (hR : TailRegs top A V s e nw regs R) (c q : Word)
    (hK : ∀ a, top + 18446744073709551520#64 ≤ a → M.getMem a = (hdr (saved m top ret regs) top c q).getMem a)
    (hF : env.Frame top Tactic.F m M) (hS : env.Static M) (hcode : M.code = m.code)
    (hcq : (nw.toNat = 0 ∧ c = 0#64) ∨
      (c = nw ∧ 0 < nw.toNat ∧ env.Fresh m M q (c.toNat * 16) ∧ q.toNat % 8 = 0))
    (he16 : e.toNat ≤ 1600) (hv64 : 64 ≤ (m.getMem (V + 16#64)).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  have hK' := hK
  simp only [hdr, saved] at hK
  rv_introT hR
  rcases hcq with ⟨hn0, rfl⟩ | ⟨rfl, hpos, hfr, hq8⟩
  · rv_symT hp stop [124] with [hL] using [hmul, hpb]
    all_goals try (exfalso; have := BitVec.lt_def.1 hc_1; omega)
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals try rv_closeT
    rw [hs, he]
    unfold count
    rw [← hnw, hn0]
    rfl
  · have hfr1 := hfr.1
    have hfr2 := hfr.2
    have hFn := hF.2.1
    rv_symT hp stop [124] with [hL] using [hmul, hpb]
    all_goals
      have hlt : s.toNat < e.toNat := by omega
      have hq8' : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
    all_goals try (exfalso; have := BitVec.le_def.1 hc; omega)
    · -- `s` past `1600`: not reached, `s < e ≤ 1600`
      exfalso
      have := BitVec.lt_def.1 hc
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
      omega
    · refine loopB (X := 1600#64) hp hL hn hnM hnP hmul hpb hk hstk hnx hown hwin hal hW h16 hge hAw hA8 hVw
        hV8 hVo hVb hVl hs he hnw hlt h63 hfr hq8 hFn rfl he16 hv64 (e.toNat - s.toNat - 1) _ _ ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK', hF, hS, hcode, Nat.le_refl _⟩
      all_goals simp only [Tactic.rf]
      all_goals try rv_closeT
      exact Or.inl ⟨rfl, BitVec.le_def.1 hc⟩

-- As `FromIterET.total`.
set_option maxHeartbeats 2000000 in
set_option rv_sym.heap true in
/-- **`spec_from_iter_nested` for `verify_layer`'s `Vec<E>` with no abort**, with 96 bytes of stack beyond its
    callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH needM needP : Nat} (hnA : 96 + needA ≤ need) (hnR : 96 + needR ≤ need)
    (hnH : 96 + needH ≤ need) (hnM : 96 + needM ≤ need) (hnP : 96 + needP ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecB env 8 16 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) : SpecB env p i need := by
  rv_autoT hp stop [104] with [hL] using [hac, hres, hhe]
  -- the size check's failure: not reached, the range is at most `1600` long
  all_goals try (show False
                 have hcn := cnt_toNat (m.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 24#64))
                 exact hc (CloneB.chk_ok (s := 4) (by decide) (by
                   rw [hcn, show (9223372036854775800#64 : Word).toNat = 9223372036854775800 from rfl]
                   omega)))
  all_goals
    have hov := Multilinear.SelectorPoint.ovf hc_1
    have hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hVo : (m.getMem (regs .x11 + 8#64)).toNat + 24 ≤ (env.next m).toNat ∨
        top.toNat ≤ (m.getMem (regs .x11 + 8#64)).toNat := by rw [← hpre_2]; exact hpre_22
    have hVb : BufT env m (m.getMem (m.getMem (regs .x11 + 8#64)))
        (m.getMem (m.getMem (regs .x11 + 8#64) + 8#64)) 16 := by
      simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero] at hpre_19
      exact hpre_19
    have hVl : (m.getMem (m.getMem (regs .x11 + 8#64) + 16#64)).toNat ≤
        (m.getMem (m.getMem (regs .x11 + 8#64))).toNat := by
      rwa [ReserveT.vecLen_eq, ReserveT.vecCap_eq] at hpre_21
  -- `alloc`'s `Fits`, `reserve`'s bytes and `Fits` (the header holds `0` or `n` and length `0`)
  all_goals try (have hcn := cnt_toNat (m.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 24#64))
                 have hf := hpre_26
                 unfold Fits fieBudget count at hf
                 have hEnd := hpre_29.heapEnd_le
                 have hr1 := fun N c q => (hdr_reads N top c q).1
                 have hr3 := fun N c q => (hdr_reads N top c q).2.2
                 simp only [hdr] at hr1 hr3
                 first
                   | (unfold_in allocBudget
                      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.1, hcn]
                      omega)
                   | (unfold_in reserveBudget
                      simp only [vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, BitVec.add_zero,
                        at16, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hr1, hr3, hcn,
                        show (0#64 : Word).toNat = 0 from rfl]
                      first
                        | omega
                        | (have hn2 := hret2_19
                           simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.1,
                             hcn] at hn2
                           omega))
                   | (target_mul_lt
                      simp only [hcn, show (0#64 : Word).toNat = 0 from rfl]
                      omega))
  on_goal 11 =>
    refine tailB hp hL (by omega) hnM hnP hmul hpb hk hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_29 hpre_28
      hpre_29.next_ge hpre_14 hpre_15 hpre_16 hpre_18 hVo hVb hVl rfl rfl (cnt_toNat _ _) hov.2 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ _ (r2 .x10)
      (hdr_kept rfl keep2_1 keep3_1 ?_ ?_) ?_ hret3_15 (hret3_26.trans hret2_20) ?_ hpre_24 hpre_25
  on_goal 5 =>
    refine tailB hp hL (by omega) hnM hnP hmul hpb hk hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_29 hpre_28
      hpre_29.next_ge hpre_14 hpre_15 hpre_16 hpre_18 hVo hVb hVl rfl rfl (cnt_toNat _ _) hov.2 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ 0#64 8#64
      (hdr_kept rfl (fun _ _ => rfl) keep1_1 ?_ ?_) ?_ hret1_15 hret1_26 ?_ hpre_24 hpre_25
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rv_closeT
  all_goals
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hF0 : env.Frame top Tactic.F m (saved m top ret regs) := saved_frame hlim hpre_5
    have s96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
  -- no bytes: the dangling pointer
  · have h0 := hov.1; rw [hc] at h0; simp only [BitVec.toNat_ofNat] at h0
    exact (hret1_17 (hdr_spare _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).1
  · have h0 := hov.1; rw [hc] at h0; simp only [BitVec.toNat_ofNat] at h0
    exact (hret1_17 (hdr_spare _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).2
  · exact Multilinear.frame_call_own (hdr_frame hlim hF0) hret1_14 (by omega) fun b hb => grow_stack hlim rfl hb
  · have h0 := hov.1; rw [hc] at h0; simp only [BitVec.toNat_ofNat] at h0
    exact Or.inl ⟨by omega, trivial⟩
  -- a block from `alloc`
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).1
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).2
  · exact Multilinear.frame_call_own (hdr_frame hlim (Tactic.frame_call hF0 hret2_14 (by omega))) hret3_14
      (by omega) fun b hb => grow_stack hlim rfl hb
  · have hpos := hc_2
    rw [← BitVec.toNat_inj, hov.1] at hpos
    have hn3 := hret3_14.1
    have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at hn3
    refine Or.inr ⟨trivial, by simp only [BitVec.toNat_ofNat] at hpos; omega, ⟨hret2_16, ?_⟩, hret2_17⟩
    rw [hov.1] at hret2_18
    omega


/-- An object `Owned` at the stack pointer is `Placed`. -/
theorem placed_of_owned {env : Env} {m : MachineState} {sp top a : Word} {n : Nat} (h : env.Owned m sp a n)
    (ht : sp = top) (hs : env.stackLimit.toNat ≤ top.toNat) : Runtime.WinB.Placed env m a n := by
  rcases h.1 with h1 | h1
  · exact .inl h1
  · subst ht; exact .inr (by omega)

/-- `PreB` at the heap end `hE = NEXT + fieBudget`: the result's slot, the iterator and the vector's header `Owned`,
    so `Placed`; the array `Placed` by the precondition. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + fieBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, ⟨hiw, hia, hio, hAw, hAa, hv, hvo⟩⟩, h1, h2, hf, hA⟩, -⟩, -⟩ := h
  have hs' : env.stackLimit.toNat ≤ top.toNat := by omega
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw (placed_of_owned hp ht hs') hn hge, ha,
    ⟨Runtime.WinB.InWin.lower hiw (placed_of_owned hio ht hs') hn hge, hia, hio,
      Runtime.WinB.InWin.lower hAw hA hn hge, hAa, Runtime.WinB.VecT.lower hv (placed_of_owned hvo ht hs') hn hge,
      hvo⟩⟩, h1, h2, ?_, hA⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`from_iter`'s heap use**: `NEXT` at most `fieBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + fieBudget regs m)
      SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Runtime.FromIterEB

/-- info: 'Rv64mc.Proof.Runtime.FromIterEB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.FromIterEB.total
