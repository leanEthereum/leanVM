/-
  Rv64mc.Proof.Bus.TableSumcheckW.Head.W

  `weights` in `table_sumcheck`'s functional proof (instructions 142 to 202), `TableSumcheckT.W`'s parts with values:
  `vec![ONE; tables.len()]` (`w0_okF`), then for each variable `v` of the point (`l3F`) the factor's limbs
  (`1 + equality_point[v] + point[v]`, or `point[v]`) and the product into every weight of a height (`l4F`, by
  `E::mul`'s values), and the next variable (`nx_okF`), to instruction 203 (`S203F`): the weights `wts a pt` at `W`,
  the rest of the run `afterWeights`.

  The weights after the variables below `v` are `wsv` (`tableWeightsRust_fold`'s outer fold cut at `v`), after the
  heights below `j` of the variable `v` too `wsj` (its inner fold cut at `j`). The weights' buffer lies above the
  point's (`from_elem`'s allocation is fresh), so the weights' stores keep the point (`Ag`, `lo` the weights').

  ## Main definitions

  * `wsv`, `wsj`, `AgC`, `MulQ`, `L3W`, `L4F`

  ## Main results

  * `wsj_succ`, `wsj_end`, `wsv_end`, `AgC.keep`, `fe_seal`, `lim_fac`, `wstepF`, `eqp_read`, `w0_okF`, `l4F`,
    `nx_okF`, `l3bF`, `l3F`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Head.Point

namespace Rv64mc.Proof.Bus.TableSumcheckW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM tr Out S142 S203 L3 L4 FW WW PointOk base_slot base_callF
  pok_of_vec last_eq wstep keep_args4)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ### The weights' folds, cut -/

/-- The weights after the point's variables below `v`. -/
def wsv (a : Arg) (pt : List E) (v : Nat) : List E :=
  (pt.zipIdx.take v).foldl (wVar a.heights a.eqp) (List.replicate a.tables.length 1)

/-- The weights after the variables below `v` and the heights below `j` of the variable `v`. -/
def wsj (a : Arg) (pt : List E) (v j : Nat) : List E :=
  (a.heights.zipIdx.take j).foldl (wUpd a.eqp (pt.getD v 0) v) (wsv a pt v)

theorem wUpd_length (eqp : List E) (c : E) (v : Nat) (ws : List E) (q : Nat × Nat) :
    (wUpd eqp c v ws q).length = ws.length := List.length_modify _ _ _

theorem foldl_wUpd_length (eqp : List E) (c : E) (v : Nat) (l : List (Nat × Nat)) (ws : List E) :
    (l.foldl (wUpd eqp c v) ws).length = ws.length := by
  induction l generalizing ws with
  | nil => rfl
  | cons q l ih => rw [List.foldl_cons, ih, wUpd_length]

theorem wsv_length (a : Arg) (pt : List E) (v : Nat) : (wsv a pt v).length = a.tables.length := by
  unfold wsv
  generalize pt.zipIdx.take v = l
  suffices ∀ ws : List E, (l.foldl (wVar a.heights a.eqp) ws).length = ws.length by
    rw [this, List.length_replicate]
  induction l with
  | nil => intro ws; rfl
  | cons q l ih => intro ws; rw [List.foldl_cons, ih]; exact foldl_wUpd_length _ _ _ _ _

theorem wsj_length (a : Arg) (pt : List E) (v j : Nat) : (wsj a pt v j).length = a.tables.length := by
  unfold wsj; rw [foldl_wUpd_length, wsv_length]

/-- The weight `j` times the factor of the height `j` at the variable `v`. -/
theorem wsj_succ (a : Arg) (pt : List E) (v : Nat) {j : Nat} (hj : j < a.heights.length) :
    wsj a pt v (j + 1) = (wsj a pt v j).set j ((wsj a pt v j).getD j 0 *
      if a.heights[j] > v then 1 + a.eqp.getD v 0 + pt.getD v 0 else pt.getD v 0) := by
  have hz : j < a.heights.zipIdx.length := by simpa using hj
  unfold wsj
  rw [foldl_take_succ _ _ _ hz, zipIdx_getElem]
  generalize (List.take j a.heights.zipIdx).foldl (wUpd a.eqp (pt.getD v 0) v) (wsv a pt v) = ws
  unfold wUpd
  dsimp only
  rw [List.modify_eq_set]
  rcases Nat.lt_or_ge j ws.length with h | h
  · rw [List.getElem?_eq_getElem h, Option.getD_some, List.getD_eq_getElem _ _ h]
  · rw [List.set_eq_of_length_le h, List.set_eq_of_length_le h]

/-- After the last height, the weights after the variable `v`. -/
theorem wsj_end (a : Arg) (pt : List E) {v : Nat} (hv : v < pt.length) :
    wsj a pt v a.heights.length = wsv a pt (v + 1) := by
  have hz : v < pt.zipIdx.length := by simpa using hv
  unfold wsj wsv
  rw [foldl_take_succ _ _ _ hz, zipIdx_getElem, List.getD_eq_getElem _ _ hv,
    List.take_of_length_le (l := a.heights.zipIdx) (by simp)]
  rfl

/-- After the last variable, the weights. -/
theorem wsv_end (a : Arg) (pt : List E) : wsv a pt pt.length = wts a pt := by
  unfold wsv wts
  rw [List.take_of_length_le (by simp), tableWeightsRust_fold]

/-! ### Memory -/

/-- **`X` agrees with `M`** at or above `top`, below `lo`, and at the claim's limbs (`sp + 8`, `sp`). -/
def AgC (top : Word) (lo : Nat) (M X : MachineState) : Prop :=
  ∀ b : Word, top.toNat ≤ b.toNat ∨ b.toNat < lo ∨ b = top + 18446744073709551288#64 ∨
    b = top + 18446744073709551280#64 → X.getMem b = M.getMem b

theorem AgC.trans {top : Word} {lo : Nat} {M X Y : MachineState} (h1 : AgC top lo M X) (h2 : AgC top lo X Y) :
    AgC top lo M Y :=
  fun b hb => (h2 b hb).trans (h1 b hb)

/-- A store of the frame above the claim, or of the heap, at or above `lo`, below `top`. -/
theorem AgC.set {top : Word} {lo : Nat} {M : MachineState} {a v : Word} (hlim : 336 ≤ top.toNat)
    (hlo : lo ≤ a.toNat) (hhi : a.toNat + 8 ≤ top.toNat) (hs : a.toNat + 336 < top.toNat ∨ top.toNat ≤ a.toNat + 320) :
    AgC top lo M (M.setMem a v) := by
  have e8 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by tn
  have e0 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  intro b hb
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  rcases hb with h | h | rfl | rfl
  · omega
  · omega
  · rw [e8]; omega
  · rw [e0]; omega

/-- **A call from `sp`** writing at most `out`, words of the frame above the claim. -/
theorem AgC.call {env : Env} {top : Word} {lo : Nat} {M X : MachineState} {out : Word → Prop}
    (hf : env.Frame (top + 18446744073709551280#64) out M X) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → ¬ out a → X.getMem a = M.getMem a)
    (hout : ∀ a, out a → top.toNat ≤ a.toNat + 320 ∧ a.toNat + 8 ≤ top.toNat)
    (hlo : lo ≤ (env.next M).toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) : AgC top lo M X := by
  have hl := env.layout
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have e8 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by tn
  intro b hb
  rcases hb with h | h | rfl | rfl
  · exact hk b (Tactic.le_of_toNat (by omega)) fun ho => by have := hout b ho; omega
  · exact hf.getMem_below_next hnx (by omega) fun ho => by have := hout b ho; omega
  · exact hk _ (Tactic.le_of_toNat (by omega)) fun ho => by have := hout _ ho; omega
  · exact hk _ (Tactic.le_of_toNat (by omega)) fun ho => by have := hout _ ho; omega

/-- **The transcript, `E`s below `lo` and the claim kept** across an agreement. -/
theorem AgC.keep {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lo : Nat}
    {tc : Model.TState} {claim : E} {P : Word} {pt : List E} (h : AgC top lo M X) (hA : PreA env a regs m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m X) (hT : TrF env a top m M tc) (hcl : ClaimF top M claim)
    (hP : EListAt M P (pt.map Model.limbs)) (hlo : pt = [] ∨ P.toNat + 16 * pt.length ≤ lo) :
    TrF env a top m X tc ∧ ClaimF top X claim ∧ EListAt X P (pt.map Model.limbs) := by
  refine ⟨trF_keep hA hC hx2 hlim hT hB fun b hb => h b (.inl hb),
    ⟨(h _ (.inr (.inr (.inl rfl)))).trans hcl.1, (h _ (.inr (.inr (.inr rfl)))).trans hcl.2⟩,
    hP.keep fun b hb => h b (.inr (.inl ?_))⟩
  unfold InRange at hb
  simp only [Layouts.E.byteSize, List.length_map] at hb
  rcases hlo with hlo | hlo
  · subst hlo; simp at hb; omega
  · omega

/-! ### `vec![ONE; tables.len()]` -/

/-- `from_elem::<E>`'s functional contract, its values sealed. -/
theorem fe_seal {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : Runtime.FromElemEW.FnT env p j n) :
    HoldsT env p j n (Runtime.FromElemT.FromElemPreT env) (Runtime.FromElemEW.PostQ env) SretVecOut
      (Stop := AbortStop) :=
  Isa.TContract.mono h (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hCl, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, hCl, Runtime.FromElemEW.postS.2 hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- The outer loop's head with values, the weights after the variables below `k`: `L3`; the point `pt` at
    `(P, N)` below the weights' buffer `W` (unless no tables), the weights `wsv a pt k` at `W`, the claim, the
    transcript at `tc`, the run from there `afterPoint` at `pt`. -/
def L3W (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W : Word) (v k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L3 env ret top regs m P N W v R M ∧ ∃ (pt : List E) (claim : E) (tc : Model.TState),
    a.G = (afterPoint a.tables a.heights a.forms a.cps a.fps a.eqp claim pt).run tc ∧
    TrF env a top m M tc ∧ ClaimF top M claim ∧ SliceArgs EListAt M P N (pt.map Model.limbs) ∧
    (a.tables.length = 0 ∨ pt = [] ∨ P.toNat + 16 * pt.length ≤ W.toNat) ∧
    EListAt M W ((wsv a pt k).map Model.limbs)

/-- The weights to start: `tables.len()` ones. -/
theorem wsv_zero (a : Arg) (pt : List E) : wsv a pt 0 = List.replicate a.tables.length 1 := rfl

/-- The weights of no variables. -/
theorem wts_nil (a : Arg) : wts a [] = List.replicate a.tables.length 1 := by
  rw [← wsv_end]; rfl

set_option rv_sym.heap true in
/-- **`vec![ONE; tables.len()]` with values** (instructions 142 to 149): to the outer loop's head, or with no
    variables to instruction 203. -/
theorem w0_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 336 + needF ≤ need)
    (hfe : Runtime.FromElemEW.FnT env p L.e_AsSpecFromElem_FromElemGlobal.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {P N : Word}
    (hloop : ∀ W R M, L3W env a ret top regs m P N W 0 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ W R M, S203F env a ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S142F env a ret top regs m P N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hF, hPt⟩, pt, cl, tc, hG, hTr, hCl, hSl⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have htl := tables_len hA
  rv_introT hR
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hNl : N.toNat = pt.length := by
    have hb := hSl.2.1
    simp only [List.length_map, Layouts.E.byteSize] at hb
    rw [hSl.1, BitVec.toNat_ofNat, List.length_map]; omega
  have hlo : pt = [] ∨ P.toNat + 16 * pt.length ≤ (env.next M).toNat := by
    rcases hPt with h0 | ⟨-, -, -, h⟩
    · left; exact List.eq_nil_of_length_eq_zero (by omega)
    · right; rw [← hNl]; exact h
  have hfe' := fe_seal hfe
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hPt (And.intro hTr (And.intro hCl
    (And.intro hSl hlo))))))
  clear hB hF hPt hTr hCl hSl hlo
  rv_symT hp stop [332, 406] with [hL, hlim] using [hfe']
  all_goals
    obtain ⟨hB, hF, hPt, hTr, hCl, hSl, hlo⟩ := hX.down
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551360#64) (v := regs .x12) hC hB hlim (by tn) (by tn)
    have F1 := hF.store (c := 18446744073709551360#64) (v := regs .x12) (by decide)
    have hso : ∀ a, SretVecOut (updReg (Tactic.rf (R .x0) L.s5.hi (top + 18446744073709551280#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (top + 18446744073709551464#64) (1#64) (regs .x12) (R .x13) (R .x14)
        (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26)
        (regs .x12) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 592#64))
        (M.setMem (top + 18446744073709551360#64) (regs .x12)) a →
        top.toNat - 152 ≤ a.toNat ∧ a.toNat + 128 < top.toNat := fun a ha => by
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      rw [show (top + 18446744073709551464#64).toNat = top.toNat - 152 by tn] at ha
      omega
    obtain ⟨hB1, rd1⟩ := base_callF hC b1 hlim hret1_14 hret1_25 hret1_15 (fun a ha => by
      have := hso a ha; exact .inl ⟨by omega, by omega⟩) keep1_1 hx2
    have nso : ∀ a : Word, top.toNat - 336 ≤ a.toNat →
        (a.toNat + 8 ≤ top.toNat - 152 ∨ top.toNat - 128 ≤ a.toNat) →
        m1.getMem a = (M.setMem (top + 18446744073709551360#64) (regs .x12)).getMem a := fun a h1 h2 =>
      rd1 a h1 fun ha => by have := hso a ha; omega
    have F2 : FW top regs P N m1 := F1.keep (by omega) fun a h1 h2 => nso a h1 (by omega)
    have hV : VecT env m1 (top + 18446744073709551464#64) 16 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hW1 := pok_of_vec hV hret1_22 hret1_23 (hn0.trans_eq (congrArg _ n1).symm) hret1_14.2.1
    rw [Runtime.VecHdrT.vecPtr_eq] at hW1 hret1_23
    rw [Runtime.VecHdrT.vecLen_eq] at hret1_22
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hW1 hret1_22 hret1_23
    have W1 : WW top regs (m1.getMem (top + 18446744073709551472#64)) m1 := by
      refine ⟨?_, rfl, hret1_22⟩
      rw [nso _ (by tn) (by left; tn), MachineState.getMem_setMem_eq]
    have hP1 : PointOk env m m1 P N := hPt.mono (by have := hret1_14.1; rw [n1] at this; omega)
    have ag1 : AgC top (env.next M).toNat M m1 :=
      (AgC.set (by omega) (by have := hW.next_ge; tn) (by tn) (by right; tn)).trans
        (AgC.call hret1_14 hlim keep1_1 (fun a ha => by have := hso a ha; omega) (by rw [n1])
          (by rw [n1]; exact hnM))
    obtain ⟨hTr1, hCl1, hP1E⟩ := ag1.keep hA hC hx2 (by omega) hB1 hTr hCl hSl.2 hlo
    have hWE : EListAt m1 (m1.getMem (top + 18446744073709551472#64))
        ((List.replicate a.tables.length (1 : E)).map Model.limbs) := by
      rw [Runtime.FromElemEW.postS] at hret1_24
      unfold Runtime.FromElemEW.Post at hret1_24
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.VecHdrT.vecPtr_eq,
        BitVec.add_assoc, BitVec.reduceAdd] at hret1_24
      rw [List.map_replicate, Model.limbs_one, ← htl]
      exact hret1_24
    have hPW : a.tables.length = 0 ∨ pt = [] ∨
        P.toNat + 16 * pt.length ≤ (m1.getMem (top + 18446744073709551472#64)).toNat := by
      rcases hret1_23 with h0 | ⟨h1, -⟩
      · left; omega
      · right; exact hlo.imp id fun h => by rw [n1] at h1; omega
  · obtain ⟨f70, f58, f80, f78, f88, f48, f38, f30, f18, f10, f28, f20, f40, f60⟩ := F2
    rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.2] at hc
    have hpt : pt = [] := List.eq_nil_of_length_eq_zero (by rw [← hNl, hc]; rfl)
    subst hpt
    rw [afterPoint_eq] at hG
    exact hok _ _ _
      ⟨⟨rfl, hB1, ⟨f70, f58, f80, f78, f88, f48, f38, f30, f18, f10, f28, f20, f40, f60⟩, W1, hP1, hW1⟩,
        [], cl, tc, hG, hTr1, hCl1, ⟨hSl.1, hP1E⟩,
        ⟨by rw [List.length_map, tableWeightsRust_length]; exact hA.1.1.1.1, by rw [wts_nil]; exact hWE⟩⟩
  · obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551384#64)
      (v := m1.getMem (top + 18446744073709551472#64) + 8#64) hC hB1 hlim (by tn) (by tn)
    have F3 := F2.store (c := 18446744073709551384#64) (v := m1.getMem (top + 18446744073709551472#64) + 8#64)
      (by decide)
    have hN : N.toNat ≠ 0 := fun h => hc (by rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact BitVec.eq_of_toNat_eq h)
    obtain h0 | ⟨hPw, hPa, hPl, hPh⟩ := hP1
    · exact absurd h0 hN
    have hlP := hPw.lt
    obtain ⟨f70, f58, f80, f78, f88, f48, f38, f30, f18, f10, f28, f20, f40, f60⟩ := F2
    obtain ⟨w1, w2, w3⟩ := W1
    have ag2 : AgC top (env.next M).toNat m1 (m1.setMem (top + 18446744073709551384#64)
        (m1.getMem (top + 18446744073709551472#64) + 8#64)) :=
      AgC.set (by omega) (by have := hW.next_ge; tn) (by tn) (by right; tn)
    obtain ⟨hTr2, hCl2, hP2E⟩ := ag2.keep hA hC hx2 (by omega) b2 hTr1 hCl1 hP1E hlo
    have hWE2 : EListAt (m1.setMem (top + 18446744073709551384#64)
        (m1.getMem (top + 18446744073709551472#64) + 8#64)) (m1.getMem (top + 18446744073709551472#64))
        ((List.replicate a.tables.length (1 : E)).map Model.limbs) :=
      hWE.keep fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      unfold InRange at hb
      simp only [List.length_map, List.length_replicate, Layouts.E.byteSize] at hb
      have := hret1_14.2.1
      rcases hW1 with h | ⟨-, -, -, h⟩
      · rw [← htl] at hb; omega
      · rw [← htl] at hb; rw [show (top + 18446744073709551384#64).toNat = top.toNat - 232 by tn]
        omega))
    refine hloop (m1.getMem (top + 18446744073709551472#64)) _ _
      ⟨⟨⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, by omega, by omega, b2, F3, ?_, ?_, ?_, ?_⟩, pt, cl, tc, hG, hTr2, hCl2,
        ⟨hSl.1, hP2E⟩, hPW, by rw [wsv_zero]; exact hWE2⟩
    all_goals try simp only [Tactic.rf]
    · exact w3
    · rw [hF.2.2.1]
    · rfl
    · rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
    · rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2.2.2, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact ⟨by rw [Transcript.getMem_setMem_off (by decide)]; exact w1,
        by rw [Transcript.getMem_setMem_off (by decide)], by rw [Transcript.getMem_setMem_off (by decide)]; exact w3⟩
    · exact MachineState.getMem_setMem_eq
    · exact .inr ⟨hPw, hPa, hPl, by rw [n2]; exact hPh⟩
    · exact hW1.mono (by rw [n2])

/-! ### The weights' inner loop -/

/-- `E::mul`'s values, sealed. -/
@[irreducible] def MulQ (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Spec.Field.EMul.Post regs m r' m'

theorem mul_seal {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : Field.EMulT.specT env p j n) :
    HoldsT env p j n (fun _ _ => True) MulQ := by
  unfold MulQ; exact h

/-- The factor's limbs as the code computes them: `1 + e + c`. -/
theorem lim_fac (e c : E) :
    Model.limbs (1 + e + c) = (((Model.limbs c).1 ^^^ (Model.limbs e).1) ^^^ 1#64,
      (Model.limbs e).2 ^^^ (Model.limbs c).2) := by
  rw [← Model.eAdd_eq, ← Model.eAdd_eq, Model.limbs_one]
  simp only [Model.eAdd, Model.eOne, BitVec.zero_xor]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [BitVec.xor_comm (1#64 ^^^ _), BitVec.xor_comm 1#64, ← BitVec.xor_assoc]

/-- **One weight's product stored**: the weight `j` read before the call, its product with the factor `f` stored
    after it. -/
theorem wstepF {M M2 : MachineState} {W x25 r10 r11 : Word} {ws : List E} {j : Nat} {f : E}
    (hW : EListAt M W (ws.map Model.limbs)) (hW2 : EListAt M2 W (ws.map Model.limbs)) (hj : j < ws.length)
    (h25 : x25.toNat = W.toNat + 16 * j + 8)
    (h10 : r10 = (Model.eMul (M.getMem (x25 + 18446744073709551608#64), M.getMem x25) (Model.limbs f)).1)
    (h11 : r11 = (Model.eMul (M.getMem (x25 + 18446744073709551608#64), M.getMem x25) (Model.limbs f)).2) :
    EListAt ((M2.setMem (x25 + 18446744073709551608#64) r10).setMem x25 r11) W
      ((ws.set j (ws.getD j 0 * f)).map Model.limbs) := by
  obtain ⟨e1, e2⟩ := Multilinear.MultilinearEvalEW.elist_get hW hj (x := x25 + 18446744073709551608#64) (y := x25)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega)
  rw [e1, e2, Model.eMul_eq] at h10 h11
  rw [h10, h11]
  exact Multilinear.MultilinearEvalEW.elist_set2 hW2 hj h25

/-- The factor's limbs below the height: `1 + e + c`. -/
theorem facA {x8 h x9 x20 x26 : Word} {c e : E} (hlt : x8 < h) (h9 : x9 = (Model.limbs c).2)
    (h20 : x20 = ((Model.limbs c).1 ^^^ (Model.limbs e).1) ^^^ 1#64) (h26 : x26 = (Model.limbs e).2) :
    (x20, ((0#64 - BinOp.ult.eval x8 h) &&& x26) ^^^ x9) = Model.limbs (1 + e + c) := by
  have hu : BinOp.ult.eval x8 h = 1#64 := by
    simp only [BinOp.eval, BitVec.ult, decide_eq_true (BitVec.lt_def.1 hlt), ite_true]
    rfl
  rw [hu, lim_fac, h9, h20, h26]
  simp only [Prod.mk.injEq, true_and]
  rw [show (0#64 : Word) - 1#64 = BitVec.allOnes 64 from rfl, BitVec.allOnes_and]

/-- The factor's limbs at or above the height: `c`. -/
theorem facB {x8 h x9 x26 x27 : Word} {c : E} (hle : h ≤ x8) (h9 : x9 = (Model.limbs c).2)
    (h27 : x27 = (Model.limbs c).1) :
    (x27, ((0#64 - BinOp.ult.eval x8 h) &&& x26) ^^^ x9) = Model.limbs c := by
  have hu : BinOp.ult.eval x8 h = 0#64 := by
    simp only [BinOp.eval, BitVec.ult, decide_eq_false (Nat.not_lt.2 (BitVec.le_def.1 hle))]
    rfl
  rw [hu, h9, h27, show (0#64 : Word) - 0#64 = 0#64 from rfl, BitVec.zero_and, BitVec.zero_xor]

/-- The inner loop's head with values (instruction 197): `L4`; `L3W`'s values with the weights after the heights
    below `j` of the variable `v` (`wsj`), the point's and the equality point's limbs of `v` and the factor's first
    limb in `x27`, `x9`, `x26`, `x20`. -/
def L4F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W : Word) (v j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L4 env ret top regs m P N W v j R M ∧ ∃ (pt : List E) (claim : E) (tc : Model.TState),
    a.G = (afterPoint a.tables a.heights a.forms a.cps a.fps a.eqp claim pt).run tc ∧
    TrF env a top m M tc ∧ ClaimF top M claim ∧ SliceArgs EListAt M P N (pt.map Model.limbs) ∧
    (a.tables.length = 0 ∨ pt = [] ∨ P.toNat + 16 * pt.length ≤ W.toNat) ∧
    EListAt M W ((wsj a pt v j).map Model.limbs) ∧
    R .x27 = (Model.limbs (pt.getD v 0)).1 ∧ R .x9 = (Model.limbs (pt.getD v 0)).2 ∧
    R .x26 = (Model.limbs (a.eqp.getD v 0)).2 ∧
    R .x20 = ((Model.limbs (pt.getD v 0)).1 ^^^ (Model.limbs (a.eqp.getD v 0)).1) ^^^ 1#64

set_option hygiene false in
/-- The inner loop's two paths after `E::mul`, with values: back to the head or on to instruction 163. `fac` closes
    the factor's limbs (`facA` below the height, `facB` at or above it). -/
local macro "wcloseF" r:ident mm:ident hf:ident hm:ident hco:ident hs:ident hk:ident hk2:ident fac:tactic :
    tactic => `(tactic| (
      obtain ⟨hB, hF, hWW, h68, hPt, hWt, hTr, hCl, hSl, hPW, hWE, hht, hG, h27, h9, h26, h20⟩ := hX.down
      have hA := hA'.down
      have hjx : j < (regs .x12).toNat := by
        have := last_eq (n := regs .x14) (by omega) (by omega)
        rw [BitVec.lt_def] at hc_1; omega
      have h25 := h25.resolve_left (by omega)
      have hWb : W.toNat + 16 * (regs .x12).toNat ≤ (env.next M).toNat := by
        rcases hWt with h0 | ⟨-, -, -, h⟩
        · omega
        · omega
      have hW0 : (env.next m).toNat ≤ W.toNat := by
        rcases hWt with h0 | ⟨-, -, h, -⟩
        · omega
        · omega
      have e8 : (R .x25 + 18446744073709551608#64).toNat = W.toNat + 16 * j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨b2, F2, W2, h682, P2, W2'⟩ := wstep (v := $r .x10) (w := $r .x11)
        (a := R .x25 + 18446744073709551608#64) (b := R .x25) hC hx2 hlim hB hF hWW h68 hPt hWt
        $hf $hco $hs $hk e8 (by omega) hjx
      have htl := tables_len hA
      have hjt : j < (wsj a pt v j).length := by rw [wsj_length, ← htl]; exact hjx
      have hWE2 : EListAt $mm W ((wsj a pt v j).map Model.limbs) := hWE.keep fun b hb => $hk2 b (.inl (by
        unfold InRange at hb
        simp only [List.length_map, wsj_length, Layouts.E.byteSize] at hb
        rw [← htl] at hb; omega))
      have hmq := $hm
      unfold MulQ Spec.Field.EMul.Post at hmq
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hmq
      obtain ⟨hm10, hm11⟩ := hmq
      have hv8 : (R .x8).toNat = v := h8
      have hjl' : j < a.heights.length := hjl
      $fac
      have hWE' := wstepF hWE hWE2 hjt (by omega) hm10 hm11
      rw [← hif, ← wsj_succ a pt v hjl'] at hWE'
      have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
      have ag : AgC top W.toNat M ((($mm).setMem (R .x25 + 18446744073709551608#64) ($r .x10)).setMem (R .x25)
          ($r .x11)) :=
        AgC.trans (X := $mm) (AgC.call $hf hlim (fun a ha _ => $hk a ha) (fun _ h => h.elim) (by omega) hnM)
          ((AgC.set (by omega) (by omega) (by omega) (by omega)).trans
            (AgC.set (by omega) (by omega) (by omega) (by omega)))
      obtain ⟨hTr', hCl', hP'⟩ := ag.keep hA hC hx2 (by omega) b2 hTr hCl hSl.2 (hPW.resolve_left (by omega))
      first
        | (have hjN : j + 1 = a.heights.length := by
             have := congrArg BitVec.toNat hc
             rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
             rw [← heights_len hA]; simp only [BitVec.toNat_ofNat] at this; omega
           have hvp : v < pt.length := by
             have hb := hSl.2.1
             simp only [List.length_map, Layouts.E.byteSize] at hb
             rw [hSl.1, BitVec.toNat_ofNat, List.length_map] at hvN; omega
           rw [hjN, wsj_end a pt hvp] at hWE'
           refine hok _ _ ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hvN, hvE, b2, F2, W2, h682, P2, W2'⟩, pt, cl, tc, hG, hTr', hCl',
             ⟨hSl.1, hP'⟩, hPW, hWE'⟩, hvE'⟩
           all_goals simp only [Tactic.rf]
           · exact h8
           · exact h24
           · exact h18)
        | (have e22 : (R .x22 + 18446744073709551608#64).toNat = 8 * ((regs .x14).toNat - (j + 1)) := by
             rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
           have hj1 : j + 1 < (regs .x14).toNat := by
             refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
             rw [e22]; simp only [BitVec.toNat_ofNat]; omega
           refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hvN, hvE, b2, F2, W2,
             h682, P2, W2'⟩, hvE', ?_, ?_, ?_, hj1⟩, pt, cl, tc, hG, hTr', hCl', ⟨hSl.1, hP'⟩, hPW, hWE', ?_, ?_, ?_,
             ?_⟩⟩
           all_goals simp only [Tactic.rf]
           · exact h8
           · exact h24
           · exact h18
           · exact e22
           · right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
           · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
           · exact h27
           · exact h9
           · exact h26
           · exact h20)))

set_option rv_sym.heap true in
/-- **The weights' inner loop with values**, from its head: the weight of height `j` times the variable's factor,
    back to the head or on to instruction 163. -/
theorem l4F (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 336 + needM ≤ need) (hnP : 336 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpanic : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {P N W : Word} {v : Nat}
    (hok : ∀ R M, L3W env a ret top regs m P N W v (v + 1) R M ∧ v < (m.getMem top).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = (regs .x14).toNat - j ∧ L4F env a ret top regs m P N W v j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 394, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = (regs .x14).toNat - j ∧
    L4F env a ret top regs m P N W v j R M) fun k R M ⟨j, hk, hI, pt, cl, tc, hG, hTr, hCl, hSl, hPW, hWE, h27, h9,
      h26, h20⟩ ih => ?_
  obtain ⟨⟨hR, h8, h24, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hvE', h22, h25, h19, hj⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hmul' := mul_seal hmul
  obtain h0 | ⟨hHw, hHa⟩ := hC.log
  · exact absurd (congrArg BitVec.toNat h0) (by simp only [BitVec.toNat_ofNat]; omega)
  have hlH := hHw.lt
  have hend := hW.heapEnd_le
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hjl : j < a.heights.length := by rw [← heights_len hA]; exact hj
  have hht := ht_read hA hC hx2 (by omega) hB hjl h19
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro h68 (And.intro hPt (And.intro hWt (And.intro
    hTr (And.intro hCl (And.intro hSl (And.intro hPW (And.intro hWE (And.intro hht (And.intro hG (And.intro h27
    (And.intro h9 (And.intro h26 h20))))))))))))))))
  clear hB hF hWW h68 hPt hWt hTr hCl hSl hPW hWE hht hG h27 h9 h26 h20
  have hA' := PLift.up hA
  clear hA
  rv_introT hR
  rv_symT hp stop [394, 326] through [366] with [hL, hlim] using [hmul', hpanic]
  all_goals try (
    obtain ⟨-, -, -, -, -, hWt, -⟩ := hX.down
    have hjx : j < (regs .x12).toNat := by
      have := last_eq (n := regs .x14) (by omega) (by omega)
      rw [BitVec.lt_def] at hc_1; omega
    rcases hWt with h0 | ⟨hWw, hWa, hW1, hW2⟩
    · omega
    have hlW := hWw.lt
    unfold InWin at hWw
    first
      | (rw [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (rw [inWindow_iff]; omega)
      | omega)
  · wcloseF r2 m2 hret2_14 hret2_16 hret2_17 hret2_15 keep2_1 keep2_2 (
      rw [facA hc_2 h9 h20 h26] at hm10 hm11
      have hif : (if a.heights[j] > v then 1 + a.eqp.getD v 0 + pt.getD v 0 else pt.getD v 0) =
          1 + a.eqp.getD v 0 + pt.getD v 0 := by
        have hcond : a.heights[j] > v := by rw [← hht, ← hv8]; exact BitVec.lt_def.1 hc_2
        simp only [hcond, ite_true])
  · wcloseF r2 m2 hret2_14 hret2_16 hret2_17 hret2_15 keep2_1 keep2_2 (
      rw [facA hc_2 h9 h20 h26] at hm10 hm11
      have hif : (if a.heights[j] > v then 1 + a.eqp.getD v 0 + pt.getD v 0 else pt.getD v 0) =
          1 + a.eqp.getD v 0 + pt.getD v 0 := by
        have hcond : a.heights[j] > v := by rw [← hht, ← hv8]; exact BitVec.lt_def.1 hc_2
        simp only [hcond, ite_true])
  · wcloseF r3 m3 hret3_14 hret3_16 hret3_17 hret3_15 keep3_1 keep3_2 (
      rw [facB hc_2 h9 h27] at hm10 hm11
      have hif : (if a.heights[j] > v then 1 + a.eqp.getD v 0 + pt.getD v 0 else pt.getD v 0) = pt.getD v 0 := by
        have hcond : ¬ a.heights[j] > v := by rw [← hht, ← hv8]; exact Nat.not_lt.2 (BitVec.le_def.1 hc_2)
        simp only [hcond, ite_false])
  · wcloseF r3 m3 hret3_14 hret3_16 hret3_17 hret3_15 keep3_1 keep3_2 (
      rw [facB hc_2 h9 h27] at hm10 hm11
      have hif : (if a.heights[j] > v then 1 + a.eqp.getD v 0 + pt.getD v 0 else pt.getD v 0) = pt.getD v 0 := by
        have hcond : ¬ a.heights[j] > v := by rw [← hht, ← hv8]; exact Nat.not_lt.2 (BitVec.le_def.1 hc_2)
        simp only [hcond, ite_false])

set_option rv_sym.heap true in
/-- **The next variable with values** (instructions 163 to 165): back to the outer loop's head, or after the last on
    to instruction 203 with the weights `wts a pt`. -/
theorem nx_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hA : PreA env a regs m) {P N W : Word} {v : Nat}
    (hnext : ∀ R M, L3W env a ret top regs m P N W (v + 1) (v + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S203F env a ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L3W env a ret top regs m P N W v (v + 1) R M ∧ v < (m.getMem top).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, h8, h24, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, pt, cl, tc, hG, hTr, hCl, hSl, hPW, hWE⟩,
    hvE'⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hNl : N.toNat = pt.length := by
    have hb := hSl.2.1
    simp only [List.length_map, Layouts.E.byteSize] at hb
    rw [hSl.1, BitVec.toNat_ofNat, List.length_map]; omega
  have htl := tables_len hA
  have h12 : regs .x12 = BitVec.ofNat 64 a.tables.length := hA.1.1.1.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro h68 (And.intro hPt (And.intro hWt
    (And.intro hG (And.intro hTr (And.intro hCl (And.intro hSl (And.intro hPW hWE)))))))))))
  have hc0 := hB.1.2.1
  clear hB hF hWW h68 hPt hWt hG hTr hCl hSl hPW hWE hA
  rv_introT hR
  rv_symT hp stop [332, 406] with [hlim]
  all_goals
    obtain ⟨hB, hF, hWW, h68, hPt, hWt, hG, hTr, hCl, hSl, hPW, hWE⟩ := hX.down
    have hPb : P.toNat + 16 * N.toNat < 2 ^ 64 := by
      rcases hPt with h0 | ⟨h, -⟩
      · omega
      · exact h.lt
    have e24 : (R .x24 + 16#64).toNat = P.toNat + 16 * (v + 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have hv1 : v + 1 = pt.length := by
      rw [← hNl]; have := congrArg BitVec.toNat hc; rw [e24, h18] at this; omega
    rw [hv1, wsv_end] at hWE
    rw [afterPoint_eq] at hG
    exact hok _ _ ⟨⟨rfl, hB, hF, hWW, hPt, hWt⟩, pt, cl, tc, hG, hTr, hCl, hSl,
      ⟨by rw [List.length_map, tableWeightsRust_length]; exact h12, hWE⟩⟩
  · have hv1 : v + 1 < N.toNat :=
      Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq (by rw [e24, h18, h]))
    refine hnext _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, h18, hv1, by omega, hB, hF, hWW, h68, hPt, hWt⟩, pt, cl, tc, hG, hTr, hCl,
      hSl, hPW, hWE⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, h8, BitVec.toNat_ofNat]; omega
    · exact e24

/-- **The equality point's element `v`** read at a later memory: the entry's. -/
theorem eqp_read {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hA : PreA env a regs m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hB : BaseM env ret top regs m M) {v : Nat} (hv : v < a.eqp.length)
    {w : Word} (hw : w.toNat = (regs .x31).toNat + 16 * v) :
    M.getMem w = (Model.limbs (a.eqp.getD v 0)).1 ∧ M.getMem (w + 8#64) = (Model.limbs (a.eqp.getD v 0)).2 := by
  obtain ⟨⟨hP, -, -, -, -⟩, -⟩ := hA
  obtain ⟨⟨-, hE⟩, hL⟩ := hP.2.2.2.2.2.2.2.2.1
  unfold Env.Live at hL
  simp only [Layouts.E.byteSize] at hL
  have hn := (env.next m).isLt
  have e8 : (w + 8#64).toNat = (regs .x31).toNat + 16 * v + 8 := by rw [BitVec.toNat_add, hw]; simp; omega
  obtain ⟨e1, e2⟩ := Multilinear.MultilinearEvalEW.elist_get hE hv (x := w) (y := w + 8#64) hw e8
  rw [keep_m hC hx2 hlim hB (.inl (by omega)), keep_m hC hx2 hlim hB (.inl (by omega))]
  exact ⟨e1, e2⟩

/-- The weights after a variable with no heights. -/
theorem wsv_nil (a : Arg) (pt : List E) {v : Nat} (hv : v < pt.length) (hh : a.heights = []) :
    wsv a pt (v + 1) = wsv a pt v := by
  rw [← wsj_end a pt hv, hh]; rfl

set_option rv_sym.heap true in
/-- **A variable's set-up with values** (instructions 168 to 182, the variable below the equality point's length):
    no heights, to the next variable (`nx_okF`'s entry), or the factor's limbs and the inner loop's head (`L4F` at the
    first height). -/
theorem l3bF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hA : PreA env a regs m)
    (hx2 : regs .x2 = top) {P N W : Word} {v : Nat}
    (hnx : ∀ R M, L3W env a ret top regs m P N W v (v + 1) R M ∧ v < (m.getMem top).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩)
    (h4 : ∀ R M, L4F env a ret top regs m P N W v 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 394, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L3W env a ret top regs m P N W v v R M ∧ v < (m.getMem top).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, h8, h24, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, pt, cl, tc, hG, hTr, hCl, hSl, hPW, hWE⟩,
    hvl⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hend := hW.heapEnd_le
  have hc0 := hB.1.2.1
  have hNl : N.toNat = pt.length := by
    have hb := hSl.2.1
    simp only [List.length_map, Layouts.E.byteSize] at hb
    rw [hSl.1, BitVec.toNat_ofNat, List.length_map]; omega
  have hvp : v < pt.length := by omega
  have hb := hSl.2.1
  simp only [List.length_map, Layouts.E.byteSize] at hb
  have hpv := Multilinear.MultilinearEvalEW.elist_get hSl.2 hvp (x := R .x24) (y := R .x24 + 8#64) (by omega) (by
    rw [BitVec.toNat_add, h24]; simp; omega)
  have hel : (m.getMem top).toNat = a.eqp.length := by
    obtain ⟨⟨hP, -, -, -, -⟩, -⟩ := hA
    obtain ⟨⟨hE1, hE⟩, hL⟩ := hP.2.2.2.2.2.2.2.2.1
    unfold Env.Live at hL
    have := (env.next m).isLt
    simp only [Layouts.E.byteSize] at hL
    unfold TableSumcheck.arg at hE1
    rw [hx2, List.length_map] at hE1
    rw [show top + BitVec.ofNat 64 (8 * 0) = top by simp] at hE1
    rw [hE1, BitVec.toNat_ofNat]; omega
  have hve : v < a.eqp.length := by omega
  obtain ⟨hE1, hE2, hEa⟩ : 0x10000000 ≤ (regs .x31).toNat ∧
      (regs .x31).toNat + 16 * (m.getMem top).toNat ≤ env.heapEnd.toNat ∧ (regs .x31).toNat % 8 = 0 := by
    obtain ⟨⟨hP, -, -, -, -⟩, -⟩ := hA
    obtain ⟨-, hL⟩ := hP.2.2.2.2.2.2.2.2.1
    unfold Env.Live at hL
    simp only [Layouts.E.byteSize, ← hel] at hL
    have := hB.1.1.1
    have := hB.1.1.2.1
    rcases hC.eq with h0 | ⟨hEw, hEa⟩
    · rw [h0] at hvl; simp at hvl
    · unfold InWin at hEw; omega
  have hx31 : (M.getMem (top + 18446744073709551392#64)).toNat = (regs .x31).toNat := by rw [hF.1]
  obtain ⟨hP1, hP2, hP3⟩ : 0x10000000 ≤ P.toNat ∧ P.toNat + 16 * N.toNat ≤ env.heapEnd.toNat ∧ P.toNat % 8 = 0 := by
    have := hB.1.1.1
    have := hB.1.1.2.1
    have := hW.next_ge
    rcases hPt with h0 | ⟨-, ha, h1, h2⟩
    · omega
    · omega
  have hs : (R .x8 <<< 4).toNat = 16 * v := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hew := eqp_read hA hC hx2 (by omega) hB hve (w := M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4)
    (by rw [BitVec.toNat_add, hx31, hs]; omega)
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro h68 (And.intro hPt (And.intro hWt
    (And.intro hG (And.intro hTr (And.intro hCl (And.intro hSl (And.intro hPW (And.intro hWE (And.intro hpv
    (And.intro hew hA))))))))))))))
  have hc1 := hF.2.2.2.2.1
  have hc2 := hF.2.2.1
  have hc3 := hF.2.2.2.1
  clear hB hF hWW h68 hPt hWt hG hTr hCl hSl hPW hWE hpv hew hA
  rv_introT hR
  rv_symT hp stop [326, 394] with [hlim]
  all_goals try (rw [inWindow_iff]; simp only [BitVec.toNat_add, hx31, hs, BitVec.toNat_ofNat]; omega)
  all_goals try (simp only [BitVec.toNat_add, hx31, hs, BitVec.toNat_ofNat]; omega)
  all_goals try omega
  all_goals obtain ⟨hB, hF, hWW, h68, hPt, hWt, hG, hTr, hCl, hSl, hPW, hWE, hpv, hew, hA⟩ := hX.down
  · have hh : a.heights = [] := List.eq_nil_of_length_eq_zero (by rw [← heights_len hA, ← hc1, hc]; rfl)
    refine hnx _ _ ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, pt, cl, tc, hG, hTr, hCl, hSl,
      hPW, by rw [wsv_nil a pt hvp hh]; exact hWE⟩, hvl⟩
    all_goals simp only [Tactic.rf]
    · exact h8
    · exact h24
  · have hn : (regs .x14).toNat ≠ 0 := fun h => hc (by rw [hc1]; exact BitVec.eq_of_toNat_eq h)
    have h25 : (regs .x12).toNat = 0 ∨
        (M.getMem (top + 18446744073709551384#64)).toNat = W.toNat + 8 + 16 * 0 := by
      rcases hWt with h0 | ⟨h, -⟩
      · exact .inl h0
      · have := h.lt; unfold InWin at h
        right; rw [h68, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine h4 _ _ ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hvl, ?_, ?_, ?_, by omega⟩,
      pt, cl, tc, hG, hTr, hCl, hSl, hPW, hWE, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · exact h8
    · exact h24
    · have := (hC.log.resolve_left fun h => hn (by rw [h]; rfl)).1.lt
      rw [hc2, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    · exact h25
    · rw [hc3]; omega
    · exact hpv.1
    · exact hpv.2
    · exact hew.2
    · rw [hpv.1, hew.1]

set_option rv_sym.heap true in
/-- **The weights' outer loop with values**, from its head: the variable checked against the equality point's
    length, then its heights (`l4F`) and the next variable (`nx_okF`), or on to instruction 203. -/
theorem l3F (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 336 + needM ≤ need) (hnP : 336 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpanic : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {P N W : Word}
    (hok : ∀ R M, S203F env a ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ v, k = N.toNat - v ∧ L3W env a ret top regs m P N W v v R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ v, k = N.toNat - v ∧ L3W env a ret top regs m P N W v v R M)
    fun k R M ⟨v, hk, hI⟩ ih => ?_
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hnxF := nx_okF env a p i L hp (by omega) (by omega) h16 hA (v := v)
    (fun R M h => ih (k - 1) R M (by have := h.1.2.2.2.2.1; omega) ⟨v + 1, by have := h.1.2.2.2.2.1; omega, h⟩) hok
  have hb := l3bF env a p i L hp hstk (by omega) h16 hW hC hA hx2 hnxF (fun R M h =>
    l4F env a p i L hp hL hnM hnP hmul hpanic hstop hstk h16 hW hC hA hx2 hnxF _ R M ⟨0, rfl, h⟩)
  have hK := PLift.up hb
  clear hb hnxF ih hok
  obtain ⟨⟨hR, h8, h24, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hV⟩ := hI
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  obtain ⟨a0, -, -, -⟩ := keep_args4 hC (by omega) hx2 hB
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro h68 (And.intro hPt (And.intro hWt hV))))))
  clear hB hF hWW h68 hPt hWt hV hA
  have htop : top.toNat + 32 ≤ 0xc0000000 := (hC.lts (by omega)).2.2
  have hl := env.layout
  have hend := hW.heapEnd_le
  rv_introT hR
  rv_symT hp stop [336] with [hL, hlim, htop] using [hpanic]
  obtain ⟨hB, hF, hWW, h68, hPt, hWt, hV⟩ := hX.down
  have hb := hK.down
  have hvl : v < (m.getMem top).toNat :=
    Nat.lt_of_le_of_ne hvE fun h => hc (BitVec.eq_of_toNat_eq (by rw [h8, a0, h]))
  refine hb _ _ ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hV⟩, hvl⟩
  all_goals simp only [Tactic.rf]
  · exact h8
  · exact h24

end Rv64mc.Proof.Bus.TableSumcheckW.Head

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.w0_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.w0_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.l4F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.l4F

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.nx_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.nx_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.l3F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.l3F
