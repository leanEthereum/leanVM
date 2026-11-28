/-
  Rv64mc.Proof.Field.ESumFormB

  `Form::evaluate`'s `E::sum` (33) never aborts when every monomial index is below the column's length
  (`SumSpecB`): track P5's functional contract (`ESumFormWE.SumFnTE`, the sum in its postcondition) with no stopping
  set, under `PreB`: `ESumFormWE.PreFE` and `IdxOk`. The only abort is the index's `panic_bounds_check`; the loop
  reads each index from the monomial, which `TermDataE` gives as the term's word, so the check passes. The proof is
  P5's (`ESumFormW.inner`, `ESumFormWE.outerE`, `total`), with the bounds check's failure refuted. It does not
  allocate. Every object it reads is the caller's (`Owned`), so its precondition holds at a lower heap end
  (`preB_lower`).

  ## Main definitions

  * `IdxOk`, `PreB`, `SumSpecB`

  ## Main results

  * `innerB`, `outerB`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Field.ESumFormWE
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Field.ESumFormB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Field.ESumNovelW (owned_keeps)
open Rv64mc.Proof.Field.ESumFormT (TermsW SumPreT Mem call_back kept count_toNat OInv IInv off_eq)
open Rv64mc.Proof.Field.ESumFormW (pprod pprod_succ tval PostF OInvF IInvF after col_val)
open Rv64mc.Proof.Field.ESumFormWE (TermDataE PreFE)
open Rv64mc.Gen.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 (Link tmpl)

/-- **Every monomial index below the column's length.** -/
def IdxOk (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) : Prop :=
  ∀ j (h : j < ts.length), ∀ w ∈ ts[j].1, w.toNat < cs.length

/-- The precondition with no abort: P5's functional one and `IdxOk`. -/
def PreB (env : Env) (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreFE env ts cs regs m ∧ IdxOk ts cs

/-- **The sum with no abort**, its value in `a0`, `a1`. -/
def SumSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cs, HoldsT env p i need (PreB env ts cs) (PostF ts cs)

set_option rv_sym.heap true in
/-- **The inner loop** (`ESumFormW.inner` with no abort: every index below the column's length), from its head:
    the index read and checked against the column's length (`panic_bounds_check`
    past it), the column's entry, `E::mul` of the product and it, then back to the head (one index fewer) or the step
    to the next term (`hafter`, with the term's value). -/
theorem innerB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU needP : Nat} (hnU : 80 + needU ≤ need) (hnP : 80 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {ts : List (List Word × Model.Limbs)} {cs : List Model.Limbs}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    {q c cl mp : Word} {d : Nat} {mono : List Word} {c0 : Model.Limbs} (htab : TabW env c cl)
    (hwm : InWin env mp (8 * mono.length)) (ham : mp.toNat % 8 = 0) (hmw : WordsAt m mp mono)
    (hmo : env.Owned m top mp (8 * mono.length)) (hce : EListAt m c cs) (hcl : cl = BitVec.ofNat 64 cs.length)
    (hco : env.Owned m top c (16 * cs.length)) (hidx : ∀ w ∈ mono, w.toNat < cs.length)
    (hafter : ∀ R M, OInvF env ret top regs m ts cs q c cl d R M →
      R .x10 = (pprod cs mono c0 mono.length).1 → R .x11 = (pprod cs mono c0 mono.length).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, IInvF env ret top regs m ts cs q c cl d mp mono c0 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvF env ret top regs m ts cs q c cl d mp mono c0) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, -, -, h22, h9, h21, h20, hd1, hM⟩, h23, hk1, hkl, h24⟩, h18, h8, h10, h11⟩ := id hI
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have hwl := hwm.lt
  have hd := hwm.dword (x := R .x24) (o := 8 * (mono.length - k)) hW ham h24 (by omega) (by omega)
  have hjm : mono.length - k < mono.length := by omega
  have e24 : R .x24 = mp + BitVec.ofNat 64 (8 * (mono.length - k)) :=
    BitVec.eq_of_toNat_eq (by rw [h24, toNat_add_ofNat (by omega)])
  have vi : M.getMem (R .x24) = mono[mono.length - k] := by
    rw [e24, ← (hmw.keep (owned_keeps hM.1 hnx (by omega) hmo)).2 _ hjm]
  have hcM := hce.keep (owned_keeps hM.1 hnx (by omega) hco)
  have hs := pprod_succ (cs := cs) (c0 := c0) hjm
  have hpk : PLift (EListAt M c cs ∧ M.getMem (R .x24) = mono[mono.length - k] ∧
      pprod cs mono c0 (mono.length - k + 1) =
        Model.eMul (pprod cs mono c0 (mono.length - k)) (cs.getD mono[mono.length - k].toNat Model.eZero)) :=
    ⟨⟨hcM, vi, hs⟩⟩
  have hlt : cs.length < 2 ^ 64 := by have := hco.2; omega
  clear hcM vi hs hmw hce hmo hco e24
  rv_introT hI
  rv_symT hp stop [54, 80] with [hL, hlim] using [hmul, hpanic]
  any_goals first
    | exact (htab.entry hW hc).1.1
    | exact (htab.entry hW hc).1.2
    | exact (htab.entry hW hc).2.1
    | exact (htab.entry hW hc).2.2
  -- the bounds check's failure: the index is the monomial's, below the column's length
  · obtain ⟨-, vi, -⟩ := hpk.down
    rw [vi, hcl] at hc
    have h1 := hidx _ (List.getElem_mem hjm)
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hc
    omega
  all_goals
    obtain ⟨hcM, vi, hs⟩ := hpk.down
    have hM1 := call_back hret2_14 keep2_1 (by assumption) hret2_15 hlim hM
    rw [vi] at hc_1
    have hv := col_val hcM (hcl ▸ hc_1)
  -- back to the head, one index fewer
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, h20, hd1, hM1⟩, ?_, by omega,
      by omega, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    all_goals rw [vi, show mono.length - (k - 1) = mono.length - k + 1 by omega, hs, hv.1, hv.2]
  -- the step to the next term
  · have hk1' : k = 1 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
    subst hk1'
    refine hafter _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, h20, hd1, hM1⟩, by simp only [Tactic.rf],
      by simp only [Tactic.rf]⟩ ?_ ?_
    all_goals simp only [Tactic.rf]
    all_goals rw [show pprod cs mono c0 mono.length = pprod cs mono c0 (mono.length - 1 + 1) by congr 1; omega, hs,
      vi, hv.1, hv.2]

set_option rv_sym.heap true in
/-- **The outer loop** (`ESumFormWE.outerE` with no abort), from its head: the term's monomial length and
    coefficient read, then the inner loop from its first index, or (an empty monomial) the step to the next term. -/
theorem outerB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU needP : Nat} (hnU : 80 + needU ≤ need) (hnP : 80 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {ts : List (List Word × Model.Limbs)} {cs : List Model.Limbs}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF ts cs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    {q c cl : Word} (htab : TabW env c cl) (hwq : InWin env q (40 * ts.length)) (haq : q.toNat % 8 = 0)
    (hoq : env.Owned m top q (40 * ts.length)) (hts : TermsW env m q ts.length) (htd : TermDataE env top m q ts)
    (hce : EListAt m c cs) (hcl : cl = BitVec.ofNat 64 cs.length) (hco : env.Owned m top c (16 * cs.length))
    (hidx : IdxOk ts cs) :
    ∀ d R M, OInvF env ret top regs m ts cs q c cl d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvF env ret top regs m ts cs q c cl) fun d R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, -, -, -, h21, h20, hd1, hM⟩, h18, h8⟩ := id hI
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have hwl := hwq.lt
  have hoff := off_eq (R .x20)
  have hafter := after env p i L hp hk hlim hal hW (d := d) fun R' M' hd2 h' => ih (d - 1) R' M' (by omega) h'
  have hj : (R .x20).toNat < ts.length := by omega
  have et : (q + BitVec.ofNat 64 (40 * (R .x20).toNat)).toNat = q.toNat + 40 * (R .x20).toNat :=
    toNat_add_ofNat (by omega)
  have ko : ∀ o : Nat, o + 8 ≤ 40 → M.getMem (q + BitVec.ofNat 64 (40 * (R .x20).toNat) + BitVec.ofNat 64 o) =
      m.getMem (q + BitVec.ofNat 64 (40 * (R .x20).toNat) + BitVec.ofNat 64 o) := fun o ho =>
    kept hM (by omega) (by rw [toNat_add_ofNat (by omega), et]; rcases hoq.1 with h | h <;> omega)
  have k8 := ko 8 (by omega)
  have k16 := ko 16 (by omega)
  have k24 := ko 24 (by omega)
  have k32 := ko 32 (by omega)
  rw [htd.c0 _ hj] at k24
  rw [htd.c1 _ hj] at k32
  rw [htd.mlen _ hj] at k16
  have hpk : PLift (∀ R' M', OInvF env ret top regs m ts cs q c cl d R' M' →
      R' .x10 = (pprod cs ts[(R .x20).toNat].1 ts[(R .x20).toNat].2 ts[(R .x20).toNat].1.length).1 →
      R' .x11 = (pprod cs ts[(R .x20).toNat].1 ts[(R .x20).toNat].2 ts[(R .x20).toNat].1.length).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R', M'⟩) :=
    ⟨fun R' M' h' h10 h11 => by
      have he : R' .x20 = R .x20 := BitVec.eq_of_toNat_eq (by have := h'.1.2.2.2.2.2.2.2.2.1; omega)
      have := hafter R' M' h' (by rw [he]; exact hj)
      simp only [he] at this
      exact this h10 h11⟩
  clear hafter
  rv_introT hI
  rv_symT hp stop [54, 80] with [hL, hlim]
  any_goals (rw [hoff]; first
    | exact (hwq.dword_add hW haq et (by omega) (by omega)).1
    | exact (hwq.dword_add hW haq et (by omega) (by omega)).2)
  all_goals rw [hoff] at *
  -- an empty monomial: the step to the next term
  · rw [k16] at hc
    have hb := (htd.mono _ hj).1
    have h0 : ts[(R .x20).toNat].1.length = 0 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    refine hpk.down _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, h20, hd1, hM⟩, rfl, rfl⟩ ?_ ?_
    all_goals simp only [Tactic.rf]
    all_goals rw [h0]
    · rw [k24]; rfl
    · rw [k32]; rfl
  -- the inner loop from the monomial's first index
  · rw [k8, k16, k24, k32]
    rw [k16] at hc
    have hne : (m.getMem (q + BitVec.ofNat 64 (40 * (R .x20).toNat) + 16#64)).toNat ≠ 0 := by
      rw [htd.mlen _ hj]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hwm, ham⟩ := (hts _ hj).resolve_left hne
    rw [htd.mlen _ hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (htd.mono _ hj).1; omega)] at hwm
    have := hwm.lt
    have hl1 : 1 ≤ ts[(R .x20).toNat].1.length := by
      have h1 := hne; rw [htd.mlen _ hj, BitVec.toNat_ofNat] at h1
      have h2 := (htd.mono _ hj).1
      rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    exact innerB env p i L hp hL hnU hnP hmul hpanic hstop hstk hal hW hnx htab hwm ham (htd.mono _ hj)
      ((htd.mown _ hj).resolve_left (by omega)) hce hcl hco (hidx _ hj) hpk.down _ _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, h20, hd1, hM⟩,
        by simp only [Tactic.rf]; rw [BitVec.toNat_ofNat]; omega,
        hl1, le_rfl, by simp only [Tactic.rf]; omega⟩, rfl, rfl,
        by simp only [Tactic.rf, Nat.sub_self]; rfl, by simp only [Tactic.rf, Nat.sub_self]; rfl⟩

set_option rv_sym.heap true in
/-- **`Form::evaluate`'s sum with no abort**, computing its sum: none for no terms, else the terms' count, then
    the outer loop from the first term. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU needP : Nat} (hnU : 80 + needU ≤ need) (hnP : 80 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hpanic : Aborts env p L.panicBoundsCheck.idx needP) :
    SumSpecB env p i need := by
  intro ts cs
  rv_autoT hp stop [62] with [hL]
  all_goals
    have hbd := hpre_16.bnd
    have hlen : (m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat = 40 * ts.length := by
      rw [hpre_15, toNat_add_ofNat (by omega)]; omega
  · obtain rfl : ts = [] := List.eq_nil_of_length_eq_zero (by rw [← hc] at hlen; omega)
    rfl
  · obtain rfl : ts = [] := List.eq_nil_of_length_eq_zero (by rw [← hc] at hlen; omega)
    rfl
  have hn := count_toNat hpre_10 hpre_11
  rw [hlen, show 40 * ts.length / 40 = ts.length by omega] at hn hpre_13
  obtain ⟨hwq, haq, hoq⟩ := hpre_12.resolve_left (Ne.symm hc)
  rw [hlen] at hwq hoq
  rw [hpre_2] at hoq hpre_16 hpre_19
  refine outerB env p i L hp hL hnU hnP hmul hpanic hk hstop hpre_3 hpre_22 hpre_23 hpre_5 hpre_14 hwq haq hoq hpre_13
    hpre_16 hpre_17 hpre_18 ⟨hpre_19, hpre_20⟩ hpre_21 ts.length _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; exact hn, by simp only [Tactic.rf]; simp,
      by have : ts.length ≠ 0 := fun h => hc (by apply BitVec.eq_of_toNat_eq; omega)
         omega, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  all_goals simp only [Tactic.rf]; rfl

/-- `PreB` at a heap end no lower than `NEXT`: the iterator, the terms, each non-empty monomial and the column are
    the caller's (`Owned`), so `Placed`. -/
theorem preB_lower {env : Env} {ts : List (List Word × Model.Limbs)} {cs : List Model.Limbs} {regs : Reg → Word}
    {m : MachineState} {hE : Word} (h : PreB env ts cs regs m) (hlim : env.stackLimit.toNat ≤ (regs .x2).toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreB (env.lowerHeap hE) ts cs regs m := by
  obtain ⟨⟨⟨ha, hw, ho, hqe, h40, hterms, hts, htab⟩, he, htd, hce, hcl, hco⟩, hidx⟩ := h
  have low := fun {a : Word} {n : Nat} (hw : InWin env a n) (ho : env.Owned m (regs .x2) a n) =>
    Multilinear.OwnSliceB.inWin_lower hw ho hlim hn hle
  refine ⟨⟨⟨ha, low hw ho, ho, hqe, h40, ?_, ?_, ?_⟩, he,
    ⟨htd.bnd, htd.mono, htd.mlen, fun j hj => htd.mown j hj, htd.c0, htd.c1⟩, hce, hcl, hco⟩, hidx⟩
  · exact hterms.imp id fun ⟨hw', ha', ho'⟩ => ⟨low hw' ho', ha', ho'⟩
  · intro j hj
    rcases hts j hj with h0 | ⟨hw', ha'⟩
    · exact .inl h0
    have hbd := htd.bnd
    have hlen : (m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat = 40 * ts.length := by
      rw [he, toNat_add_ofNat (by omega)]; omega
    have hj' : j < ts.length := by rw [hlen] at hj; omega
    rcases htd.mown j hj' with h0 | ho'
    · left
      rw [htd.mlen j hj', h0]
      rfl
    · have hl := ho'.2
      have hw'' : InWin env (m.getMem (m.getMem (regs .x10) + BitVec.ofNat 64 (40 * j) + 8#64))
          (8 * ts[j].1.length) := by
        rw [htd.mlen j hj', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw'
        exact hw'
      refine .inr ⟨?_, ha'⟩
      rw [htd.mlen j hj', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact low hw'' ho'
  · rcases htab with h0 | ⟨hw', ha'⟩
    · exact .inl h0
    · have hl := hco.2
      rw [hcl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw'
      refine .inr ⟨?_, ha'⟩
      rw [hcl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact low hw' hco

end Rv64mc.Proof.Field.ESumFormB

/-- info: 'Rv64mc.Proof.Field.ESumFormB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumFormB.total
