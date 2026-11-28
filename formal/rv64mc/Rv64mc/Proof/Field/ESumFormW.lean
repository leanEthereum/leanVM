/-
  Rv64mc.Proof.Field.ESumFormW

  `Form::evaluate`'s sum (`E::sum` over the terms mapped to their monomials' products, index 33) computes it: a total
  contract with the sum in its postcondition (`SumFnT`), from which the windowed partial contract follows (`specW`).
  Beside `ESumFormT.SumPreT` it asks the terms to hold `ts` (`TermsAt`: each monomial's indices, below `2 ^ 64`, and
  coefficient, the monomial owned unless empty) and the column `cols` (`EListAt`, its length, owned unless empty).
  The sum is `sumL cols ts`: `Model.eSum` of each term's coefficient times its monomial's column entries
  (`termL`), in limbs; `sumL_eq` is `Model.formEvaluateRust` in `E`. The loops are `ESumFormT`'s, their invariants
  carrying the sum so far and the term's product so far.

  ## Main definitions

  * `termL`, `sumL`, `TermsAt`, `PreF`, `PostF`, `SumFnT`, `specW`

  ## Main results

  * `sumL_eq`, `after`, `inner`, `outer`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumFormT
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Model.Layout

namespace Rv64mc.Proof.Field.ESumFormW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Field.KInvT (dropPost)
open Rv64mc.Proof.Field.ESumFormT (TermsW SumPreT Mem OInv IInv call_back kept count_toNat off_eq)
open Rv64mc.Gen.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 (Link tmpl)

/-- A term's value in limbs: its coefficient times its monomial's column entries, in order. -/
def termL (cols : List Model.Limbs) (t : List Nat × Model.Limbs) : Model.Limbs :=
  t.1.foldl (fun acc i => Model.eMul acc (cols.getD i Model.eZero)) t.2

/-- The terms' sum in limbs. -/
def sumL (cols : List Model.Limbs) (ts : List (List Nat × Model.Limbs)) : Model.Limbs :=
  Model.eSum (ts.map (termL cols))

theorem sumL_eq (f : Form) (cols : List E) :
    sumL (cols.map Model.limbs) (f.terms.map fun t => (t.1, Model.limbs t.2)) =
      Model.limbs (Model.formEvaluateRust f cols) := by
  have g : ∀ k, (cols.map Model.limbs).getD k Model.eZero = Model.limbs (cols.getD k 0) := fun k => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases cols[k]? <;> simp [Model.limbs_zero]
  have ht : ∀ (ms : List Nat) (c : E), ms.foldl (fun acc i => Model.eMul acc (Model.limbs (cols.getD i 0)))
      (Model.limbs c) = Model.limbs (ms.foldl (fun acc i => acc * cols.getD i 0) c) := by
    intro ms; induction ms with
    | nil => intro c; rfl
    | cons i ms ih => intro c; simp only [List.foldl_cons, Model.eMul_eq, ih]
  have hm : (f.terms.map fun t => (t.1, Model.limbs t.2)).map (termL (cols.map Model.limbs)) =
      (f.terms.map (Model.termValue (cols.getD · 0))).map Model.limbs := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp, termL, g, ht, Model.termValue]
  unfold sumL Model.formEvaluateRust
  rw [hm, Model.eSum_eq]
  rfl

/-- **The terms `ts` from `q`**: each one's monomial length and indices (each below `2 ^ 64`), its coefficient's
    limbs, and its monomial owned at `top` unless empty. -/
def TermsAt (env : Env) (m : MachineState) (top q : Word) (ts : List (List Nat × Model.Limbs)) : Prop :=
  ∀ j (h : j < ts.length),
    (m.getMem (q + BitVec.ofNat 64 (40 * j) + 16#64)).toNat = ts[j].1.length ∧
    WordsAt m (m.getMem (q + BitVec.ofNat 64 (40 * j) + 8#64)) (ts[j].1.map (BitVec.ofNat 64)) ∧
    (∀ i ∈ ts[j].1, i < 2 ^ 64) ∧
    m.getMem (q + BitVec.ofNat 64 (40 * j) + 24#64) = ts[j].2.1 ∧
    m.getMem (q + BitVec.ofNat 64 (40 * j) + 32#64) = ts[j].2.2 ∧
    (ts[j].1 = [] ∨ env.Owned m top (m.getMem (q + BitVec.ofNat 64 (40 * j) + 8#64)) (8 * ts[j].1.length))

/-- The functional precondition: `SumPreT`, the terms holding `ts`, the column holding `cols` (owned unless empty). -/
def PreF (env : Env) (ts : List (List Nat × Model.Limbs)) (cols : List Model.Limbs) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SumPreT env regs m ∧
    (m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat = 40 * ts.length ∧
    TermsAt env m (regs .x2) (m.getMem (regs .x10)) ts ∧
    EListAt m (m.getMem (regs .x10 + 16#64)) cols ∧ (m.getMem (regs .x10 + 24#64)).toNat = cols.length ∧
    (cols = [] ∨ env.Owned m (regs .x2) (m.getMem (regs .x10 + 16#64)) (16 * cols.length))

/-- The sum's limbs in `a0`, `a1`. -/
def PostF (ts : List (List Nat × Model.Limbs)) (cols : List Model.Limbs) (_regs : Reg → Word) (_m : MachineState)
    (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (sumL cols ts).1 ∧ r' .x11 = (sumL cols ts).2

/-- **The functional total contract**, or the guest's abort. -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cols, HoldsT env p i need (PreF env ts cols) (PostF ts cols) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cols, HoldsW env p i need (PreF env ts cols) (PostF ts cols) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun ts cols => (h ts cols).holds_abort_code

/-- The sum of the first `j + 1` terms. -/
theorem sumL_succ {cols : List Model.Limbs} {ts : List (List Nat × Model.Limbs)} {j : Nat} (hj : j < ts.length) :
    sumL cols (ts.take (j + 1)) = Model.eAdd (sumL cols (ts.take j)) (termL cols ts[j]) := by
  rw [sumL, sumL, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    Model.eSum, Model.eSum, List.foldl_append]
  rfl

/-- A term's product over the first `k + 1` indices. -/
theorem prod_succ {cols : List Model.Limbs} {ms : List Nat} {c : Model.Limbs} {k : Nat} (hk : k < ms.length) :
    (ms.take (k + 1)).foldl (fun acc i => Model.eMul acc (cols.getD i Model.eZero)) c =
      Model.eMul ((ms.take k).foldl (fun acc i => Model.eMul acc (cols.getD i Model.eZero)) c)
        (cols.getD ms[k] Model.eZero) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]
  rfl

/-- Term `j`, or a default past the end. -/
abbrev tm (ts : List (List Nat × Model.Limbs)) (j : Nat) : List Nat × Model.Limbs := ts.getD j ([], Model.eZero)

/-- A term's product over its first `r` indices. -/
def pre (cols : List Model.Limbs) (t : List Nat × Model.Limbs) (r : Nat) : Model.Limbs :=
  (t.1.take r).foldl (fun acc i => Model.eMul acc (cols.getD i Model.eZero)) t.2

/-- The outer loop's head: `OInv`, and the sum of the terms before `x20` in `(x18, x8)`. -/
def OInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q c cl : Word)
    (ts : List (List Nat × Model.Limbs)) (cols : List Model.Limbs) (d : Nat) (R : Reg → Word) (M : MachineState) :
    Prop :=
  OInv env ret top regs m q c cl ts.length d R M ∧ R .x18 = (sumL cols (ts.take (R .x20).toNat)).1 ∧
    R .x8 = (sumL cols (ts.take (R .x20).toNat)).2

/-- The inner loop's head: `IInv`, the sum so far, and the term's product over its indices before `x24` in
    `(x10, x11)`. -/
def IInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q c cl : Word)
    (ts : List (List Nat × Model.Limbs)) (cols : List Model.Limbs) (d : Nat) (mp : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m q c cl ts.length d mp (tm ts (R .x20).toNat).1.length k R M ∧
    R .x18 = (sumL cols (ts.take (R .x20).toNat)).1 ∧ R .x8 = (sumL cols (ts.take (R .x20).toNat)).2 ∧
    R .x10 = (pre cols (tm ts (R .x20).toNat) ((tm ts (R .x20).toNat).1.length - k)).1 ∧
    R .x11 = (pre cols (tm ts (R .x20).toNat) ((tm ts (R .x20).toNat).1.length - k)).2

/-- The continuation, with the sum. -/
abbrev ContF (env : Env) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ts : List (List Nat × Model.Limbs))
    (cols : List Model.Limbs) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsT.post env (PostF ts cols) (fun _ _ _ => False) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

set_option rv_sym.heap true in
/-- **The step to the next term** (instruction 27), the term's value in `(x10, x11)`: added to the sum, then the
    return after the last term, or the outer loop's head with one term fewer (`hnext`). -/
theorem after (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ts : List (List Nat × Model.Limbs)} {cols : List Model.Limbs}
    (hk : ∀ r' m', HoldsT.post env (PostF ts cols) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q c cl : Word} {d : Nat} (hnext : ∀ R M, 2 ≤ d → OInvF env ret top regs m q c cl ts cols (d - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInv env ret top regs m q c cl ts.length d R M →
      R .x18 = (sumL cols (ts.take (R .x20).toNat)).1 → R .x8 = (sumL cols (ts.take (R .x20).toNat)).2 →
      R .x10 = (termL cols (tm ts (R .x20).toNat)).1 → R .x11 = (termL cols (tm ts (R .x20).toNat)).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI h18 h8 h10 h11
  obtain ⟨-, -, -, -, -, -, -, h21, h20, hd1, hM⟩ := id hI
  have hx20 : (R .x20 + 1#64).toNat = (R .x20).toNat + 1 := toNat_add_ofNat (by have := (R .x21).isLt; omega)
  have hj : (R .x20).toNat < ts.length := by omega
  have hs := sumL_succ (cols := cols) hj
  rw [← List.getD_eq_getElem _ ([], Model.eZero) hj] at hs
  rv_introT hI
  have hx := fun (h : (R .x20).toNat + 1 = ts.length) => List.take_of_length_le (l := ts) (Nat.le_of_eq h.symm)
  rv_symT hp stop [62] with [hlim]
  · have hj1 : (R .x20).toNat + 1 = ts.length := by have := congrArg BitVec.toNat hc; rw [hx20] at this; omega
    rw [← hx hj1, hs]; simp only [Model.eAdd]; rw [h10, h18]; exact BitVec.xor_comm _ _
  · have hj1 : (R .x20).toNat + 1 = ts.length := by have := congrArg BitVec.toNat hc; rw [hx20] at this; omega
    rw [← hx hj1, hs]; simp only [Model.eAdd]; rw [h11, h8]; exact BitVec.xor_comm _ _
  have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by omega))
  refine hnext _ _ hd2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, ?_, by omega, hM⟩, ?_, ?_⟩ <;> simp only [Tactic.rf]
  · omega
  · rw [hx20, hs]; simp only [Model.eAdd]; rw [h10, h18]; exact BitVec.xor_comm _ _
  · rw [hx20, hs]; simp only [Model.eAdd]; rw [h11, h8]; exact BitVec.xor_comm _ _

/-- A word the caller owns, read through `MemOk` at an offset of an owned object. -/
theorem kept_at {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hM : Mem env ret top regs m M)
    (hlim : env.stackLimit.toNat ≤ top.toNat) {a : Word} {n o : Nat} (ho : env.Owned m top a n) (hon : o + 8 ≤ n) :
    M.getMem (a + BitVec.ofNat 64 o) = m.getMem (a + BitVec.ofNat 64 o) :=
  kept hM hlim (by rw [toNat_add_ofNat (by have := ho.2; omega)]; rcases ho.1 with h | h <;> omega)

/-- A column entry below the length, read through `MemOk` at the code's address `c + (x << 4)`. -/
theorem col_val {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hM : Mem env ret top regs m M)
    (hlim : env.stackLimit.toNat ≤ top.toNat) {c : Word} {cols : List Model.Limbs} (hcols : EListAt m c cols)
    (hco : cols = [] ∨ env.Owned m top c (16 * cols.length)) {x : Word} (hx : x.toNat < cols.length) :
    M.getMem (c + x <<< 4) = (cols.getD x.toNat Model.eZero).1 ∧
      M.getMem (c + x <<< 4 + 8#64) = (cols.getD x.toNat Model.eZero).2 := by
  have ho := hco.resolve_left (List.ne_nil_of_length_pos (by omega))
  have hb := hcols.1
  simp only [Layouts.E.byteSize] at hb
  have es : x <<< 4 = BitVec.ofNat 64 (16 * x.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  have h' := hcols.2 _ hx
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero] at h'
  rw [List.getD_eq_getElem _ _ hx, es]
  refine ⟨?_, ?_⟩
  · rw [show c + BitVec.ofNat 64 (16 * x.toNat) = c + BitVec.ofNat 64 (16 * x.toNat + 0) from rfl,
      kept_at hM hlim ho (by omega)]
    exact h'.1
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, kept_at hM hlim ho (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]
    exact h'.2

set_option rv_sym.heap true in
/-- **The inner loop**, from its head: the index read and checked against the column's length (`panic_bounds_check`
    past it), the column's entry, `E::mul` into the product, then back to the head (one index fewer) or the step to
    the next term. -/
theorem inner (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU needP : Nat} (hnU : 80 + needU ≤ need) (hnP : 80 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {ts : List (List Nat × Model.Limbs)} {cols : List Model.Limbs} {q c cl mp : Word} {d : Nat}
    (htab : TabW env c cl) (hwm : InWin env mp (8 * (tm ts (ts.length - d)).1.length)) (ham : mp.toNat % 8 = 0)
    (hwords : WordsAt m mp ((tm ts (ts.length - d)).1.map (BitVec.ofNat 64)))
    (hbnd : ∀ x ∈ (tm ts (ts.length - d)).1, x < 2 ^ 64)
    (hown : env.Owned m top mp (8 * (tm ts (ts.length - d)).1.length))
    (hcols : EListAt m c cols) (hcl : cl.toNat = cols.length)
    (hcown : cols = [] ∨ env.Owned m top c (16 * cols.length))
    (hafter : ∀ R M, OInv env ret top regs m q c cl ts.length d R M →
      R .x18 = (sumL cols (ts.take (R .x20).toNat)).1 → R .x8 = (sumL cols (ts.take (R .x20).toNat)).2 →
      R .x10 = (termL cols (tm ts (R .x20).toNat)).1 → R .x11 = (termL cols (tm ts (R .x20).toNat)).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, IInvF env ret top regs m q c cl ts cols d mp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvF env ret top regs m q c cl ts cols d mp) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, -, -, h22, h9, h21, h20, hd1, hM⟩, h23, hk1, hkl, h24⟩, h18, h8, h10, h11⟩ := id hI
  have hj : (R .x20).toNat = ts.length - d := by omega
  rw [hj] at hkl h24 h18 h8 h10 h11
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have hwl := hwm.lt
  have hd := hwm.dword (x := R .x24) (o := 8 * ((tm ts (ts.length - d)).1.length - k)) hW ham h24 (by omega) (by omega)
  -- the index the head reads
  have hlt : (tm ts (ts.length - d)).1.length - k < ((tm ts (ts.length - d)).1.map (BitVec.ofNat 64)).length := by
    rw [List.length_map]; omega
  have e24 : R .x24 = mp + BitVec.ofNat 64 (8 * ((tm ts (ts.length - d)).1.length - k)) :=
    BitVec.eq_of_toNat_eq (by rw [h24, toNat_add_ofNat (by have := hwords.1; rw [List.length_map] at this; omega)])
  have vk : M.getMem (R .x24) = BitVec.ofNat 64 (tm ts (ts.length - d)).1[(tm ts (ts.length - d)).1.length - k] := by
    rw [e24, kept_at hM (by omega) hown (by omega), hwords.2 _ hlt, List.getElem_map]
  rv_introT hI
  rv_symT hp stop [54, 80] with [hL, hlim] using [hmul, hpanic]
  any_goals first
    | exact (htab.entry hW hc).1.1
    | exact (htab.entry hW hc).1.2
    | exact (htab.entry hW hc).2.1
    | exact (htab.entry hW hc).2.2
  all_goals
    have hM1 := call_back hret2_14 keep2_1 hret2_18 hret2_15 hlim hM
    have hx : (M.getMem (R .x24)).toNat < cols.length := by rw [← hcl]; exact hc_1
    have hcv := col_val hM (by omega) hcols hcown hx
    have hi : (M.getMem (R .x24)).toNat = (tm ts (ts.length - d)).1[(tm ts (ts.length - d)).1.length - k] := by
      rw [vk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hbnd _ (List.getElem_mem _))]
    have hps := prod_succ (cols := cols) (ms := (tm ts (ts.length - d)).1) (c := (tm ts (ts.length - d)).2)
      (k := (tm ts (ts.length - d)).1.length - k) (by omega)
  -- back to the head, one index fewer
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, h20, hd1, hM1⟩, ?_, by omega,
      ?_, ?_⟩, rfl, rfl, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [hj]; omega
    · rw [hj]; rw [toNat_add_ofNat (by omega)]; omega
    · rw [hj, hcv.1, hcv.2, hi, pre, pre, show (tm ts (ts.length - d)).1.length - (k - 1) =
        (tm ts (ts.length - d)).1.length - k + 1 by omega, hps, Prod.mk.eta]
    · rw [hj, hcv.1, hcv.2, hi, pre, pre, show (tm ts (ts.length - d)).1.length - (k - 1) =
        (tm ts (ts.length - d)).1.length - k + 1 by omega, hps, Prod.mk.eta]
  -- the step to the next term
  · have hk1' : k = 1 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
    subst hk1'
    have ht : termL cols (tm ts (ts.length - d)) =
        pre cols (tm ts (ts.length - d)) ((tm ts (ts.length - d)).1.length - 1 + 1) := by
      rw [termL, pre, show (tm ts (ts.length - d)).1.length - 1 + 1 = (tm ts (ts.length - d)).1.length by omega,
        List.take_length]
    refine hafter _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, h20, hd1, hM1⟩ rfl rfl ?_ ?_ <;>
      simp only [Tactic.rf]
    · rw [hj, hcv.1, hcv.2, hi, ht, pre, pre, hps, Prod.mk.eta]
    · rw [hj, hcv.1, hcv.2, hi, ht, pre, pre, hps, Prod.mk.eta]

set_option rv_sym.heap true in
/-- **The outer loop**, from its head: the term's monomial length and coefficient read, then the inner loop from its
    first index, or (an empty monomial) the step to the next term. -/
theorem outer (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU needP : Nat} (hnU : 80 + needU ≤ need) (hnP : 80 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ts : List (List Nat × Model.Limbs)} {cols : List Model.Limbs}
    (hk : ∀ r' m', HoldsT.post env (PostF ts cols) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q c cl : Word} (htab : TabW env c cl) (hwq : InWin env q (40 * ts.length)) (haq : q.toNat % 8 = 0)
    (hoq : env.Owned m top q (40 * ts.length)) (hts : TermsW env m q ts.length) (hta : TermsAt env m top q ts)
    (hcols : EListAt m c cols) (hcl : cl.toNat = cols.length)
    (hcown : cols = [] ∨ env.Owned m top c (16 * cols.length)) :
    ∀ d R M, OInvF env ret top regs m q c cl ts cols d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvF env ret top regs m q c cl ts cols) fun d R M hI ih => ?_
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
  obtain ⟨tl, tw, tb, tc1, tc2, tow⟩ := hta _ hj
  have hg : tm ts (R .x20).toNat = ts[(R .x20).toNat] := List.getD_eq_getElem _ _ hj
  rv_introT hI
  rv_symT hp stop [54, 80] with [hL, hlim]
  any_goals (rw [hoff]; first
    | exact (hwq.dword_add hW haq et (by omega) (by omega)).1
    | exact (hwq.dword_add hW haq et (by omega) (by omega)).2)
  all_goals rw [hoff, k8, k16, k24, k32] at *
  -- an empty monomial: the step to the next term
  · have hl0 : ts[(R .x20).toNat].1 = [] := List.eq_nil_of_length_eq_zero (by rw [← tl, hc]; rfl)
    refine hafter _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, h20, hd1, hM⟩ rfl rfl ?_ ?_ <;>
      simp only [Tactic.rf, hg, termL, hl0, List.foldl_nil]
    · exact tc1
    · exact tc2
  -- the inner loop from the monomial's first index
  · have hne : (m.getMem (q + BitVec.ofNat 64 (40 * (R .x20).toNat) + 16#64)).toNat ≠ 0 := fun h =>
      hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hwm, ham⟩ := (hts _ hj).resolve_left hne
    have hjd : (R .x20).toNat = ts.length - d := by omega
    have hg2 : tm ts (ts.length - d) = ts[(R .x20).toNat] := by rw [← hjd]; exact hg
    have hown := tow.resolve_left fun h => hne (by rw [tl, h]; rfl)
    have := hwm.lt
    refine inner env p i L hp hL hnU hnP hmul hpanic hstop hstk hal hW htab (by rw [hg2, ← tl]; exact hwm) ham
      (by rw [hg2]; exact tw) (by rw [hg2]; exact tb) (by rw [hg2]; exact hown) hcols hcl hcown hafter _ _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, h20, hd1, hM⟩, rfl, ?_, ?_, ?_⟩, rfl, rfl, ?_, ?_⟩ <;>
      simp only [Tactic.rf, hg, pre]
    · omega
    · rw [tl]
    · rw [tl]; simp
    · rw [tl, Nat.sub_self, List.take_zero, List.foldl_nil]; exact tc1
    · rw [tl, Nat.sub_self, List.take_zero, List.foldl_nil]; exact tc2

/-- **`TermsAt` is kept** by a change that keeps every word a caller at `top` owns and `NEXT`, for a callee at a
    lower `top'`. -/
theorem termsAt_keep {env : Env} {m M : MachineState} {top top' q : Word} {ts : List (List Nat × Model.Limbs)}
    (h : TermsAt env m top q ts) (hoq : ts.length = 0 ∨ env.Owned m top q (40 * ts.length))
    (hk : ∀ a : Word, a.toNat < (env.next m).toNat ∨ top.toNat ≤ a.toNat → M.getMem a = m.getMem a)
    (hn : env.next M = env.next m) (ht : top'.toNat ≤ top.toNat) : TermsAt env M top' q ts := by
  intro j hj
  obtain ⟨tl, tw, tb, tc1, tc2, tow⟩ := h j hj
  have hoq := hoq.resolve_left (by omega)
  have hq := hoq.2
  have kq : ∀ o, o + 8 ≤ 40 → M.getMem (q + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) =
      m.getMem (q + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) := fun o ho => by
    refine hk _ ?_
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    rcases hoq.1 with h | h <;> omega
  have k8 := kq 8 (by omega)
  have k16 := kq 16 (by omega)
  have k24 := kq 24 (by omega)
  have k32 := kq 32 (by omega)
  rw [k8, k16, k24, k32]
  refine ⟨tl, ?_, tb, tc1, tc2, ?_⟩
  · rcases tow with h0 | ho
    · rw [h0] at tw ⊢; exact ⟨tw.1, fun k hk => absurd hk (by simp)⟩
    · refine tw.keep fun b hb => hk b ?_
      unfold InRange at hb; rw [List.length_map] at hb
      rcases ho.1 with h | h <;> omega
  · rcases tow with h0 | ho
    · exact .inl h0
    · exact .inr ⟨by rw [hn]; rcases ho.1 with h | h <;> omega, ho.2⟩

set_option rv_sym.heap true in
/-- **`Form::evaluate`'s sum computes it**: none for no terms, else the terms' count, then the outer loop from the
    first term. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU needP : Nat} (hnU : 80 + needU ≤ need) (hnP : 80 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hpanic : Aborts env p L.panicBoundsCheck.idx needP) :
    SumFnT env p i need := by
  intro ts cols
  rv_autoT hp stop [62] with [hL]
  any_goals
    have h0 : ts = [] := List.eq_nil_of_length_eq_zero (by rw [hc] at hpre_15; omega)
    subst h0; rfl
  have hn := count_toNat hpre_10 hpre_11
  obtain ⟨hwq, haq, hoq⟩ := hpre_12.resolve_left (Ne.symm hc)
  rw [hpre_15] at hwq hoq hpre_13 hn
  have hn' : 40 * ts.length / 40 = ts.length := by omega
  rw [hn'] at hpre_13 hn
  rw [hpre_2] at hoq hpre_16 hpre_19
  have hl1 : 1 ≤ ts.length := by
    by_contra h; exact hc (BitVec.eq_of_toNat_eq (by omega))
  refine outer env p i L hp hL hnU hnP hmul hpanic hk hstop hpre_3 hpre_20 hpre_21 hpre_14 hwq haq hoq hpre_13
    hpre_16 hpre_17 hpre_18 hpre_19 ts.length _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; exact hn, by simp only [Tactic.rf]; simp,
      by omega, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  all_goals simp only [Tactic.rf]; rfl

end Rv64mc.Proof.Field.ESumFormW
