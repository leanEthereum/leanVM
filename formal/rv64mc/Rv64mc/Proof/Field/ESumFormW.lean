/-
  Rv64mc.Proof.Field.ESumFormW

  `E::sum` over `self.terms.iter().map(|(monomial, c)| monomial.iter().fold(*c, |acc, &i| acc * column[i]))`
  (`Form::evaluate`'s sum, index 33) computes its sum: a total contract with the sum in its postcondition
  (`SumFnT`), from which the windowed partial contract follows (`specW`). Beside `ESumFormT`'s safety precondition it
  asks the terms to be `ts` (`TermData`: each monomial's indices (`WordsAt`), their count, owned by the caller, and
  the coefficient) and the column to be `cs` (`EListAt`, its length word, owned by the caller), so that the calls keep
  them. The sum is `Model.eSum` of each term's product (`tval`, `Model.Layout.termValue` in limbs); an index past the
  column panics. The loops are `ESumFormT`'s: the outer one carries the sum of the terms before the index in `s2`,
  `s0`, the inner one the running product in `a0`, `a1`; `E::mul` through its total contract, whose postcondition is
  the product.

  ## Main definitions

  * `pprod`, `tval`, `TermData`, `PreF`, `PostF`, `SumFnT`, `specW`

  ## Main results

  * `after`, `inner`, `outer`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumFormT
import Rv64mc.Proof.Field.ESumNovelW
import Rv64mc.Proof.Field.ESumRcBitsW

namespace Rv64mc.Proof.Field.ESumFormW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Field.ESumNovelW (owned_keeps)
open Rv64mc.Proof.Field.ESumFormT (TermsW SumPreT Mem call_back kept count_toNat OInv IInv off_eq)
open Rv64mc.Gen.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 (Link tmpl)

/-- The product of `c0` and the column's entries at the first `k` indices. -/
def pprod (cs : List Model.Limbs) (mono : List Word) (c0 : Model.Limbs) (k : Nat) : Model.Limbs :=
  (mono.take k).foldl (fun acc i => Model.eMul acc (cs.getD i.toNat Model.eZero)) c0

/-- A term's value: its coefficient times the column's entries at its monomial's indices. -/
def tval (cs : List Model.Limbs) (t : List Word × Model.Limbs) : Model.Limbs := pprod cs t.1 t.2 t.1.length

theorem pprod_succ {cs : List Model.Limbs} {mono : List Word} {c0 : Model.Limbs} {k : Nat} (hk : k < mono.length) :
    pprod cs mono c0 (k + 1) = Model.eMul (pprod cs mono c0 k) (cs.getD mono[k].toNat Model.eZero) := by
  rw [pprod, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk]; rfl

/-- The sum of the first `j` terms' values. -/
def osum (cs : List Model.Limbs) (ts : List (List Word × Model.Limbs)) (j : Nat) : Model.Limbs :=
  ((ts.map (tval cs)).take j).foldl Model.eAdd Model.eZero

theorem osum_succ {cs : List Model.Limbs} {ts : List (List Word × Model.Limbs)} {j : Nat} (hj : j < ts.length) :
    osum cs ts (j + 1) = Model.eAdd (osum cs ts j) (tval cs ts[j]) := by
  have hj' : j < (ts.map (tval cs)).length := by simp [hj]
  rw [osum, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj']
  simp [osum]

theorem osum_len (cs : List Model.Limbs) (ts : List (List Word × Model.Limbs)) :
    osum cs ts ts.length = Model.eSum (ts.map (tval cs)) := by
  rw [osum, show ts.length = (ts.map (tval cs)).length by simp, List.take_length]; rfl

/-- **The terms at `q`** (`40` bytes each: the monomial's capacity, pointer and length, the coefficient's limbs) hold
    `ts`, each monomial owned by the caller at `top`. -/
structure TermData (env : Env) (top : Word) (m : MachineState) (q : Word) (ts : List (List Word × Model.Limbs)) :
    Prop where
  bnd : q.toNat + 40 * ts.length < 2 ^ 64
  mono : ∀ j (h : j < ts.length), WordsAt m (m.getMem (q + BitVec.ofNat 64 (40 * j) + 8#64)) ts[j].1
  mlen : ∀ j (h : j < ts.length), m.getMem (q + BitVec.ofNat 64 (40 * j) + 16#64) = BitVec.ofNat 64 ts[j].1.length
  mown : ∀ j (h : j < ts.length),
    env.Owned m top (m.getMem (q + BitVec.ofNat 64 (40 * j) + 8#64)) (8 * ts[j].1.length)
  c0 : ∀ j (h : j < ts.length), m.getMem (q + BitVec.ofNat 64 (40 * j) + 24#64) = ts[j].2.1
  c1 : ∀ j (h : j < ts.length), m.getMem (q + BitVec.ofNat 64 (40 * j) + 32#64) = ts[j].2.2

/-- The functional precondition: `ESumFormT`'s, the terms `ts` (`TermData`, the end after them) and the column `cs`
    (`EListAt`, its length word, owned by the caller). -/
def PreF (env : Env) (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SumPreT env regs m ∧
    m.getMem (regs .x10 + 8#64) = m.getMem (regs .x10) + BitVec.ofNat 64 (40 * ts.length) ∧
    TermData env (regs .x2) m (m.getMem (regs .x10)) ts ∧ EListAt m (m.getMem (regs .x10 + 16#64)) cs ∧
    m.getMem (regs .x10 + 24#64) = BitVec.ofNat 64 cs.length ∧
    env.Owned m (regs .x2) (m.getMem (regs .x10 + 16#64)) (16 * cs.length)

/-- The sum's limbs in `a0`, `a1`. -/
def PostF (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) (_regs : Reg → Word) (_m : MachineState)
    (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (Model.eSum (ts.map (tval cs))).1 ∧ r' .x11 = (Model.eSum (ts.map (tval cs))).2

/-- **The functional total contract.** -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cs, HoldsT env p i need (PreF env ts cs) (PostF ts cs) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cs, HoldsW env p i need (PreF env ts cs) (PostF ts cs) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun ts cs => (h ts cs).holds_abort_code

/-- The outer loop's head: `ESumFormT.OInv`, the sum of the terms before the index `x20` in `s2`, `s0`. -/
def OInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ts : List (List Word × Model.Limbs))
    (cs : List Model.Limbs) (q c cl : Word) (d : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m q c cl ts.length d R M ∧ R .x18 = (osum cs ts (R .x20).toNat).1 ∧
    R .x8 = (osum cs ts (R .x20).toNat).2

set_option rv_sym.heap true in
/-- **The step to the next term** (instruction 27), the term's value in `a0`, `a1`: added to the sum, the index
    advanced, then the return after the last term, or the outer loop's head with one term fewer (`hnext`). -/
theorem after (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {ts : List (List Word × Model.Limbs)} {cs : List Model.Limbs}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF ts cs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q c cl : Word} {d : Nat} (hnext : ∀ R M, 2 ≤ d → OInvF env ret top regs m ts cs q c cl (d - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInvF env ret top regs m ts cs q c cl d R M → (hj : (R .x20).toNat < ts.length) →
      R .x10 = (tval cs ts[(R .x20).toNat]).1 → R .x11 = (tval cs ts[(R .x20).toNat]).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hj h10 h11
  obtain ⟨⟨-, -, -, -, -, -, -, h21, h20, hd1, hM⟩, h18, h8⟩ := id hI
  have hx20 : (R .x20 + 1#64).toNat = (R .x20).toNat + 1 := toNat_add_ofNat (by have := (R .x21).isLt; omega)
  have hs := osum_succ (cs := cs) hj
  rw [← hx20] at hs
  have hI' : OInv env ret top regs m q c cl ts.length d R M ∧ R .x18 = (osum cs ts (R .x20).toNat).1 ∧
      R .x8 = (osum cs ts (R .x20).toNat).2 ∧ R .x10 = (tval cs ts[(R .x20).toNat]).1 ∧
      R .x11 = (tval cs ts[(R .x20).toNat]).2 := ⟨hI.1, h18, h8, h10, h11⟩
  clear hI h18 h8 h10 h11
  rv_introT hI'
  rv_symT hp stop [62] with [hlim]
  · have hz : (R .x20).toNat + 1 = ts.length := by have := congrArg BitVec.toNat hc; omega
    rw [← osum_len, ← hz, osum_succ hj]; exact BitVec.xor_comm _ _
  · have hz : (R .x20).toNat + 1 = ts.length := by have := congrArg BitVec.toNat hc; omega
    rw [← osum_len, ← hz, osum_succ hj]; exact BitVec.xor_comm _ _
  · have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by omega))
    refine hnext _ _ hd2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, ?_, by omega, hM⟩, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · omega
    · rw [hs]; exact BitVec.xor_comm _ _
    · rw [hs]; exact BitVec.xor_comm _ _

/-- The inner loop's head: `ESumFormT.IInv` over the monomial `mono`, the outer sum, and the product of `c0` and the
    entries at the indices before the next in `a0`, `a1`. -/
def IInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ts : List (List Word × Model.Limbs))
    (cs : List Model.Limbs) (q c cl : Word) (d : Nat) (mp : Word) (mono : List Word) (c0 : Model.Limbs) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m q c cl ts.length d mp mono.length k R M ∧ R .x18 = (osum cs ts (R .x20).toNat).1 ∧
    R .x8 = (osum cs ts (R .x20).toNat).2 ∧ R .x10 = (pprod cs mono c0 (mono.length - k)).1 ∧
    R .x11 = (pprod cs mono c0 (mono.length - k)).2

/-- The column's entry at an index below its length, both limbs, as the code addresses it. -/
theorem col_val {M : MachineState} {c : Word} {cs : List Model.Limbs} (he : EListAt M c cs) {z : Word}
    (hz : z < BitVec.ofNat 64 cs.length) :
    M.getMem (c + z <<< 4) = (cs.getD z.toNat Model.eZero).1 ∧
      M.getMem (c + z <<< 4 + 8#64) = (cs.getD z.toNat Model.eZero).2 := by
  rw [BitVec.add_comm c]; exact ESumRcBitsW.entry_val he hz

set_option rv_sym.heap true in
/-- **The inner loop**, from its head: the index read and checked against the column's length (`panic_bounds_check`
    past it), the column's entry, `E::mul` of the product and it, then back to the head (one index fewer) or the step
    to the next term (`hafter`, with the term's value). -/
theorem inner (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU needP : Nat} (hnU : 80 + needU ≤ need) (hnP : 80 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {ts : List (List Word × Model.Limbs)} {cs : List Model.Limbs}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    {q c cl mp : Word} {d : Nat} {mono : List Word} {c0 : Model.Limbs} (htab : TabW env c cl)
    (hwm : InWin env mp (8 * mono.length)) (ham : mp.toNat % 8 = 0) (hmw : WordsAt m mp mono)
    (hmo : env.Owned m top mp (8 * mono.length)) (hce : EListAt m c cs) (hcl : cl = BitVec.ofNat 64 cs.length)
    (hco : env.Owned m top c (16 * cs.length))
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
  clear hcM vi hs hmw hce hmo hco e24
  rv_introT hI
  rv_symT hp stop [54, 80] with [hL, hlim] using [hmul, hpanic]
  any_goals first
    | exact (htab.entry hW hc).1.1
    | exact (htab.entry hW hc).1.2
    | exact (htab.entry hW hc).2.1
    | exact (htab.entry hW hc).2.2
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
/-- **The outer loop**, from its head: the term's monomial length and coefficient read, then the inner loop from its
    first index, or (an empty monomial) the step to the next term. -/
theorem outer (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU needP : Nat} (hnU : 80 + needU ≤ need) (hnP : 80 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {ts : List (List Word × Model.Limbs)} {cs : List Model.Limbs}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF ts cs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    {q c cl : Word} (htab : TabW env c cl) (hwq : InWin env q (40 * ts.length)) (haq : q.toNat % 8 = 0)
    (hoq : env.Owned m top q (40 * ts.length)) (hts : TermsW env m q ts.length) (htd : TermData env top m q ts)
    (hce : EListAt m c cs) (hcl : cl = BitVec.ofNat 64 cs.length) (hco : env.Owned m top c (16 * cs.length)) :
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
    exact inner env p i L hp hL hnU hnP hmul hpanic hstop hstk hal hW hnx htab hwm ham (htd.mono _ hj)
      (htd.mown _ hj) hce hcl hco hpk.down _ _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, h20, hd1, hM⟩,
        by simp only [Tactic.rf]; rw [BitVec.toNat_ofNat]; omega,
        hl1, le_rfl, by simp only [Tactic.rf]; omega⟩, rfl, rfl,
        by simp only [Tactic.rf, Nat.sub_self]; rfl, by simp only [Tactic.rf, Nat.sub_self]; rfl⟩

end Rv64mc.Proof.Field.ESumFormW

namespace Rv64mc.Proof.Field.ESumFormW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Field.ESumFormT (count_toNat)
open Rv64mc.Gen.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 (Link tmpl)

set_option rv_sym.heap true in
/-- **`Form::evaluate`'s sum computes its sum**: none for no terms, else the terms' count, then the outer loop from
    the first term. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU needP : Nat} (hnU : 80 + needU ≤ need) (hnP : 80 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hpanic : Aborts env p L.panicBoundsCheck.idx needP) :
    SumFnT env p i need := by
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
  refine outer env p i L hp hL hnU hnP hmul hpanic hk hstop hpre_3 hpre_21 hpre_22 hpre_5 hpre_14 hwq haq hoq hpre_13
    hpre_16 hpre_17 hpre_18 ⟨hpre_19, hpre_20⟩ ts.length _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; exact hn, by simp only [Tactic.rf]; simp,
      by have : ts.length ≠ 0 := fun h => hc (by apply BitVec.eq_of_toNat_eq; omega)
         omega, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  all_goals simp only [Tactic.rf]; rfl

end Rv64mc.Proof.Field.ESumFormW
