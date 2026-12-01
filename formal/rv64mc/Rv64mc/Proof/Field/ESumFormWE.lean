/-
  Rv64mc.Proof.Field.ESumFormWE

  A second functional contract of `Form::evaluate`'s sum (index 33), beside track P3's `ESumFormW.SumFnT`: the same
  statement, except that an empty monomial's pointer need not be owned (`TermDataE.mown`: length `0` or `Owned`).
  Callers hold no fact about a capacity-0 vector's pointer (`VecReprT.BufT`, `Spec.Layout.BufIn` say nothing of it),
  and every `block_form` of `verify_bus_balance` has a term with the empty monomial. The loop reads the monomial's
  words only when its length is not `0`, so P3's proof goes through: its `outer` and `total` are restated here over
  `TermDataE` (`outerE`, `total`), reusing P3's `after`, `inner` and invariants unchanged. `TermData` gives `TermDataE`
  (`TermData.toE`), so the first contract's callers meet the second's precondition.

  ## Main definitions

  * `TermDataE`, `PreFE`, `SumFnTE`, `specWE`

  ## Main results

  * `TermData.toE`, `preFE_of`, `outerE`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumFormW

namespace Rv64mc.Proof.Field.ESumFormWE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Field.ESumFormT (TermsW SumPreT Mem call_back kept count_toNat OInv IInv off_eq)
open Rv64mc.Proof.Field.ESumFormW (pprod tval TermData PostF OInvF after inner)
open Rv64mc.Gen.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 (Link tmpl)

/-- **The terms at `q` hold `ts`**, as `ESumFormW.TermData`, but an empty monomial's pointer unconstrained. -/
structure TermDataE (env : Env) (top : Word) (m : MachineState) (q : Word) (ts : List (List Word × Model.Limbs)) :
    Prop where
  bnd : q.toNat + 40 * ts.length < 2 ^ 64
  mono : ∀ j (h : j < ts.length), WordsAt m (m.getMem (q + BitVec.ofNat 64 (40 * j) + 8#64)) ts[j].1
  mlen : ∀ j (h : j < ts.length), m.getMem (q + BitVec.ofNat 64 (40 * j) + 16#64) = BitVec.ofNat 64 ts[j].1.length
  mown : ∀ j (h : j < ts.length), ts[j].1.length = 0 ∨
    env.Owned m top (m.getMem (q + BitVec.ofNat 64 (40 * j) + 8#64)) (8 * ts[j].1.length)
  c0 : ∀ j (h : j < ts.length), m.getMem (q + BitVec.ofNat 64 (40 * j) + 24#64) = ts[j].2.1
  c1 : ∀ j (h : j < ts.length), m.getMem (q + BitVec.ofNat 64 (40 * j) + 32#64) = ts[j].2.2

theorem TermData.toE {env : Env} {top : Word} {m : MachineState} {q : Word} {ts : List (List Word × Model.Limbs)}
    (h : TermData env top m q ts) : TermDataE env top m q ts :=
  ⟨h.bnd, h.mono, h.mlen, fun j hj => .inr (h.mown j hj), h.c0, h.c1⟩

/-- The functional precondition: `ESumFormW.PreF` with `TermDataE`. -/
def PreFE (env : Env) (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SumPreT env regs m ∧
    m.getMem (regs .x10 + 8#64) = m.getMem (regs .x10) + BitVec.ofNat 64 (40 * ts.length) ∧
    TermDataE env (regs .x2) m (m.getMem (regs .x10)) ts ∧ EListAt m (m.getMem (regs .x10 + 16#64)) cs ∧
    m.getMem (regs .x10 + 24#64) = BitVec.ofNat 64 cs.length ∧
    env.Owned m (regs .x2) (m.getMem (regs .x10 + 16#64)) (16 * cs.length)

theorem preFE_of {env : Env} {ts : List (List Word × Model.Limbs)} {cs : List Model.Limbs} {regs : Reg → Word}
    {m : MachineState} (h : ESumFormW.PreF env ts cs regs m) : PreFE env ts cs regs m :=
  ⟨h.1, h.2.1, TermData.toE h.2.2.1, h.2.2.2⟩

/-- **The second functional total contract**, or the guest's abort. -/
def SumFnTE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cs, HoldsT env p i need (PreFE env ts cs) (PostF ts cs) (Stop := AbortStop)

/-- **Its windowed partial contract.** -/
def specWE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cs, HoldsW env p i need (PreFE env ts cs) (PostF ts cs) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnTE env p i need) : specWE env p i need :=
  fun ts cs => (h ts cs).holds_abort_code

set_option rv_sym.heap true in
/-- **The outer loop** (`ESumFormW.outer` over `TermDataE`), from its head: the term's monomial length and
    coefficient read, then the inner loop from its first index, or (an empty monomial) the step to the next term. -/
theorem outerE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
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
    (hoq : env.Owned m top q (40 * ts.length)) (hts : TermsW env m q ts.length) (htd : TermDataE env top m q ts)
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
      ((htd.mown _ hj).resolve_left (by omega)) hce hcl hco hpk.down _ _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, h20, hd1, hM⟩,
        by simp only [Tactic.rf]; rw [BitVec.toNat_ofNat]; omega,
        hl1, le_rfl, by simp only [Tactic.rf]; omega⟩, rfl, rfl,
        by simp only [Tactic.rf, Nat.sub_self]; rfl, by simp only [Tactic.rf, Nat.sub_self]; rfl⟩

set_option rv_sym.heap true in
/-- **`Form::evaluate`'s sum computes its sum** over `TermDataE`: none for no terms, else the terms' count, then
    the outer loop from the first term. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU needP : Nat} (hnU : 80 + needU ≤ need) (hnP : 80 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hpanic : Aborts env p L.panicBoundsCheck.idx needP) :
    SumFnTE env p i need := by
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
  refine outerE env p i L hp hL hnU hnP hmul hpanic hk hstop hpre_3 hpre_21 hpre_22 hpre_5 hpre_14 hwq haq hoq hpre_13
    hpre_16 hpre_17 hpre_18 ⟨hpre_19, hpre_20⟩ ts.length _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; exact hn, by simp only [Tactic.rf]; simp,
      by have : ts.length ≠ 0 := fun h => hc (by apply BitVec.eq_of_toNat_eq; omega)
         omega, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  all_goals simp only [Tactic.rf]; rfl

end Rv64mc.Proof.Field.ESumFormWE
