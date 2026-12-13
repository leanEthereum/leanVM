/-
  Guest.Functions.Whir.LpSound

  `level_positions` (a level's query positions: the first word decoded, the other squeezes and
  their decodes), soundly.
-/

module

public import Guest.Functions.Whir.Squeezes
public import Guest.Functions.Whir.HelperT
public import Guest.Functions.Whir.RateCfg
import Guest.StmtsAppend
public import Guest.Functions.Whir.Loops
public import Guest.Functions.Whir.DataSpecP
import Guest.Functions.Whir.Commit
public import Guest.Functions.Whir.SqLoop
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `level_positions`, soundly

`MeaningLevelPositions S d cd`: on `[w0, t0, queries, tabs, g^S]`, the `S - 1` squeezes through
the pointer `t0` (`SqRun`), sample `j < S` (`w0`, then the squeezes) decoded into the records at
`queries·g^(j·(128/d))`, the return the last squeeze's pointer. `lp_sound`: a call of a
specialization whose body and loop are the templates establishes it (`sqLoop_sound`, `sqChain`);
`MeaningLevelPositions.sound`: from a pointer naming `S0`, the samples are `sqSample w0 S0` and the
pointer returned names the state after the squeezes.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open Common

@[expose] public section

variable {P : Program} {rd : Reader}

/-- **What `level_positions__L{d}_L{cd}` establishes** at `S` squeezes on
`[w0, t0, queries, tabs, g^S]`. -/
def MeaningLevelPositions (S d cd : ℕ) (rd : Reader) (args rets : List E) : Prop :=
  ∃ (rs : List E) (t' : E), SqRun rd (S - 1) (args.getD 1 0) rs t' ∧
    (∀ j < S, MeaningDecodeQueryWindows d cd rd
      [(args.getD 0 0 :: rs).getD j 0, args.getD 2 0 * gen ^ (j * (128 / d)), args.getD 3 0] []) ∧
    rets = [t']

theorem squeezeN_getD (S : KeccakState) : ∀ (n j : ℕ), j < n →
    ((⟨S, []⟩ : Fs).squeezeN n).1.getD j 0 = ((⟨S, []⟩ : Fs).squeezeN j).2.squeeze.1
  | n + 1, 0, _ => by simp [Fs.squeezeN]
  | n + 1, j + 1, h => by
    have hp : (⟨S, []⟩ : Fs).squeeze.2 = ⟨(⟨S, []⟩ : Fs).squeeze.2.state, []⟩ := rfl
    rw [Fs.squeezeN, List.getD_cons_succ, hp, squeezeN_getD _ n j (by omega)]
    rfl

/-- **`level_positions` from a pointer naming `S0`**: sample `j` is `sqSample w0 S0 j`, and the
pointer returned names the state after the `S - 1` squeezes. -/
theorem MeaningLevelPositions.sound {S d cd : ℕ} {w0 t0 queries tabs gS : E} {rets : List E}
    {S0 : KeccakState} (h : MeaningLevelPositions S d cd rd [w0, t0, queries, tabs, gS] rets)
    (ht : PtrOf rd t0 S0) :
    (∀ j < S, MeaningDecodeQueryWindows d cd rd
      [sqSample w0 S0 j, queries * gen ^ (j * (128 / d)), tabs] []) ∧
    ∃ t', PtrOf rd t' ((⟨S0, []⟩ : Fs).squeezeN (S - 1)).2.state ∧ rets = [t'] := by
  obtain ⟨rs, t', hs, hdec, rfl⟩ := h
  obtain ⟨hrs, ht'⟩ := SqRun.sound _ hs ht
  refine ⟨fun j hj ↦ ?_, t', ht', rfl⟩
  have := hdec j hj
  rcases j with _ | j
  · simpa [sqSample] using this
  · rw [List.getD_cons_succ, hrs, squeezeN_getD _ _ _ (by omega)] at this
    simpa [sqSample] using this

/-- `level_positions`' body but its return. -/
def lpBodyA (d cd : ℕ) (loop : FnId) : List Stmt :=
  [osCst 5 (gw 1), osMul 6 4 5, .atom (.hint (.allocDyn (.n 7) (.n 6))), osLd 1 7 1,
    .call (dqwName d cd) [.n 0, .n 2, .n 3] []] ⧺
    osLoopCallR loop 1 4 [7, 2, 3] 8 ⧺
    [osMul 11 7 4, osLd 12 11 0]

theorem lpBody_split (d cd : ℕ) (loop : FnId) :
    lpBody d cd loop = lpBodyA d cd loop ⧺ [.ret [.n 12]] := by
  simp only [lpBody, lpBodyA, List.append_assoc]
  rfl

theorem lpBodyA_flat (d cd : ℕ) (loop : FnId) : (lpBodyA d cd loop).all Stmt.flat = true := by
  simp [lpBodyA, osLoopCallR, Stmt.flat]

/-- **`level_positions`, soundly**: a call of a specialization whose body is `lpBody d cd loop`
and whose loop is `lpLoopBody d cd loop`, at `g^S` its last argument, on a memory image whose
window tables are at the argument `tabs`, establishes `MeaningLevelPositions`. -/
theorem lp_sound {name loop : FnId} {S d cd : ℕ}
    (hf : FnIsP P name (osParams 5) (lpBody d cd loop))
    (hl : FnIsP P loop (osParams 5) (lpLoopBody d cd loop))
    (hpw : digitsVal (osPowDigits (128 / d)) 1 = 128 / d)
    (hS : 1 ≤ S) (hSo : S < ordG)
    (hdec : ∀ a r, WinTabs rd (a.getD 2 0) → P.Rel rd (dqwName d cd) a r →
      MeaningDecodeQueryWindows d cd rd a r)
    {args rets : List E} (hwt : WinTabs rd (args.getD 3 0)) (hSg : args.getD 4 0 = gen ^ S)
    (hrel : P.Rel rd name args rets) : MeaningLevelPositions S d cd rd args rets := by
  obtain ⟨fn, hfind, hps, hb⟩ := hf
  obtain ⟨fn', hf', σ, hp, hh⟩ := (rel_iff P _ _ _).mp hrel
  rw [hfind] at hf'
  cases hf'
  rw [hb, lpBody_split, holdsList_flat_ret _ (lpBodyA_flat d cd loop)] at hh
  obtain ⟨hok, hret⟩ := hh
  rw [hps] at hp
  have ha : ∀ i < 5, σ (.n i) = args.getD i 0 := by
    intro i hi
    rw [← hp]
    simp [osParams, List.getD_eq_getElem?_getD, hi]
  simp only [lpBodyA, allOk_append, and_assoc] at hok
  obtain ⟨hhead, hlp, hlast⟩ := hok
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call, holds_load,
    holds_mul, holds_const, osLd, osMul, osCst, List.map_cons, List.map_nil] at hhead hlast
  obtain ⟨-, -, -, l1, hdc⟩ := hhead
  obtain ⟨m11, l12⟩ := hlast
  have hwt' : WinTabs rd (σ (.n 3)) := by rw [ha 3 (by decide)]; exact hwt
  have hS4 : σ (.n 4) = gen ^ S := by rw [ha 4 (by decide)]; exact hSg
  -- the first word
  have hD0 := hdec _ _ (by simpa using hwt') hdc
  -- the loop
  simp only [osLoopCallR, allOk_cons, allOk_nil, and_true, holds_const, holds_add, osCst, osAdd,
    StmtOk, List.map_cons, List.map_nil] at hlp
  obtain ⟨g1, gsum, g3, -, hcall⟩ := hlp
  have hg1 : gw 1 = gen ^ 1 := gw_eq (by decide)
  have hit : ∀ j, 1 ≤ j → j < 1 + (S - 1) →
      SqIter rd d cd (σ (.n 7)) (σ (.n 2)) (σ (.n 3)) (gen ^ j) := by
    intro j h1 h2
    obtain ⟨fl, hfl, hpl, hbl⟩ := hl
    exact sqLoop_sound hfl (lpLv d cd) hpl hbl hpw
      (fun a r ha hc ↦ hdec a r ha hc) (e := 1) (by omega) hSo _ _ _ hwt'
      (fun hne ↦ by
        have := hcall (by rw [gsum, g1, hS4, hg1]; exact hne)
        rwa [g3, hS4, hg1] at this) j h1 (by omega)
  have h0 : LoadHolds rd (σ (.n 7)) 1 (σ (.n 1)) := l1
  obtain ⟨rs, t', hs, hlt, hdecs⟩ := sqChain (S - 1) 1 (σ (.n 1)) h0 hit
  -- the last pointer
  have h11 : σ (.n 11) = σ (.n 7) * gen ^ (1 + (S - 1)) := by
    rw [m11, hS4, show 1 + (S - 1) = S by omega]
  rw [h11, loadHolds_mul_gen_pow, Nat.add_zero] at l12
  refine ⟨rs, t', by rw [← ha 1 (by decide)]; exact hs, fun j hj ↦ ?_, ?_⟩
  · rw [← ha 0 (by decide), ← ha 2 (by decide), ← ha 3 (by decide)]
    rcases j with _ | j
    · simpa using hD0
    · have := hdecs j (by omega)
      simpa [Nat.add_comm 1 j] using this
  · rw [← hret, List.map_cons, List.map_nil, loadHolds_unique l12 hlt]

/-! ## The template's positions -/

/-- **A level's positions, soundly**: the dispatch on the rate into
`level_positions` (whose calls of `C` give `MeaningLevelPositions` at the rate's row `lv`), at the
level's records `queries·g^posOff` and `g^squeezes` (`osRates`), from the sponge holding `S` the
guest carries (its pointer materialized, `osPtr`) and the query grind's challenge `w0`. -/
theorem osPositions_sound {C : CallRel}
    {σ : Val} {c : OsCfg} {lvl : ℕ} {lv : OsLv} {st : OsSt}
    (hlp : ∀ a r, WinTabs rd (a.getD 3 0) → a.getD 4 0 = gen ^ lv.squeezes →
      C (osPositionsName lv) a r → MeaningLevelPositions lv.squeezes lv.depth lv.capDepth rd a r)
    (hr : LvRate σ c lvl lv) (hwt : WinTabs rd (σ (.n osTabs)))
    (hlpv : σ (.n st.lp) = σ (.n (osQpos c)) * gen ^ lv.posOff)
    (hsq : σ (.n ((st.rts.getLast?.getD []).getD 1 0)) = gen ^ lv.squeezes)
    {S : KeccakState} (ht : SpOf rd σ st S)
    {w0 : E} (hw0 : σ (.n st.word0) = w0) (hok : AllOk C rd σ (osPositions c lvl st).1) :
    SqOut rd σ c lv st (osPositions c lvl st).2 w0 S := by
  unfold osPositions at hok ⊢
  rw [allOk_append] at hok
  obtain ⟨hpt, hok⟩ := hok
  obtain ⟨hptr, -⟩ := osPtr_ptrOf hpt ht
  simp only [allOk_cons, allOk_nil, and_true] at hok
  have hc := hlp _ _ (by simpa using hwt) (by simpa using hsq) (dispatch_rate hr osPositionsName hok)
  simp only [List.map_cons, List.map_nil] at hc
  obtain ⟨hdec, t', ht', hret⟩ := hc.sound hptr
  simp only [List.cons.injEq, and_true] at hret
  refine ⟨fun j hj ↦ ?_, by show PtrOf _ _ _; rw [hret]; exact ht', rfl, rfl, rfl, rfl, rfl⟩
  have := hdec j hj
  rw [hw0, hlpv, mul_assoc, ← pow_add] at this
  exact this

end
end LeanVM.Guest.Functions.Whir
