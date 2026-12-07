/-
  LeanVM.Guest.B1.Whir.LpSound

  `level_positions` (a level's query positions: the first word decoded, the other squeezes and
  their decodes), soundly.
-/

module

public import LeanVM.Guest.B1.Whir.Squeezes
public import LeanVM.Guest.B1.Whir.HelperT
public import LeanVM.Guest.B1.Whir.RateCfg
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Whir.Loops
public import LeanVM.Guest.B1.Whir.DataSpecP
import LeanVM.Guest.B1.Whir.Commit
import LeanVM.Guest.B1.Whir.SqLoop
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `level_positions`, soundly

`MeaningLevelPositions S d cd`: on `[w0, f0..f4, queries, tabs, g^S]`, sample `j < S` (`sqSample`:
`w0`, then the squeezes from the capacity `[f0..f4]`) decoded into the records at
`queries·g^(j·(128/d))`, the returns the capacity after `S - 1` squeezes. `lp_sound`: a call of a
specialization whose body and loop are the templates establishes it (`sqLoop_sound`, `sqChain`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {P : Program} {rd : Reader}

/-- **What `level_positions__L{d}_L{cd}` establishes** at `S` squeezes on
`[w0, f0..f4, queries, tabs, g^S]`. -/
def MeaningLevelPositions (S d cd : ℕ) (rd : Reader) (args rets : List E) : Prop :=
  (∀ j < S, MeaningDecodeQueryWindows d cd rd
      [sqSample (args.getD 0 0) ((args.drop 1).take 5) j,
        args.getD 6 0 * gen ^ (j * (128 / d)), args.getD 7 0] []) ∧
    rets = ((⟨(args.drop 1).take 5, []⟩ : Fs).squeezeN (S - 1)).2.cap

/-- `level_positions`' body but its return. -/
def lpBodyA (d cd : ℕ) (loop : FnId) : List Stmt :=
  [osCst 9 (gw 1), osMul 10 8 9, osMul 11 10 10, osMul 12 11 11, osMul 13 12 10,
    .atom (.hint (.allocDyn (.n 14) (.n 13)))] ⧺
    ((List.range 5).map fun i ↦ osLd (1 + i) 14 (5 + i)) ⧺
    [.call (dqwName d cd) [.n 0, .n 6, .n 7] []] ⧺
    osLoopCallR loop 1 8 [14, 6, 7] 15 ⧺
    [osMul 18 8 8, osMul 19 18 18, osMul 20 19 8, osMul 21 14 20] ⧺
    ((List.range 5).map fun i ↦ osLd (22 + i) 21 i) ⧺
    ((List.range 5).map fun i ↦ osCp (27 + i) (22 + i))

theorem lpBody_split (d cd : ℕ) (loop : FnId) :
    lpBody d cd loop = lpBodyA d cd loop ⧺ [.ret ((List.range 5).map fun i ↦ .n (27 + i))] := by
  simp only [lpBody, lpBodyA, List.append_assoc]

theorem lpBodyA_flat (d cd : ℕ) (loop : FnId) : (lpBodyA d cd loop).all Stmt.flat = true := by
  simp [lpBodyA, osLoopCallR, Stmt.flat, List.range_succ]

/-- **`level_positions`, soundly**: a call of a specialization whose body is `lpBody d cd loop`
and whose loop is `lpLoopBody d cd loop`, at `g^S` its last argument, on a memory image whose
window tables are at the argument `tabs`, establishes `MeaningLevelPositions`. -/
theorem lp_sound {name loop : FnId} {S d cd : ℕ}
    (hf : FnIsP P name (osParams 9) (lpBody d cd loop))
    (hl : FnIsP P loop (osParams 5) (lpLoopBody d cd loop))
    (hpw : digitsVal (osPowDigits (128 / d)) 1 = 128 / d)
    (hS : 1 ≤ S) (hSo : S < ordG)
    (hdec : ∀ a r, WinTabs rd (a.getD 2 0) → P.Rel rd (dqwName d cd) a r →
      MeaningDecodeQueryWindows d cd rd a r)
    {args rets : List E} (hwt : WinTabs rd (args.getD 7 0)) (hSg : args.getD 8 0 = gen ^ S)
    (hrel : P.Rel rd name args rets) : MeaningLevelPositions S d cd rd args rets := by
  obtain ⟨fn, hfind, hps, hb⟩ := hf
  obtain ⟨fn', hf', σ, hp, hh⟩ := (rel_iff P _ _ _).mp hrel
  rw [hfind] at hf'
  cases hf'
  rw [hb, lpBody_split, holdsList_flat_ret _ (lpBodyA_flat d cd loop)] at hh
  obtain ⟨hok, hret⟩ := hh
  rw [hps] at hp
  have ha : ∀ i < 9, σ (.n i) = args.getD i 0 := by
    intro i hi
    rw [← hp]
    simp [osParams, List.getD_eq_getElem?_getD, hi]
  simp only [lpBodyA, allOk_append, and_assoc] at hok
  obtain ⟨-, hst, hdc, hlp, e16, hlast, hcp⟩ := hok
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_copy, osLd,
    osCp] at hst hlast hcp
  obtain ⟨l0, l1, l2, l3, l4⟩ := hst
  obtain ⟨m0, m1, m2, m3, m4⟩ := hlast
  obtain ⟨c0, c1, c2, c3, c4⟩ := hcp
  set cap := [σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] with hcapd
  have hcapA : (args.drop 1).take 5 = cap := by
    rw [hcapd, ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
      ha 5 (by decide), ← hp]
    simp [osParams, List.range_succ]
  have hwt' : WinTabs rd (σ (.n 7)) := by rw [ha 7 (by decide)]; exact hwt
  have hS8 : σ (.n 8) = gen ^ S := by rw [ha 8 (by decide)]; exact hSg
  -- the first word
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_call, List.map_cons, List.map_nil] at hdc
  have hD0 := hdec _ _ (by simpa using hwt') hdc
  -- the loop
  simp only [osLoopCallR, allOk_cons, allOk_nil, and_true, holds_const, holds_add, osCst, osAdd,
    StmtOk, List.map_cons, List.map_nil] at hlp
  obtain ⟨g1, gsum, g3, -, hcall⟩ := hlp
  have hg1 : gw 1 = gen ^ 1 := gw_eq (by decide)
  have h0 : ∀ i < 5, LoadHolds rd (σ (.n 14)) (5 * 1 + i) (cap.getD i 0) := by
    intro i hi
    interval_cases i
    exacts [l0, l1, l2, l3, l4]
  have hit : ∀ j, 1 ≤ j → j < 1 + (S - 1) →
      SqIter rd d cd (σ (.n 14)) (σ (.n 6)) (σ (.n 7)) (gen ^ j) := by
    intro j h1 h2
    obtain ⟨fl, hfl, hpl, hbl⟩ := hl
    exact sqLoop_sound hfl (lpLv d cd) hpl hbl hpw
      (fun a r ha hc ↦ hdec a r ha hc) (e := 1) (by omega) hSo _ _ _ hwt'
      (fun hne ↦ by
        have := hcall (by rw [gsum, g1, hS8, hg1]; exact hne)
        rwa [g3, hS8, hg1] at this) j h1 (by omega)
  obtain ⟨hrows, hdecs⟩ := sqChain cap rfl h0 hit
  -- the last capacity
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, osMul] at e16
  obtain ⟨e18, e19, e20, e21⟩ := e16
  have hoff : 5 * (1 + (S - 1)) = S * 5 := by omega
  have h21 : σ (.n 21) = σ (.n 14) * gen ^ (S * 5) := by
    rw [e21, e20, e19, e18, hS8]; ring
  have hrowE : ∀ i < 5, LoadHolds rd (σ (.n 14)) (5 * (1 + (S - 1)) + i)
      ([σ (.n 22), σ (.n 23), σ (.n 24), σ (.n 25), σ (.n 26)].getD i 0) := by
    intro i hi
    rw [hoff, ← loadHolds_mul_gen_pow, ← h21]
    interval_cases i
    exacts [m0, m1, m2, m3, m4]
  have hcl : ((⟨cap, []⟩ : Fs).squeezeN (S - 1)).2.cap.length = 5 := by
    rcases h : S - 1 with _ | n
    · rfl
    · rw [squeezeN_snoc]; simp [Fs.squeeze, capOf]
  have hfin := five_eq (by rfl) hcl hrowE (hrows _ le_rfl)
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [hcapA]
    rcases j with _ | j
    · rw [← ha 0 (by decide), ← ha 6 (by decide), ← ha 7 (by decide)]
      simpa [sqSample] using hD0
    · have := hdecs j (by omega)
      rw [← ha 0 (by decide), ← ha 6 (by decide), ← ha 7 (by decide)]
      simpa [sqSample, Nat.add_comm 1 j] using this
  · rw [hcapA, ← hret, ← hfin]
    simp [List.range_succ, c0, c1, c2, c3, c4]


/-! ## The template's positions -/

/-- **A level's positions, soundly**: the dispatch on the rate into `level_positions` (whose calls of
`C` give `MeaningLevelPositions` at the rate's row `lv`), at the level's records
`queries·g^posOff` and `g^squeezes` (`osRates`), from the capacity `cap` the guest carries and the
query grind's challenge `w0`. -/
theorem osPositions_sound {C : CallRel} {σ : Val} {c : OsCfg} {lvl : ℕ} {lv : OsLv} {st : OsSt}
    (hlp : ∀ a r, WinTabs rd (a.getD 7 0) → a.getD 8 0 = gen ^ lv.squeezes → C (osPositionsName lv) a r →
      MeaningLevelPositions lv.squeezes lv.depth lv.capDepth rd a r)
    (hr : LvRate σ c lvl lv) (hwt : WinTabs rd (σ (.n osTabs)))
    (hlpv : σ (.n st.lp) = σ (.n (osQpos c)) * gen ^ lv.posOff)
    (hsq : σ (.n ((st.rts.getLast?.getD []).getD 1 0)) = gen ^ lv.squeezes)
    (hm : MatsOk σ st.mats) (hfs : st.fs.length = 5) {cap : List E} (hF : st.F σ = ⟨cap, []⟩)
    {w0 : E} (hw0 : σ (.n st.word0) = w0) (hok : AllOk C rd σ (osPositions c lvl st).1) :
    SqOut rd σ c lv st (osPositions c lvl st).2 w0 cap := by
  unfold osPositions at hok ⊢
  simp only [allOk_cons, allOk_nil, and_true] at hok
  have hcap : cap = st.fs.map fun i ↦ σ (.n i) := by
    have := congrArg Fs.cap hF; simpa [OsSt.F] using this.symm
  obtain ⟨f0, f1, f2, f3, f4, hf⟩ := fs_five st hfs
  have hc := hlp _ _ (by simpa [hf] using hwt) (by simpa [hf] using hsq)
    (dispatch_rate hr osPositionsName hok)
  obtain ⟨hdec, hret⟩ := hc
  have hargs : ((((st.word0 :: st.fs ++ [st.lp, osTabs, (st.rts.getLast?.getD []).getD 1 0]).map
        V.n).map σ).drop 1).take 5 = cap := by
    rw [hcap, hf]; simp
  rw [hargs] at hdec hret
  dsimp only
  refine ⟨fun j hj ↦ ?_, ?_, by simp, hm, rfl, rfl, rfl, rfl⟩
  · have := hdec j hj
    simp only [List.map_cons, List.map_append, List.map_nil, hw0, hf] at this
    simpa [hlpv, mul_assoc, ← pow_add] using this
  · simp only [OsSt.F]
    refine (fs_mk_eq ?_ (squeezeN_pend rfl _)).symm
    rw [← hret]
    simp [osRun, List.range_succ]

end
end LeanVM.Guest.B1.Whir
