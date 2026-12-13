/-
  Guest.Functions.Whir.CHonLvP

  A level of the honest run: the guest's sponges and samples are the Spec's.
-/

module

public import Guest.Functions.Whir.CHonLv
import Guest.Functions.Whir.LastRun
public import Guest.Functions.Whir.LevelSpec
public import Guest.Functions.Whir.Finish
public import Guest.Functions.Whir.CTail
public import Guest.Functions.Whir.CInvLast
public import Guest.Data.NameStrings
import Iop.ToMathlib.List
import Guest.Functions.Whir.LevelRun
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two

/-!
# The guest's sponges are the Spec's

On a level `L : LvAt` of the honest run and the guest's data of it (`LvAt.midW`, `LvAt.finWD`),
with the level's row `lv` of the tables matching the Spec's level, from the state `L.S` entering
it: the state after the folds (`S1`), the query grind's permutation (`S2` = `qS`), the state after
the squeezes (`S3` = `F3`), `λ` and its squeeze's permutation, the out-of-domain point
(`MidEqs`); the samples and the squeezes' states (`lvAt_words`); the rounds' challenges in memory
(`roundsMem_of`); a non-final level's claim, the next level's less the deficit (`midClaim`); the
final level's sponges (`FinEqs`), its terminal (`finEnd_w`) and closing rounds' calls
(`tailC_of`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions Common
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Pcs.Verifier Common.Parameters Common.Transcript
open LeanVM.Guest.Value

@[expose] public section

/-- What a non-final level's guest data and the Spec agree on. -/
structure MidEqs (logN : ℕ) (L L' : LvAt) (lv : OsLv) (cl : E) (M : MidW) : Prop where
  S1 : M.S1 lv L.S cl = L.S1
  S2 : M.S2 lv L.S cl = L.qS logN
  S3 : M.S3 lv L.S cl = (L.F3 logN).state
  F3pend : (L.F3 logN).pend = []
  SL : M.SL lv L.S cl = (L.F3 logN).perm
  lam : M.lam lv L.S cl = L.lam logN
  S' : L'.S = M.SL lv L.S cl
  z0 : challengeOf (omState ⟨L.S1, []⟩ M.msg (some M.n1)) ::
      ((⟨omState ⟨L.S1, []⟩ M.msg (some M.n1), []⟩ : Fs).squeezeN (lv.logCols - 1)).1 = (L.osRec logN).z0

/-- **A non-final level: the guest's sponges are the Spec's.** -/
theorem midEqs {logN index : ℕ} {L L' : LvAt} (hN : LvAt.NextStep logN index L L') {lv : OsLv}
    (hfold : L.level.fold = lv.folds) (hmu : L.mu logN = lv.logCols) (hdep : lv.depth = L.dp logN)
    (hq : L.level.queries = lv.queries) (hsq : lv.squeezes = sqCount (128 / lv.depth) lv.queries)
    (r0 r1 pS cl : E) (p : E × E × E × E × E) : MidEqs logN L L' lv cl (L.midW r0 r1 pS p) := by
  obtain ⟨rw, W, hd, -, -, -, -, -, -, hS', -⟩ := hN
  have hrw : L.rw = rw := by simp [LvAt.rw, hd]
  have hnw : L.nw = W := by simp [LvAt.nw, hd]
  set M := L.midW r0 r1 pS p with hM
  have hc1 : M.S1 lv L.S cl = L.S1 := by
    simp only [hM, MidW.S1, LvAt.midW, LvAt.S1, roundsTr_cap, hfold]
  have hF : L.F = ⟨L.S1, []⟩ := rfl
  have hmsg : M.msg = W.x0 :: W.x1 :: W.high := by simp [hM, MidW.msg, LvAt.midW, hnw]
  have hn1 : M.n1 = W.n1 := by simp [hM, LvAt.midW, hnw]
  -- the out-of-domain point
  have hpt : oodPt L.F (W.x0 :: W.x1 :: W.high) W.n1 (L.mu logN) =
      (challengeOf (omState ⟨L.S1, []⟩ M.msg (some M.n1)) ::
        ((⟨omState ⟨L.S1, []⟩ M.msg (some M.n1), []⟩ : Fs).squeezeN (lv.logCols - 1)).1,
        ⟨spfState L.S1 M.msg M.n1 lv.logCols, []⟩) := by
    rw [oodPt_eq, hmu, hF, hmsg, hn1, Prod.mk.injEq]
    exact ⟨rfl, squeezeN_mk _ _⟩
  have hS2 : M.S2 lv L.S cl = L.qS logN := by
    simp only [MidW.S2, hc1, commitS, LvAt.qS, hd, NextW.qS, oodQ]
    rw [hpt]
    simp [hM, LvAt.midW, hnw]
  have hqS : L.qS logN = W.qS L.F (L.mu logN) := by simp [LvAt.qS, hd]
  have hF3 : L.F3 logN = ⟨M.S3 lv L.S cl, []⟩ := by
    simp only [LvAt.F3, hd, NextW.F3, MidW.S3, sqStateD]
    rw [← hqS, ← hS2, hsq, hdep, hq]
    exact squeezeN_mk _ _
  have hSL : M.SL lv L.S cl = (L.F3 logN).perm := by
    rw [hF3]; rfl
  have hF3' : L.F3 logN = W.F3 L.F (L.mu logN) (L.dp logN) L.level.queries := by simp [LvAt.F3, hd]
  have hrec : L.osRec logN = W.osRec logN L.ix L.level L.s1 L.F L.rounds := by simp [LvAt.osRec, hd]
  refine ⟨hc1, hS2, by rw [hF3], by rw [hF3], hSL, ?_, ?_, ?_⟩
  · simp only [MidW.lam, LvAt.lam, hd, NextW.lam]
    rw [hSL, hF3']
    rfl
  · rw [hS', hSL, hF3']
    simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hrw]
    rfl
  · rw [hrec]
    simp only [NextW.osRec, NextW.ood]
    rw [hpt]

/-- **A level's samples and the squeezes' states**: sample `0` is the query grind's challenge,
sample `j ≥ 1` the next squeeze from `sqS j`; `sqS 1` is the grind's permutation and
`sqS squeezes` the state after the positions' squeezes. -/
theorem lvAt_words (L : LvAt) (logN : ℕ) {lv : OsLv} (hdep : lv.depth = L.dp logN)
    (hq : L.level.queries = lv.queries) (hsq : lv.squeezes = sqCount (128 / lv.depth) lv.queries) :
    L.word logN 0 = challengeOf (L.qS logN) ∧
      (∀ j, 1 ≤ j → (⟨L.sqS logN j, []⟩ : Fs).squeeze.1 = L.word logN j) ∧
      L.sqS logN 1 = L.qS logN ∧ L.sqS logN lv.squeezes = (L.F3 logN).state := by
  refine ⟨rfl, fun j hj ↦ ?_, rfl, ?_⟩
  · simp only [LvAt.word, LvAt.sqS, sqSample, show j ≠ 0 by omega, ↓reduceIte, sqStateD]
    rw [← squeezeN_mk]
  · simp only [LvAt.sqS, sqStateD, LvAt.F3]
    rcases hd : L.d with ⟨rw, W⟩ | ⟨rw, W⟩
    · simp only [NextW.F3, LvAt.qS, hd, hsq, hdep, hq]
    · simp only [FinW.F3, LvAt.qS, hd, hsq, hdep, hq]

/-! ## The rounds' reads -/

theorem roundsSpec_rounds_length : ∀ (n : ℕ) (s : WhirState) (S : KeccakState) (xs : List E),
    (roundsSpec n s S xs).2.length = n
  | 0, _, _, _ => rfl
  | n + 1, s, S, xs => by
    simp only [roundsSpec, List.length_cons, roundsSpec_rounds_length n]

/-- **The rounds' challenges in memory**: from the Spec's `α`s at `fch·g^i` on and its rounds'
`α, β` at `coefs·g^(2i)` on, every round's grind passing, `RoundsMem`. -/
theorem roundsMem_of {rd : K → Option E} {fch coefs : E} : ∀ (n i : ℕ) (s : WhirState) (S : KeccakState)
    (cl : E) (xs : List E), RoundsOk n S xs →
    (∀ j < n, LoadHolds rd fch (i + j) ((roundsSpec n s S xs).1.alphas.getD (s.alphas.length + j) 0)) →
    (∀ j < n, LoadHolds rd coefs (2 * (i + j)) ((roundsSpec n s S xs).2.getD j ⟨0, 0⟩).alpha ∧
      LoadHolds rd coefs (2 * (i + j) + 1) ((roundsSpec n s S xs).2.getD j ⟨0, 0⟩).beta) →
    RoundsMem rd fch coefs n i S cl xs
  | 0, _, _, _, _, _, _, _, _ => trivial
  | n + 1, i, s, S, cl, xs, hok, hg, hc => by
    obtain ⟨hgr, hok'⟩ := hok
    set w := xs.take 5 with hw
    set s1 := (roundSpec s S w).1 with hs1
    obtain ⟨gs, hgs, -⟩ := roundsSpec_alphas n s1 (roundSponge S w).state (xs.drop 5)
    have hspec : roundsSpec (n + 1) s S xs =
        ((roundsSpec n s1 (roundSponge S w).state (xs.drop 5)).1,
          (roundSpec s S w).2 :: (roundsSpec n s1 (roundSponge S w).state (xs.drop 5)).2) := rfl
    have hs1g : s1.alphas = s.alphas ++ [(roundChs S w).1] := rfl
    have hG : (roundsSpec (n + 1) s S xs).1.alphas = s.alphas ++ (roundChs S w).1 :: gs := by
      rw [hspec]
      show (roundsSpec n s1 (roundSponge S w).state (xs.drop 5)).1.alphas = _
      rw [hgs, hs1g, List.append_assoc]
      rfl
    have g0 := hg 0 (by omega)
    rw [hG, show (s.alphas ++ (roundChs S w).1 :: gs).getD (s.alphas.length + 0) 0 = (roundChs S w).1 by
      simp [List.getD_eq_getElem?_getD]] at g0
    have hR : (roundsSpec (n + 1) s S xs).2.getD 0 ⟨0, 0⟩ = ⟨(roundChs S w).2.1, (roundChs S w).2.2⟩ := by
      rw [hspec]; rfl
    obtain ⟨c0, c1⟩ := hc 0 (by omega)
    rw [hR] at c0 c1
    simp only [Nat.add_zero] at c0 c1
    refine ⟨hgr, by rw [loadHolds_mul_gen_pow]; simpa using g0, by rw [loadHolds_mul_gen_pow]; simpa using c0,
      by rw [loadHolds_mul_gen_pow]; exact c1, ?_⟩
    refine roundsMem_of n (i + 1) s1 _ _ _ hok' (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have := hg (j + 1) (by omega)
      rw [hspec] at this
      rw [show s1.alphas.length = s.alphas.length + 1 by simp [hs1g],
        show i + 1 + j = i + (j + 1) by ring, show s.alphas.length + 1 + j = s.alphas.length + (j + 1) by ring]
      exact this
    · have := hc (j + 1) (by omega)
      rw [hspec] at this
      simp only [List.getD_cons_succ] at this
      rw [show i + 1 + j = i + (j + 1) by ring]
      exact this

/-! ## The claims -/

theorem roundsSpec_glued : ∀ (n : ℕ) (s : WhirState) (S : KeccakState) (xs : List E),
    (roundsSpec n s S xs).1.glued = s.glued
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => roundsSpec_glued n _ _ _

/-- **The guest's rounds' claim is the Spec's** but for the deficit `D` times the rounds' `α`s. -/
theorem roundsTr_claim : ∀ (n : ℕ) (s : WhirState) (S : KeccakState) (xs : List E) (D : E),
    (roundsTr n S (s.claim + D) xs).2 = (roundsSpec n s S xs).1.claim +
      ((roundsSpec n s S xs).1.alphas.drop s.alphas.length).prod * D
  | 0, s, _, _, D => by simp [roundsTr, roundsSpec]
  | n + 1, s, S, xs, D => by
    set w := xs.take 5 with hw
    set s1 := (roundSpec s S w).1 with hs1
    have hcl : roundClaimOf S (s.claim + D) w = s1.claim + (roundChs S w).1 * D := by
      simp only [roundClaimOf, hs1, roundSpec, roundChs]
      rw [roundClaim_add]
    have ih := roundsTr_claim n s1 (roundSponge S w).state (xs.drop 5) ((roundChs S w).1 * D)
    obtain ⟨gs, hgs, -⟩ := roundsSpec_alphas n s1 (roundSponge S w).state (xs.drop 5)
    have hs1g : s1.alphas = s.alphas ++ [(roundChs S w).1] := rfl
    show (roundsTr n (roundState S w) (roundClaimOf S (s.claim + D) w) (xs.drop 5)).2 =
      (roundsSpec n s1 (roundSponge S w).state (xs.drop 5)).1.claim +
        ((roundsSpec n s1 (roundSponge S w).state (xs.drop 5)).1.alphas.drop s.alphas.length).prod * D
    rw [hcl, roundState_eq, ih, hgs, hs1g]
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.length_append, List.length_singleton, List.drop_append_of_le_length le_rfl, List.drop_length,
      List.nil_append, List.prod_cons]
    have e : List.drop (s.alphas.length + 1) (s.alphas ++ (roundChs S w).1 :: gs) = gs := by
      rw [show s.alphas ++ (roundChs S w).1 :: gs = (s.alphas ++ [(roundChs S w).1]) ++ gs by simp,
        show s.alphas.length + 1 = (s.alphas ++ [(roundChs S w).1]).length by simp, List.drop_left]
    rw [e]
    ring

/-- **A non-final level's claim**: the guest's claim after the glue is the next level's, the
Spec's less the deficit with the level's record appended, whose batch the guest leaves to the
residuals; the next state's `α`s and glued claims. -/
theorem midClaim {logN index : ℕ} {L L' : LvAt} (hN : LvAt.NextStep logN index L L') {lv : OsLv}
    (hix : L.ix = index)
    (hfold : L.level.fold = lv.folds) (hmu : L.mu logN = lv.logCols) (hdep : lv.depth = L.dp logN)
    (hq : L.level.queries = lv.queries) (hsq : lv.squeezes = sqCount (128 / lv.depth) lv.queries)
    {recs : List OsRec} (hrecF : ∀ r ∈ recs, r.F ≤ L.s.alphas.length)
    (r0 r1 pS : E) (p : E × E × E × E × E) :
    (L.midW r0 r1 pS p).claimOut lv L.S (L.gcl recs) = L'.gcl (recs ++ [L.osRec logN]) ∧
      L'.s.alphas = L.s1.alphas ∧ L'.s.glued = L.s.glued ++ recGlued (L.osRec logN) ∧
      (L.osRec logN).F = L.s1.alphas.length := by
  have hE := midEqs hN hfold hmu hdep hq hsq r0 r1 pS (L.gcl recs) p
  obtain ⟨rw, W, hd, -, -, -, -, hok, hs', -, -⟩ := hN
  have hrw : L.rw = rw := by simp [LvAt.rw, hd]
  have hnw : L.nw = W := by simp [LvAt.nw, hd]
  have hrec : L.osRec logN = W.osRec logN index L.level L.s1 L.F L.rounds := by
    simp [LvAt.osRec, hd, hix]
  have hlam : L.lam logN = W.lam L.F (L.mu logN) (L.dp logN) L.level.queries := by simp [LvAt.lam, hd]
  have hqs : L.qs logN = W.qs L.F (L.mu logN) (L.dp logN) L.level.queries := by simp [LvAt.qs, hd]
  have hph : L.phase = W.phase := by simp [LvAt.phase, hd]
  have hs1 : L.s1 = rsSt L.level L.s L.S rw := by simp only [LvAt.s1, hrw]
  have hF : L.F = rsF L.level L.S rw := by simp only [LvAt.F, hrw]
  have hrd : L.rounds = rsRounds L.level L.s L.S rw := by simp only [LvAt.rounds, hrw]
  -- the next state
  have hs'' : L'.s = W.glued logN index L.level L.s1 L.F L.rounds := by rw [hs', hs1, hF, hrd]
  have hgl : W.glued logN index L.level L.s1 L.F L.rounds = glueLevel L.s1 (L.lam logN) (L.mu logN)
      (W.ood L.F (L.mu logN)) W.y0 (L.qs logN)
      (powers (L.lam logN) (L.qs logN).length)
      (levelBatched (L.mu logN) index L.rounds W.high (L.qs logN) (W.phase.map (·.leaf)) (L.lam logN)) := by
    rw [hlam, hqs]; rfl
  rw [hgl, glueLevel] at hs''
  have hrecF' : (L.osRec logN).F = L.s1.alphas.length := by rw [hrec]; rfl
  have hrlam : (L.osRec logN).lam = L.lam logN := by rw [hrec, hlam]; rfl
  have hrecGl : recGlued (L.osRec logN) = [⟨L.lam logN, L.s1.alphas.length,
      fun x ↦ eqEval (W.ood L.F (L.mu logN)) x⟩,
      ⟨L.lam logN * L.lam logN, L.s1.alphas.length,
        inducedWeight (L.mu logN) (L.qs logN) (powers (L.lam logN) (L.qs logN).length)⟩] := by
    rw [hrec, hlam, hqs]; rfl
  have hgam : L'.s.alphas = L.s1.alphas := by rw [hs'']
  have hglued : L'.s.glued = L.s.glued ++ recGlued (L.osRec logN) := by
    rw [hs'', hrecGl, hs1, roundsSpec_glued]
  refine ⟨?_, hgam, hglued, hrecF'⟩
  -- the claims
  obtain ⟨gs, hgs, -⟩ := roundsSpec_alphas L.level.fold L.s L.S rw
  have hs1g : L.s1.alphas = L.s.alphas ++ gs := by rw [hs1]; exact hgs
  have hcl1 : (L.midW r0 r1 pS p).cl1 lv L.S (L.gcl recs) =
      L.s1.claim + gs.prod * recsDeficit recs L.s.alphas := by
    simp only [MidW.cl1, LvAt.midW, LvAt.gcl, hrw, ← hfold]
    have hs1' : L.s1 = (roundsSpec L.level.fold L.s L.S rw).1 := hs1
    rw [roundsTr_claim, ← hs1', hs1g, List.drop_left]
  have hB := levelBatched_eq (L.mu logN) index L.rounds W.high (L.qs logN) (W.phase.map (·.leaf))
    (by have hpl := hok.plen; rw [← hrw] at hpl; rw [List.length_map, hqs]; exact hpl) (L.lam logN)
  -- the record's batch is the Spec's
  have hH : recH (L.osRec logN) = levelBatched (L.mu logN) index L.rounds W.high (L.qs logN)
      (W.phase.map (·.leaf)) (L.lam logN) := by
    rw [hB, ← Finset.sum_add_distrib, recH, hrlam]
    have hrq : (L.osRec logN).qs = L.qs logN := by rw [hrec, hqs]; rfl
    have hrh : (L.osRec logN).high = W.high := by rw [hrec]; rfl
    have hrm : (L.osRec logN).mu = L.mu logN := by rw [hrec]; rfl
    rw [hrq, hrh, hrm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < (L.qs logN).length := Finset.mem_range.mp hk
    have hrf : (L.osRec logN).folds.getD k 0 = foldRow (specLanes index ((W.phase.map (·.leaf)).getD k []))
        (K.ofBits ((L.qs logN).getD k 0)) L.rounds := by
      rw [hrec, hqs]
      exact List.getD_map_range _ (by rw [← hqs]; exact hk')
    rw [hrf, mul_add]
  have hdef : recsDeficit (recs ++ [L.osRec logN]) L'.s.alphas =
      gs.prod * recsDeficit recs L.s.alphas + L.lam logN ^ 2 * recH (L.osRec logN) := by
    rw [hgam, recsDeficit_snoc _ _ _ hrecF', hs1g, recsDeficit_append_alphas _ _ _ hrecF, hrlam]
  show _ = L'.s.claim + recsDeficit (recs ++ [L.osRec logN]) L'.s.alphas
  rw [hdef, hs'']
  rw [MidW.claimOut, hcl1, hE.lam]
  simp only [LvAt.midW, hnw]
  rw [← hH]
  have h2 : ∀ x : E, x + x = 0 := fun x ↦ CharTwo.add_self_eq_zero x
  linear_combination -(L.lam logN ^ 2) * h2 (recH (L.osRec logN))

/-! ## The final level -/

/-- What the final level's guest data and the Spec agree on. -/
structure FinEqs (logN : ℕ) (L : LvAt) (lv : OsLv) (cl : E) (M : FinWD) : Prop where
  S1 : M.S1 lv L.S cl = L.S1
  S2 : M.S2 lv L.S cl = L.qS logN
  S3 : M.S3 lv L.S cl = (L.F3 logN).state
  F3pend : (L.F3 logN).pend = []

/-- **The final level: the guest's sponges are the Spec's.** -/
theorem finEqs {logN lane index : ℕ} {L : LvAt} {w : WhirEnd} (hF : LvAt.FinStep logN lane index L w)
    {lv : OsLv} (hfold : L.level.fold = lv.folds) (hdep : lv.depth = L.dp logN)
    (hq : L.level.queries = lv.queries) (hsq : lv.squeezes = sqCount (128 / lv.depth) lv.queries)
    (r0 r1 pH cl : E) (p : E × E × E) : FinEqs logN L lv cl (L.finWD r0 r1 pH p) := by
  obtain ⟨rw, W, hd, -⟩ := hF
  have hfw : L.fw = W := by simp [LvAt.fw, hd]
  set M := L.finWD r0 r1 pH p with hM
  have hc1 : M.S1 lv L.S cl = L.S1 := by
    simp only [hM, FinWD.S1, LvAt.finWD, LvAt.S1, roundsTr_cap, hfold]
  have hF : L.F = ⟨L.S1, []⟩ := rfl
  have hqS : L.qS logN = W.qS L.F := by simp [LvAt.qS, hd]
  have hS2 : M.S2 lv L.S cl = L.qS logN := by
    rw [hqS, FinWD.S2, hc1, hF]
    simp [hM, LvAt.finWD, hfw, omState, FinW.qS]
  have hF3 : L.F3 logN = ⟨M.S3 lv L.S cl, []⟩ := by
    simp only [LvAt.F3, hd, FinW.F3, FinWD.S3, sqStateD]
    rw [← hqS, ← hS2, hsq, hdep, hq]
    exact squeezeN_mk _ _
  exact ⟨hc1, hS2, by rw [hF3], by rw [hF3]⟩

theorem tailRun_length : ∀ (pairs : List (E × E)) (S : KeccakState) (cl : E),
    (tailRun pairs S cl).1.length = pairs.length
  | [], _, _ => rfl
  | (_, _) :: rest, _, _ => by simp only [tailRun, List.length_cons, tailRun_length rest]

/-- **The final level's end**: with `tr` the guest's closing rounds from its capacity and claim
after the folds, the terminal's target, inner sum, residual and point. -/
theorem finEnd_w {logN lane index : ℕ} {L : LvAt} {w : WhirEnd} (hF : LvAt.FinStep logN lane index L w)
    {lv : OsLv} (hfold : L.level.fold = lv.folds) (hdep : lv.depth = L.dp logN)
    (hq : L.level.queries = lv.queries) (hsq : lv.squeezes = sqCount (128 / lv.depth) lv.queries)
    {recs : List OsRec} (hrecF : ∀ r ∈ recs, r.F ≤ L.s.alphas.length)
    (hglued : L.s.glued = recs.flatMap recGlued) (r0 r1 pH : E) (p : E × E × E) :
    w.target = (tailRun L.fw.pairs ((L.finWD r0 r1 pH p).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH p).cl1 lv L.S (L.gcl recs))).2.1 +
      (tailRun L.fw.pairs ((L.finWD r0 r1 pH p).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH p).cl1 lv L.S (L.gcl recs))).1.prod * recsDeficit recs L.s1.alphas ∧
    w.inner = (recs.flatMap recGlued).foldl (fun x g ↦ x + g.scalar * g.weightAt ((L.s1.alphas ++
      (tailRun L.fw.pairs ((L.finWD r0 r1 pH p).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH p).cl1 lv L.S (L.gcl recs))).1).drop g.foldStart)) 0 ∧
    w.residual = multilinearEval (L.fw.fold.take (2 ^ L.mu logN))
      (tailRun L.fw.pairs ((L.finWD r0 r1 pH p).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH p).cl1 lv L.S (L.gcl recs))).1 ∧
    w.point = rotPt L.s1.alphas
      (tailRun L.fw.pairs ((L.finWD r0 r1 pH p).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH p).cl1 lv L.S (L.gcl recs))).1 lane ∧
    (tailRun L.fw.pairs ((L.finWD r0 r1 pH p).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH p).cl1 lv L.S (L.gcl recs))).1.length = L.mu logN := by
  have hE := finEqs hF hfold hdep hq hsq r0 r1 pH (L.gcl recs) p
  obtain ⟨rw, W, hd, -, -, -, -, hok, hw⟩ := hF
  have hrw : L.rw = rw := by simp [LvAt.rw, hd]
  have hfw : L.fw = W := by simp [LvAt.fw, hd]
  rw [← hrw] at hw
  have hF3 : L.F3 logN = W.F3 L.F (L.dp logN) L.level.queries := by simp [LvAt.F3, hd]
  obtain ⟨gs, hgs, -⟩ := roundsSpec_alphas L.level.fold L.s L.S L.rw
  have hs1g : L.s1.alphas = L.s.alphas ++ gs := hgs
  have hcl1 : (L.finWD r0 r1 pH p).cl1 lv L.S (L.gcl recs) =
      L.s1.claim + recsDeficit recs L.s1.alphas := by
    simp only [FinWD.cl1, LvAt.finWD, LvAt.gcl, ← hfold]
    rw [roundsTr_claim, hs1g, List.drop_left, recsDeficit_append_alphas _ _ _ hrecF]
  rw [hE.S3, hcl1, hfw]
  obtain ⟨t1, t2, -⟩ := tailRun_add W.pairs (L.F3 logN).state L.s1.claim (recsDeficit recs L.s1.alphas)
  have hT : W.tail L.F (L.dp logN) L.level.queries L.s1.claim = tailRun W.pairs (L.F3 logN).state L.s1.claim := by
    rw [hF3]; rfl
  have hgl : L.s1.glued = recs.flatMap recGlued := by
    rw [← hglued]; exact roundsSpec_glued _ _ _ _
  have hpl := hok.plen2
  rw [← hrw] at hpl
  subst hw
  simp only [FinW.wend]
  rw [hT, t1, t2, hgl]
  refine ⟨?_, rfl, rfl, rfl, by rw [tailRun_length, hpl]⟩
  have h2 : ∀ x : E, x + x = 0 := fun x ↦ CharTwo.add_self_eq_zero x
  linear_combination -h2 ((tailRun W.pairs (L.F3 logN).state L.s1.claim).1.prod * recsDeficit recs L.s1.alphas)

theorem getD_tail (ts : List E) (j : ℕ) : ts.tail.getD j 0 = ts.getD (j + 1) 0 := by
  cases ts <;> simp

theorem getD_cons_tail (ts : List E) (j : ℕ) : (ts.getD 0 0 :: ts.tail).getD j 0 = ts.getD j 0 := by
  cases ts <;> cases j <;> simp

/-- **The closing rounds' calls**, from each round's call at the state `tailRun` reaches before
it, its sponge's pointer `sp` then the rounds' returned `ts`, and the challenges' loads. -/
theorem tailC_of {C : CallRel} {rd : K → Option E} {pT tabs : E} : ∀ (pairs : List (E × E)) (j0 : ℕ)
    (S : KeccakState) (sp cl cur : E) (ts : List E),
    (∀ j < pairs.length, C fn_idx% «opening_tail_round»
      [(sp :: ts).getD j 0, cur * gen ^ (2 * j), (tailRun (pairs.take j) S cl).2.1, tabs]
      (tailRets (tailRun (pairs.take j) S cl).2.2 (cur * gen ^ (2 * j)) (tailRun (pairs.take j) S cl).2.1
        (pairs.getD j (0, 0)) (ts.getD j 0))) →
    (∀ j < pairs.length, LoadHolds rd pT (j0 + j) ((tailRun pairs S cl).1.getD j 0)) →
    TailC C rd pT tabs j0 pairs S sp cl cur ts
  | [], _, _, _, _, _, _, _, _ => trivial
  | (c0, c2) :: rest, j0, S, sp, cl, cur, ts, hc, hl => by
    have h0 := hc 0 (by simp)
    simp only [List.take_zero, tailRun, Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero] at h0
    have l0 := hl 0 (by simp)
    simp only [tailRun_cons, List.getD_cons_zero, Nat.add_zero] at l0
    refine ⟨h0, l0, ?_⟩
    refine tailC_of rest (j0 + 1) _ (ts.getD 0 0) _ _ ts.tail (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have := hc (j + 1) (by simp; omega)
      simp only [List.take_succ_cons, tailRun_cons, List.getD_cons_succ] at this
      rw [show cur * gen ^ (2 * (j + 1)) = cur * gen ^ 2 * gen ^ (2 * j) by ring] at this
      rw [getD_cons_tail, getD_tail]
      exact this
    · have := hl (j + 1) (by simp; omega)
      simp only [tailRun_cons, List.getD_cons_succ] at this
      rw [show j0 + 1 + j = j0 + (j + 1) by ring]
      exact this

end
end LeanVM.Guest.Functions.Whir
