/-
  LeanVM.Guest.B1.Whir.CHonLvP

  A level of the honest run: the guest's sponges and samples are the Spec's.
-/

module

public import LeanVM.Guest.B1.Whir.CHonLv
import LeanVM.Guest.B1.Whir.LastRun
public import LeanVM.Guest.B1.Whir.LevelSpec
public import LeanVM.Guest.B1.Whir.Finish
public import LeanVM.Guest.B1.Whir.CTail
public import LeanVM.Guest.B1.Whir.CInvLast
public import LeanVM.Guest.Data.NameStrings
import LeanVM.ToMathlib.List
import LeanVM.Guest.B1.Whir.LevelRun
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two

/-!
# The guest's sponges are the Spec's

On a level `L : LvAt` of the honest run and the guest's data of it (`LvAt.midW`, `LvAt.finWD`),
with the level's row `lv` of the tables matching the Spec's level, from the state `L.S` entering
it: the state after the folds (`S1`), the query grind's permutation (`S2` = `qS`), the state after
the squeezes (`S3` = `F3`), `λ` and its squeeze's permutation, the out-of-domain point
(`MidEqs`); the samples and the squeezes' states (`lvAt_words`); a non-final level's claim, the
next level's less the deficit (`midClaim`); the final level's sponges (`FinEqs`), its terminal
(`finEnd_w`) and the rounds' calls (`tailC_of`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Core.Value

@[expose] public section

/-- **The rounds' challenges and state do not depend on the claim.** -/
theorem tailRun_claim (pairs : List (E × E)) (S : KeccakState) (a b : E) :
    (tailRun pairs S b).1 = (tailRun pairs S a).1 ∧ (tailRun pairs S b).2.2 = (tailRun pairs S a).2.2 := by
  obtain ⟨-, h2, h3⟩ := tailRun_add pairs S a (a + b)
  have e : a + (a + b) = b := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [e] at h2 h3
  exact ⟨h2, h3⟩

/-- The query nonce's permutation after the OOD point's squeezes, from a state. -/
theorem oodQ_eq (S : KeccakState) (x0 x1 : E) {mu : ℕ} (hmu : 1 ≤ mu) (y0 nn : E) :
    oodQ ⟨S, []⟩ x0 x1 mu y0 nn = commitS3 (oodPt ⟨S, []⟩ x0 x1 mu).2.state y0 nn := by
  obtain ⟨m, rfl⟩ : ∃ m, mu = m + 1 := ⟨mu - 1, by omega⟩
  have hp : (oodPt ⟨S, []⟩ x0 x1 (m + 1)).2.pend = [] := by
    simp only [oodPt]; rw [squeezeN_snoc]; rfl
  rw [oodQ, fs_of_pend hp]
  rfl

/-- What a non-final level's guest data and the Spec agree on. -/
structure MidEqs (logN : ℕ) (L L' : LvAt) (lv : OsLv) (cl : E) (M : MidW) : Prop where
  S1 : M.S1 L.S cl = L.S1
  S2 : M.S2 lv L.S cl = L.qS logN
  S3 : M.S3 lv L.S cl = (L.F3 logN).state
  F3pend : (L.F3 logN).pend = []
  SL : M.SL lv L.S cl = (L.F3 logN).perm
  lam : M.lam lv L.S cl = L.lam logN
  S' : L'.S = M.SL lv L.S cl
  z0 : (oodPt ⟨L.S1, []⟩ M.x0 M.x1 lv.logCols).1 = (L.osRec logN).z0

/-- **A non-final level: the guest's sponges are the Spec's.** -/
theorem midEqs {logN index : ℕ} {L L' : LvAt} (hN : LvAt.NextStep logN index L L') {lv : OsLv}
    (hmu : L.mu logN = lv.logCols) (hlc : 1 ≤ lv.logCols) (hdep : lv.depth = L.dp logN)
    (hq : L.level.queries = lv.queries) (hsq : lv.squeezes = sqCount (192 / lv.depth) lv.queries)
    (r0 r1 cl : E) (P : MidW) : MidEqs logN L L' lv cl (L.midW r0 r1 P) := by
  obtain ⟨pairs, W, hd, -, -, -, -, -, hS', -⟩ := hN
  have hnw : L.nw = W := by simp [LvAt.nw, hd]
  set M := L.midW r0 r1 P with hM
  have hc1 : M.S1 L.S cl = L.S1 := (tailRun_claim L.pairs L.S L.s.claim cl).2
  have hF : L.F = ⟨L.S1, []⟩ := rfl
  have hx0 : M.x0 = W.x0 := by simp [hM, LvAt.midW, hnw]
  have hx1 : M.x1 = W.x1 := by simp [hM, LvAt.midW, hnw]
  have hS2 : M.S2 lv L.S cl = L.qS logN := by
    simp only [MidW.S2, MidW.S2s, hc1, LvAt.qS, hd, NextW.qS, hF, hmu, oodQ_eq _ _ _ hlc]
    simp [hM, LvAt.midW, hnw]
  have hqS : L.qS logN = W.qS L.F (L.mu logN) := by simp [LvAt.qS, hd]
  have hF3 : L.F3 logN = ⟨M.S3 lv L.S cl, []⟩ := by
    simp only [LvAt.F3, hd, NextW.F3, MidW.S3, sqStateD]
    rw [← hqS, ← hS2, hsq, hdep, hq]
    exact squeezeN_mk _ _
  have hSL : M.SL lv L.S cl = (L.F3 logN).perm := by
    rw [hF3]; rfl
  have hF3' : L.F3 logN = W.F3 L.F (L.mu logN) (L.dp logN) L.level.queries := by simp [LvAt.F3, hd]
  have hrec : L.osRec logN = W.osRec logN L.ix L.level L.s1 L.F L.alphas := by simp [LvAt.osRec, hd]
  refine ⟨hc1, hS2, by rw [hF3], by rw [hF3], hSL, ?_, ?_, ?_⟩
  · simp only [MidW.lam, LvAt.lam, hd, NextW.lam]
    rw [hSL, hF3']
    rfl
  · rw [hS', hSL, hF3']
    simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.pairs, hd]
    rfl
  · rw [hrec, hx0, hx1, ← hmu]
    rfl

/-- **A level's samples and the squeezes' states**: sample `0` is the query grind's challenge,
sample `j ≥ 1` the next squeeze from `sqS j`; `sqS 1` is the grind's permutation and
`sqS squeezes` the state after the positions' squeezes. -/
theorem lvAt_words (L : LvAt) (logN : ℕ) {lv : OsLv} (hdep : lv.depth = L.dp logN)
    (hq : L.level.queries = lv.queries) (hsq : lv.squeezes = sqCount (192 / lv.depth) lv.queries) :
    L.word logN 0 = challengeOf (L.qS logN) ∧
      (∀ j, 1 ≤ j → (⟨L.sqS logN j, []⟩ : Fs).squeeze.1 = L.word logN j) ∧
      L.sqS logN 1 = L.qS logN ∧ L.sqS logN lv.squeezes = (L.F3 logN).state := by
  refine ⟨rfl, fun j hj ↦ ?_, rfl, ?_⟩
  · simp only [LvAt.word, LvAt.sqS, sqSample, show j ≠ 0 by omega, ↓reduceIte, sqStateD]
    rw [← squeezeN_mk]
  · simp only [LvAt.sqS, sqStateD, LvAt.F3]
    rcases hd : L.d with ⟨_, W⟩ | ⟨_, W⟩
    · simp only [NextW.F3, LvAt.qS, hd, hsq, hdep, hq]
    · simp only [FinW.F3, LvAt.qS, hd, hsq, hdep, hq]

/-! ## The claims -/

/-- **A non-final level's claim**: the guest's claim after the glue is the next level's, the
Spec's less the deficit with the level's record appended, whose batch the guest leaves to the
residuals; the next state's `α`s and glued claims. -/
theorem midClaim {logN index : ℕ} {L L' : LvAt} (hN : LvAt.NextStep logN index L L') {lv : OsLv}
    (hix : L.ix = index) (hmu : L.mu logN = lv.logCols) (hlc : 1 ≤ lv.logCols)
    (hdep : lv.depth = L.dp logN)
    (hq : L.level.queries = lv.queries) (hsq : lv.squeezes = sqCount (192 / lv.depth) lv.queries)
    {recs : List OsRec} (hrecF : ∀ r ∈ recs, r.F ≤ L.s.alphas.length) (r0 r1 : E) (P : MidW) :
    (L.midW r0 r1 P).claimOut lv L.S (L.gcl recs) = L'.gcl (recs ++ [L.osRec logN]) ∧
      L'.s.alphas = L.s1.alphas ∧ L'.s.glued = L.s.glued ++ recGlued (L.osRec logN) ∧
      (L.osRec logN).F = L.s1.alphas.length := by
  have hE := midEqs hN hmu hlc hdep hq hsq r0 r1 (L.gcl recs) P
  obtain ⟨pairs, W, hd, -, -, -, hok, hs', -, -⟩ := hN
  have hpr : L.pairs = pairs := by simp [LvAt.pairs, hd]
  have hnw : L.nw = W := by simp [LvAt.nw, hd]
  have hrec : L.osRec logN = W.osRec logN index L.level L.s1 L.F L.alphas := by
    simp [LvAt.osRec, hd, hix]
  have hlam : L.lam logN = W.lam L.F (L.mu logN) (L.dp logN) L.level.queries := by simp [LvAt.lam, hd]
  have hqs : L.qs logN = W.qs L.F (L.mu logN) (L.dp logN) L.level.queries := by simp [LvAt.qs, hd]
  -- the next state
  have hs'' : L'.s = W.glued logN index L.level L.s1 L.F L.alphas := by
    rw [hs']; simp only [LvAt.s1, LvAt.F, LvAt.alphas, hpr]
  have hgl : W.glued logN index L.level L.s1 L.F L.alphas = glueLevel L.s1 (L.lam logN) (L.mu logN)
      (W.ood L.F (L.mu logN)) W.y0 (L.qs logN)
      (powers (L.lam logN) (L.qs logN).length)
      (levelBatched index L.level.fold L.alphas (W.phase.map (·.leaf)) (L.lam logN) (L.qs logN).length) := by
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
    rw [hs'', hrecGl]
  refine ⟨?_, hgam, hglued, hrecF'⟩
  -- the claims
  set gs := (tailRun L.pairs L.S L.s.claim).1 with hgs
  have hs1g : L.s1.alphas = L.s.alphas ++ gs := rfl
  have hcl1 : (L.midW r0 r1 P).cl1 L.S (L.gcl recs) = L.s1.claim + gs.prod * recsDeficit recs L.s.alphas := by
    show (tailRun L.pairs L.S (L.s.claim + recsDeficit recs L.s.alphas)).2.1 = _
    rw [(tailRun_add L.pairs L.S L.s.claim _).1]
  have hpl := hok.plen
  rw [← hpr] at hpl
  have hB := levelBatched_eq index L.level.fold L.alphas (W.phase.map (·.leaf)) (L.lam logN) (L.qs logN).length
    (by rw [List.length_map, hqs]; exact hpl)
  -- the record's batch is the Spec's
  have hH : recH (L.osRec logN) = levelBatched index L.level.fold L.alphas (W.phase.map (·.leaf)) (L.lam logN)
      (L.qs logN).length := by
    rw [hB, recH, hrlam]
    have hrq : (L.osRec logN).qs = L.qs logN := by rw [hrec, hqs]; rfl
    rw [hrq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < (L.qs logN).length := Finset.mem_range.mp hk
    have hrf : (L.osRec logN).folds.getD k 0 =
        foldRow (lanesOf index L.level.fold ((W.phase.map (·.leaf)).getD k [])) L.alphas := by
      rw [hqs] at hk'
      rw [hrec]
      exact List.getD_map_range _ hk'
    rw [hrf]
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
  S1 : M.S1 L.S cl = L.S1
  S2 : M.S2 L.S cl = L.qS logN
  S3 : M.S3 lv L.S cl = (L.F3 logN).state
  F3pend : (L.F3 logN).pend = []

/-- **The final level: the guest's sponges are the Spec's.** -/
theorem finEqs {logN lane index : ℕ} {L : LvAt} {w : WhirEnd} (hF : LvAt.FinStep logN lane index L w)
    {lv : OsLv} (hdep : lv.depth = L.dp logN)
    (hq : L.level.queries = lv.queries) (hsq : lv.squeezes = sqCount (192 / lv.depth) lv.queries)
    (r0 r1 pH cl : E) (P : FinWD) : FinEqs logN L lv cl (L.finWD r0 r1 pH P) := by
  obtain ⟨pairs, W, hd, -⟩ := hF
  have hfw : L.fw = W := by simp [LvAt.fw, hd]
  set M := L.finWD r0 r1 pH P with hM
  have hc1 : M.S1 L.S cl = L.S1 := (tailRun_claim L.pairs L.S L.s.claim cl).2
  have hF : L.F = ⟨L.S1, []⟩ := rfl
  have hqS : L.qS logN = W.qS L.F := by simp [LvAt.qS, hd]
  have hS2 : M.S2 L.S cl = L.qS logN := by
    rw [hqS, FinWD.S2, hc1, hF]
    simp [hM, LvAt.finWD, hfw, FinW.qS]
  have hF3 : L.F3 logN = ⟨M.S3 lv L.S cl, []⟩ := by
    simp only [LvAt.F3, hd, FinW.F3, FinWD.S3, sqStateD]
    rw [← hqS, ← hS2, hsq, hdep, hq]
    exact squeezeN_mk _ _
  exact ⟨hc1, hS2, by rw [hF3], by rw [hF3]⟩

/-- **The final level's end**: with the guest's closing rounds from its state and claim after the
folds, the terminal's target, inner sum, residual and point. -/
theorem finEnd_w {logN lane index : ℕ} {L : LvAt} {w : WhirEnd} (hF : LvAt.FinStep logN lane index L w)
    {lv : OsLv} (hdep : lv.depth = L.dp logN)
    (hq : L.level.queries = lv.queries) (hsq : lv.squeezes = sqCount (192 / lv.depth) lv.queries)
    {recs : List OsRec} (hrecF : ∀ r ∈ recs, r.F ≤ L.s.alphas.length)
    (hglued : L.s.glued = recs.flatMap recGlued) (r0 r1 pH : E) (P : FinWD) :
    w.target = (tailRun L.fw.pairs ((L.finWD r0 r1 pH P).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH P).cl1 L.S (L.gcl recs))).2.1 +
      (tailRun L.fw.pairs ((L.finWD r0 r1 pH P).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH P).cl1 L.S (L.gcl recs))).1.prod * recsDeficit recs L.s1.alphas ∧
    w.inner = (recs.flatMap recGlued).foldl (fun x g ↦ x + g.scalar * g.weightAt ((L.s1.alphas ++
      (tailRun L.fw.pairs ((L.finWD r0 r1 pH P).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH P).cl1 L.S (L.gcl recs))).1).drop g.foldStart)) 0 ∧
    w.residual = multilinearEval L.fw.poly
      (tailRun L.fw.pairs ((L.finWD r0 r1 pH P).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH P).cl1 L.S (L.gcl recs))).1 ∧
    w.point = rotPt L.s1.alphas
      (tailRun L.fw.pairs ((L.finWD r0 r1 pH P).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH P).cl1 L.S (L.gcl recs))).1 lane ∧
    (tailRun L.fw.pairs ((L.finWD r0 r1 pH P).S3 lv L.S (L.gcl recs))
        ((L.finWD r0 r1 pH P).cl1 L.S (L.gcl recs))).1.length = L.mu logN := by
  have hE := finEqs hF hdep hq hsq r0 r1 pH (L.gcl recs) P
  obtain ⟨pairs, W, hd, -, -, -, hok, hw⟩ := hF
  have hpr : L.pairs = pairs := by simp [LvAt.pairs, hd]
  have hfw : L.fw = W := by simp [LvAt.fw, hd]
  have hF3 : L.F3 logN = W.F3 L.F (L.dp logN) L.level.queries := by simp [LvAt.F3, hd]
  have hs1g : L.s1.alphas = L.s.alphas ++ (tailRun L.pairs L.S L.s.claim).1 := rfl
  have hcl1 : (L.finWD r0 r1 pH P).cl1 L.S (L.gcl recs) = L.s1.claim + recsDeficit recs L.s1.alphas := by
    show (tailRun L.pairs L.S (L.s.claim + recsDeficit recs L.s.alphas)).2.1 = _
    rw [(tailRun_add L.pairs L.S L.s.claim _).1, hs1g, recsDeficit_append_alphas _ _ _ hrecF]
  rw [hE.S3, hcl1, hfw]
  obtain ⟨t1, t2, -⟩ := tailRun_add W.pairs (L.F3 logN).state L.s1.claim (recsDeficit recs L.s1.alphas)
  have hT : W.tail L.F (L.dp logN) L.level.queries L.s1.claim = tailRun W.pairs (L.F3 logN).state L.s1.claim := by
    rw [hF3]; rfl
  have hgl : L.s1.glued = recs.flatMap recGlued := hglued
  have hpl := hok.plen2
  rw [← hpr] at hw hpl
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
theorem tailC_of {C : CallRel} {rd : K → Option E} {pT : E} : ∀ (pairs : List (E × E)) (j0 : ℕ)
    (S : KeccakState) (sp cl cur : E) (ts : List E),
    (∀ j < pairs.length, C fn_idx% «plain_round»
      [(sp :: ts).getD j 0, cur * gen ^ (2 * j), (tailRun (pairs.take j) S cl).2.1]
      (tailRets (tailRun (pairs.take j) S cl).2.2 (cur * gen ^ (2 * j)) (tailRun (pairs.take j) S cl).2.1
        (pairs.getD j (0, 0)) (ts.getD j 0))) →
    (∀ j < pairs.length, LoadHolds rd pT (j0 + j) ((tailRun pairs S cl).1.getD j 0)) →
    TailC C rd pT j0 pairs S sp cl cur ts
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
end LeanVM.Guest.B1.Whir
