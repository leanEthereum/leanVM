/-
  LeanVM.Guest.B1.LeanPcs.LevelRun

  The Spec's run of a leanPCS level before the final one, from the words, the passing nonces and
  the openings a guest names.
-/

module

public import LeanVM.Guest.B1.LeanPcs.RunW
public import LeanVM.Guest.B1.LeanPcs.FoldRun
public import LeanVM.Guest.B1.Whir.LevelSpec
public import LeanVM.Guest.B1.Whir.Squeezes
import LeanVM.Guest.B1.Common.Run
import LeanVM.Protocol.Compile.Prog
import Mathlib.Tactic.Ring

/-!
# A level's run

* `foldRun_claim`: a run of the fold rounds from another claim draws the same challenges and
  leaves the same state, and its final claim moves by the difference times the challenges. So the
  Spec's rounds, from the Spec's claim, run on the words the guest's rounds read.
* `levelStep_eq`: a level is its fold rounds, then the rest of leanVM's level (`Whir.levelNext`).
* **`levelStep_runs`**: from a run of the fold rounds, the next root's two scalars `x0, x1`, the
  out-of-domain value `y0` and the query nonce `nn`, the query grind passing, the positions sampled
  from its challenge, `λ` the next squeeze and one phase of openings the tree's check accepts at the
  positions, `levelStep` runs and returns the glued state.
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes VerifierProgram Sponge dsObserve challengeOf)
open LeanVM.Guest.B1.Whir (levelNext levelBatched specLanes oodPt oodQ sqPositions sqSample sqCount
  sampleQueries_runG)
open _root_.LeanPcs

/-! ## The fold rounds from another claim -/

/-- **A run of the fold rounds from another claim**: the same challenges and state, the final claim
moved by the difference of the claims times the challenges. -/
theorem foldRun_claim {bits : ℕ} :
    ∀ {rounds : List (E × E × E)} {S : KeccakState} {claim : E} {out : List E × E × KeccakState},
      foldRun bits rounds S claim = some out → ∀ c0 : E,
        foldRun bits rounds S c0 = some (out.1, out.2.1 + (c0 - claim) * out.1.prod, out.2.2)
  | [], _, _, _, h, c0 => by
    obtain rfl := Option.some.inj h
    simp only [foldRun, List.prod_nil, mul_one]
    rw [add_sub_cancel]
  | r :: rest, S, claim, _, h, c0 => by
    obtain ⟨c, S', t, hstep, ht, rfl⟩ := foldRun_cons_eq_some h
    have ih := foldRun_claim ht (r.1 + c * (c0 + (1 + c) * r.2.1))
    rw [foldRun_cons hstep ih]
    simp only [List.prod_cons]
    refine congrArg some (Prod.ext rfl (Prod.ext ?_ rfl))
    show t.2.1 + _ = t.2.1 + _
    ring

/-! ## A level, split -/

/-- **A level before the final one is its fold rounds, then the rest of leanVM's level.** -/
theorem levelStep_eq (logN index : ℕ) (level : Level) (next : Whir.Level) (s : WhirState) :
    levelStep logN index level next s =
      (foldRounds level.foldGrindingBits level.whir.fold s.claim).bind fun r ↦
        levelNext logN index level.whir next { s with claim := r.2, alphas := s.alphas ++ r.1 }
          r.1 := by
  simp only [levelStep, levelNext, levelBatched, specLanes, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq]

/-- **The rest of leanVM's level runs in leanPCS's tree** (`Whir.levelNext`): the words `x0, x1`
(the next root's two scalars, the last word of the second zero), the out-of-domain value `y0` and
the query nonce `nn`; the out-of-domain point the root's squeezes (`oodPt`); the query grind
passing; the positions sampled from its challenge and `λ` the next squeeze; one phase of openings
the tree's check accepts at the positions against commitment `index`. It returns the glued
state. -/
theorem levelNext_runs (logN index : ℕ) (level next : Whir.Level) (s : WhirState) (alphas : List E)
    (F : Fs) (R : List (Digest320 × ℕ × ℕ × ℕ)) {root : Digest320} {height width row : ℕ}
    (hi : R[index]? = some (root, height, width, row)) (x0 x1 y0 nn : E) (hx1 : x1.c2 = 0)
    (hP : 1 ≤ 192 / (logN - s.alphas.length + level.logInvRate)) (hQ : 0 < level.queries)
    (hok : ((oodPt F x0 x1 (logN - s.alphas.length)).2.absorb y0 dsObserve).GrindOk
      Whir.queryGrindingBits nn) (qs : List ℕ)
    (hqs : qs = sqPositions (logN - s.alphas.length + level.logInvRate)
      (sqSample (challengeOf (oodQ F x0 x1 (logN - s.alphas.length) y0 nn))
        (oodQ F x0 x1 (logN - s.alphas.length) y0 nn)) level.queries) (F3 : Fs)
    (hF3 : F3 = ((⟨oodQ F x0 x1 (logN - s.alphas.length) y0 nn, []⟩ : Fs).squeezeN
        (sqCount (192 / (logN - s.alphas.length + level.logInvRate)) level.queries - 1)).2)
    (phase : List LeanPcs.Opening)
    (hopen : LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row qs phase =
      some (phase.map (·.leaf))) :
    RunsWith (levelNext logN index level next s alphas) F [x0, x1, y0, nn] [phase] R
      (glueLevel s F3.squeeze.1 (logN - s.alphas.length) (oodPt F x0 x1 (logN - s.alphas.length)).1
        y0 qs (powers F3.squeeze.1 qs.length)
        (levelBatched index alphas (phase.map (·.leaf)) F3.squeeze.1 qs.length))
      F3.squeeze.2
      (R ++ [(rootOfScalars (x0, x1),
        (levelHeight (logN - s.alphas.length) next, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold))]) := by
  set mu := logN - s.alphas.length with hmud
  set R' := R ++ [(rootOfScalars (x0, x1),
    (levelHeight mu next, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold))] with hR'
  have hi' : R'[index]? = some (root, height, width, row) := by
    rw [hR', List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi
  have h1 : RunsW F.Carries (VerifierProgram.readCommitment (levelHeight mu next)
      (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)) [x0, x1] [] R ()
      (F.absorbAll [x0, x1] dsObserve).Carries R' :=
    runsW_commit F x0 x1 hx1 (levelHeight mu next) (3 * 2 ^ next.fold) (3 * 2 ^ next.fold) R
  have h2 := (runsTo_sampleN mu (F.absorbAll [x0, x1] dsObserve)).toW
    (spongeOnly_sampleChallenges mu) R'
  set G := (oodPt F x0 x1 mu).2 with hG
  have h3 := (runsTo_readE G y0).toW spongeOnly_readScalar R'
  have hb1 : Whir.queryGrindingBits ≠ 0 := by decide
  have h4 := (runsToG_grind hb1 (G.absorb y0 dsObserve) nn hok).toW
    (spongeOnly_grindProofOfWork _) R'
  set S := oodQ F x0 x1 mu y0 nn with hS
  have hSe : (G.absorb y0 dsObserve).nonceState nn = S := rfl
  rw [hSe] at h4
  have h5 : RunsW (Fs.CarriesGround S (challengeOf S))
      (sampleQueries (mu + level.logInvRate) level.queries) [] [] R' qs F3.Carries R' := by
    rw [hqs, hF3]
    exact (sampleQueries_runG (mu + level.logInvRate) level.queries hP hQ S (challengeOf S)).toW
      (spongeOnly_sampleQueries _ _) R'
  have h6 := (runsTo_sampleE F3).toW spongeOnly_sampleChallenge R'
  have h7 := runsW_query F3.squeeze.2.Carries R' hi' qs phase hopen
  have h8 := runsW_ret (glueLevel s F3.squeeze.1 mu (oodPt F x0 x1 mu).1 y0 qs
    (powers F3.squeeze.1 qs.length)
    (levelBatched index alphas (phase.map (·.leaf)) F3.squeeze.1 qs.length)) F3.squeeze.2.Carries R'
  refine RunsW.toWith (RunsW.of_eq (h1.bind (h2.bind (h3.bind (h4.bind (h5.bind (h6.bind
    (h7.bind h8))))))) ?_ ?_ rfl rfl rfl)
  · simp
  · simp

/-- **A level before the final one runs**, from the sponge state `S` and any Spec state `ws`: on a
run of the fold rounds from the claim `claim` on the rounds' words (`foldRun`), and the rest of
the level as `levelNext_runs` takes it from the state the rounds leave. The Spec's claim after the
folds is the run's less the difference of the claims times the fold challenges. -/
theorem levelStep_runs (logN index : ℕ) (level : Level) (next : Whir.Level) (ws : WhirState)
    {rounds : List (E × E × E)} (hrounds : rounds.length = level.whir.fold) {S S' : KeccakState}
    {claim claim' : E} {as : List E}
    (hfold : foldRun level.foldGrindingBits rounds S claim = some (as, claim', S'))
    (R : List (Digest320 × ℕ × ℕ × ℕ)) {root : Digest320} {height width row : ℕ}
    (hi : R[index]? = some (root, height, width, row)) (x0 x1 y0 nn : E) (hx1 : x1.c2 = 0) {mu : ℕ}
    (hmu : mu = logN - (ws.alphas ++ as).length) (hP : 1 ≤ 192 / (mu + level.whir.logInvRate))
    (hQ : 0 < level.whir.queries)
    (hok : ((oodPt ⟨S', []⟩ x0 x1 mu).2.absorb y0 dsObserve).GrindOk Whir.queryGrindingBits nn)
    (qs : List ℕ)
    (hqs : qs = sqPositions (mu + level.whir.logInvRate)
      (sqSample (challengeOf (oodQ ⟨S', []⟩ x0 x1 mu y0 nn)) (oodQ ⟨S', []⟩ x0 x1 mu y0 nn))
      level.whir.queries) (F3 : Fs)
    (hF3 : F3 = ((⟨oodQ ⟨S', []⟩ x0 x1 mu y0 nn, []⟩ : Fs).squeezeN
        (sqCount (192 / (mu + level.whir.logInvRate)) level.whir.queries - 1)).2)
    (phase : List LeanPcs.Opening)
    (hopen : LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row qs phase =
      some (phase.map (·.leaf))) :
    RunsWith (levelStep logN index level next ws) ⟨S, []⟩
      (foldWords level.foldGrindingBits rounds ++ [x0, x1, y0, nn]) [phase] R
      (glueLevel { ws with claim := claim' + (ws.claim - claim) * as.prod,
                           alphas := ws.alphas ++ as }
        F3.squeeze.1 mu (oodPt ⟨S', []⟩ x0 x1 mu).1 y0 qs (powers F3.squeeze.1 qs.length)
        (levelBatched index as (phase.map (·.leaf)) F3.squeeze.1 qs.length))
      F3.squeeze.2
      (R ++ [(rootOfScalars (x0, x1),
          (levelHeight mu next, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold))]) := by
  subst hmu
  have hf := foldRounds_runsTo (foldRun_claim hfold ws.claim) R
  rw [hrounds] at hf
  rw [levelStep_eq]
  have hn := levelNext_runs logN index level.whir next
    { ws with claim := claim' + (ws.claim - claim) * as.prod, alphas := ws.alphas ++ as } as
    ⟨S', []⟩ R hi x0 x1 y0 nn hx1 hP hQ hok qs hqs F3 hF3 phase hopen
  exact RunsW.toWith (RunsW.of_eq (RunsWith.bind hf hn).toW rfl (by simp) rfl rfl rfl)

end LeanVM.Guest.B1.LeanPcs

end
