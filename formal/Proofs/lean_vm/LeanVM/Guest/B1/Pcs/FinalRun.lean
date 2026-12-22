/-
  LeanVM.Guest.B1.Pcs.FinalRun

  The Spec's run of leanPCS's final level, from the words, the passing nonce, the openings and the
  closing rounds a guest names.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelRun
import LeanVM.Guest.B1.Whir.LastRun
import LeanVM.Guest.B1.Common.Run
import LeanVM.Protocol.Compile.Prog
import Mathlib.Tactic.Ring

/-!
# The final level's run

* `finalStep_eq`: the final level is its fold rounds, then the stock final level's rest
  (`Whir.levelLast`), and the fold challenges kept beside what it returns.
* `levelLast_runs`: the stock rest runs in leanPCS's tree: the final polynomial `fold` read, the
  query nonce read and its grind passing, the positions sampled from its challenge, one phase of
  openings the tree's check accepts at the positions, each row's fold the polynomial's novel
  evaluation at its position, and a run of the closing rounds (`foldRun 0`).
* **`finalStep_runs`**: with a run of the fold rounds before it, `finalStep` runs from any Spec
  state. Both runs of rounds are affine in the claim (`foldRun_claim`), so the Spec's target is the
  closing run's claim plus the difference of the claims the level started from times every
  challenge.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes VerifierProgram Sponge dsObserve challengeOf)
open LeanVM.Guest.B1.Whir (levelLast specLanes WhirEnd sqPositions sqSample sqCount
  sampleQueries_runG squeezeN_mk)
open LeanPcs

/-- A passing `require` runs and reads nothing. -/
theorem runsW_require {c : Prop} [Decidable c] (hc : c) (P : Sponge → Prop)
    (roots : List (Digest320 × ℕ × ℕ × ℕ)) :
    RunsW P (VerifierProgram.require c) [] [] roots () P roots := by
  have h := runsW_ret () P roots
  simpa [VerifierProgram.require, hc, VerifierProgram.pure_eq] using h

/-! ## The final level, split -/

/-- **The final level is its fold rounds, then the stock final level's rest**, with the fold
challenges beside what the rest returns. -/
theorem finalStep_eq (logN laneFolds index : ℕ) (level : Level) (s : WhirState) :
    finalStep logN laneFolds index level s =
      (foldRounds level.foldGrindingBits level.whir.fold s.claim).bind fun r ↦
        (levelLast logN laneFolds index level.whir
          { s with claim := r.2, alphas := s.alphas ++ r.1 } r.1).bind fun e ↦
          .ret { toWhirEnd := e, alphas := s.alphas ++ r.1 } := by
  obtain ⟨lv, bits⟩ := level
  rw [finalStep, whirLevelsOpen]
  simp only [levelLast, specLanes, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  rfl

/-- **The stock final level's rest runs in leanPCS's tree** (`Whir.levelLast`): the final
polynomial `fold` and the query nonce `nn` read, the query grind passing, the positions sampled
from its challenge, one phase of openings the tree's check accepts at the positions against
commitment `index`, each row's fold the polynomial's novel evaluation at its position, then the
closing rounds' words, a run of them from the state after the positions' squeezes. -/
theorem levelLast_runs (logN laneFolds index : ℕ) (level : Whir.Level) (s : WhirState)
    (alphas : List E) (F : Fs) (R : List (Digest320 × ℕ × ℕ × ℕ)) {root : Digest320}
    {height width row : ℕ} (hi : R[index]? = some (root, height, width, row))
    (fold : List E) (hfl : fold.length = 2 ^ (logN - s.alphas.length)) (nn : E)
    (hP : 1 ≤ 192 / (logN - s.alphas.length + level.logInvRate)) (hQ : 0 < level.queries)
    (hok : (F.absorbAll fold dsObserve).GrindOk Whir.queryGrindingBits nn)
    (qs : List ℕ) (hqs : qs = sqPositions (logN - s.alphas.length + level.logInvRate)
      (sqSample (challengeOf ((F.absorbAll fold dsObserve).nonceState nn))
        ((F.absorbAll fold dsObserve).nonceState nn)) level.queries)
    (F3 : Fs) (hF3 : F3 = ((⟨(F.absorbAll fold dsObserve).nonceState nn, []⟩ : Fs).squeezeN
        (sqCount (192 / (logN - s.alphas.length + level.logInvRate)) level.queries - 1)).2)
    (phase : List LeanPcs.Opening) (hlen : phase.length = qs.length)
    (hopen : LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row qs phase =
      some (phase.map (·.leaf)))
    (hreq : ∀ k (_ : k < qs.length) (ho : k < phase.length),
      foldRow (specLanes index phase[k].leaf) alphas =
        novelEval fold (subspaceAt (logN - s.alphas.length) (K.ofBits qs[k])))
    {crounds : List (E × E × E)} (hcl : crounds.length = logN - s.alphas.length)
    {tail : List E} {claim' : E} {S' : KeccakState}
    (hclose : foldRun 0 crounds F3.state s.claim = some (tail, claim', S')) :
    RunsWith (levelLast logN laneFolds index level s alphas) F
      (fold ++ [nn] ++ foldWords 0 crounds) [phase] R
      ⟨(s.alphas ++ tail).drop laneFolds ++ (s.alphas ++ tail).take laneFolds,
        gluedWeight s.glued (s.alphas ++ tail), multilinearEval fold tail, claim'⟩
      ⟨S', []⟩ R := by
  set mu := logN - s.alphas.length with hmu
  have h1 := (runsTo_readN F fold).toW (spongeOnly_readScalars _) R
  rw [hfl] at h1
  have hb1 : Whir.queryGrindingBits ≠ 0 := by decide
  have h2 := (runsToG_grind hb1 _ nn hok).toW (spongeOnly_grindProofOfWork _) R
  set S := (F.absorbAll fold dsObserve).nonceState nn with hS
  have h3 : RunsW (Fs.CarriesGround S (challengeOf S))
      (sampleQueries (mu + level.logInvRate) level.queries) [] [] R qs F3.Carries R := by
    rw [hqs, hF3]
    exact (sampleQueries_runG (mu + level.logInvRate) level.queries hP hQ S (challengeOf S)).toW
      (spongeOnly_sampleQueries _ _) R
  have h4 := runsW_query F3.Carries R hi qs phase hopen
  have hreq' : ((List.zip qs (phase.map (·.leaf))).all fun (p : ℕ × List K) ↦
      decide (foldRow ((fun row ↦ if index = 0 then row.reverse.map ofK else extRow row) p.2)
        alphas = novelEval fold (subspaceAt mu (K.ofBits p.1)))) = true := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, List.length_map, hlen, min_self] at hk
    simp only [List.getElem_zip, List.getElem_map, decide_eq_true_eq]
    exact hreq k hk (by omega)
  have h5 := runsW_require hreq' F3.Carries R
  have hF3' : F3 = ⟨F3.state, []⟩ := by rw [hF3]; exact squeezeN_mk _ _
  have h6 : RunsW F3.Carries (sumcheck s.claim 3 (List.replicate mu none)) (foldWords 0 crounds)
      [] R (tail, claim') (⟨S', []⟩ : Fs).Carries R := by
    have h := (closing_runsTo hclose R).toW
    rwa [← hF3', hcl] at h
  have h7 := runsW_ret (⟨(s.alphas ++ tail).drop laneFolds ++ (s.alphas ++ tail).take laneFolds,
      gluedWeight s.glued (s.alphas ++ tail), multilinearEval fold tail, claim'⟩ : WhirEnd)
    (⟨S', []⟩ : Fs).Carries R
  unfold levelLast
  refine RunsW.toWith (RunsW.of_eq (h1.bind (h2.bind (h3.bind (h4.bind (h5.bind (h6.bind h7))))))
    ?_ ?_ rfl rfl rfl)
  · simp
  · simp

/-- **The final level runs**, from the sponge state `S` and any Spec state `ws`: on a run of the
fold rounds from the claim `claim` on the rounds' words, the rest of the level as `levelLast_runs`
takes it from the state the rounds leave, and a run of the closing rounds from the claim the fold
rounds left. The end's target is the closing run's claim plus the difference of the claims the
level started from times every challenge of the level. -/
theorem finalStep_runs (logN laneFolds index : ℕ) (level : Level) (ws : WhirState)
    {rounds : List (E × E × E)} (hrounds : rounds.length = level.whir.fold) {S S1 : KeccakState}
    {claim claim1 : E} {as : List E}
    (hfold : foldRun level.foldGrindingBits rounds S claim = some (as, claim1, S1))
    (R : List (Digest320 × ℕ × ℕ × ℕ)) {root : Digest320} {height width row : ℕ}
    (hi : R[index]? = some (root, height, width, row))
    {mu : ℕ} (hmu : mu = logN - (ws.alphas ++ as).length)
    (fold : List E) (hfl : fold.length = 2 ^ mu) (nn : E)
    (hP : 1 ≤ 192 / (mu + level.whir.logInvRate)) (hQ : 0 < level.whir.queries)
    (hok : ((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).GrindOk Whir.queryGrindingBits nn)
    (qs : List ℕ) (hqs : qs = sqPositions (mu + level.whir.logInvRate)
      (sqSample (challengeOf (((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn))
        (((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn)) level.whir.queries)
    (F3 : Fs) (hF3 : F3 = ((⟨((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn, []⟩ :
        Fs).squeezeN (sqCount (192 / (mu + level.whir.logInvRate)) level.whir.queries - 1)).2)
    (phase : List LeanPcs.Opening) (hlen : phase.length = qs.length)
    (hopen : LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row qs phase =
      some (phase.map (·.leaf)))
    (hreq : ∀ k (_ : k < qs.length) (ho : k < phase.length),
      foldRow (specLanes index phase[k].leaf) as =
        novelEval fold (subspaceAt mu (K.ofBits qs[k])))
    {crounds : List (E × E × E)} (hcl : crounds.length = mu)
    {tail : List E} {claimF : E} {S2 : KeccakState}
    (hclose : foldRun 0 crounds F3.state claim1 = some (tail, claimF, S2)) :
    RunsWith (finalStep logN laneFolds index level ws) ⟨S, []⟩
      (foldWords level.foldGrindingBits rounds ++ (fold ++ [nn] ++ foldWords 0 crounds)) [phase] R
      { point := (ws.alphas ++ as ++ tail).drop laneFolds ++
          (ws.alphas ++ as ++ tail).take laneFolds,
        inner := gluedWeight ws.glued (ws.alphas ++ as ++ tail),
        residual := multilinearEval fold tail,
        target := claimF + (ws.claim - claim) * as.prod * tail.prod,
        alphas := ws.alphas ++ as }
      ⟨S2, []⟩ R := by
  subst hmu
  have hf := foldRounds_runsTo (foldRun_claim hfold ws.claim) R
  rw [hrounds] at hf
  have hclose' : foldRun 0 crounds F3.state (claim1 + (ws.claim - claim) * as.prod) =
      some (tail, claimF + (ws.claim - claim) * as.prod * tail.prod, S2) := by
    have h := foldRun_claim hclose (claim1 + (ws.claim - claim) * as.prod)
    rwa [show claim1 + (ws.claim - claim) * as.prod - claim1 = (ws.claim - claim) * as.prod by
      ring] at h
  have hl := levelLast_runs logN laneFolds index level.whir
    { ws with claim := claim1 + (ws.claim - claim) * as.prod, alphas := ws.alphas ++ as } as
    ⟨S1, []⟩ R hi fold hfl nn hP hQ hok qs hqs F3 hF3 phase hlen hopen hreq hcl hclose'
  have hr := runsW_ret
    ({ point := (ws.alphas ++ as ++ tail).drop laneFolds ++
          (ws.alphas ++ as ++ tail).take laneFolds,
        inner := gluedWeight ws.glued (ws.alphas ++ as ++ tail),
        residual := multilinearEval fold tail,
        target := claimF + (ws.claim - claim) * as.prod * tail.prod,
        alphas := ws.alphas ++ as } : OpenEnd) (⟨S2, []⟩ : Fs).Carries R
  rw [finalStep_eq]
  exact RunsW.toWith (RunsW.of_eq (RunsW.bind hf.toW (RunsW.bind hl.toW hr)) (by simp) (by simp)
    rfl rfl rfl)

end LeanVM.Guest.B1.Pcs

end
