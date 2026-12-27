/-
  LeanVM.Guest.B1.LeanPcs.StepInv

  leanPCS's levels, read backwards from an accepted run.
-/

module

public import LeanVM.Guest.B1.LeanPcs.FinalRun
import LeanVM.Guest.B1.LeanPcs.FoldRunInv
import LeanVM.Guest.B1.Whir.CInvRound
import LeanVM.Guest.B1.Whir.CInvLevel
import LeanVM.Guest.B1.Whir.CInvLast
import LeanVM.Guest.B1.Whir.LastRun
import LeanVM.Guest.B1.Common.Run
import LeanVM.Protocol.Compile.Prog

/-!
# The levels, backwards

`levelStep_runs` and `finalStep_runs` run a level on given words. Completeness starts from the
other end: the verifier accepted, and the words are to be found.

* `levelNext_inv`, `levelLast_inv`: an accepted run of a level's rest after its fold rounds read
  the words and the phase `levelNext_runs`, `levelLast_runs` take, with their conditions.
* **`levelStep_inv`**, **`finalStep_inv`**: an accepted run of a level from a sponge the guest
  carries as `⟨S, []⟩` read the words and the phase `levelStep_runs`, `finalStep_runs` take, with
  their conditions at the Spec's claim, and returned what they return.

A level's fold rounds are `foldRun_of_runLeanPcs`'s. Each stretch of the rest that moves the sponge
alone is read in leanVM's carried run (`Whir.runTc` and its primitives), which
`runTyped_spongeOnly` takes leanPCS's run to; a commitment, a query and a `require` are read in
leanPCS's run.
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes VerifierProgram Sponge dsObserve challengeOf)
open LeanVM.Guest.B1.Whir (levelNext levelLast levelBatched specLanes WhirEnd oodPt oodQ
  sqPositions sqSample sqCount sampleQueries_runG squeezeN_mk zip_all_get runTc runTc_ret_inv
  runTc_readE runTc_readScalars runTc_sampleE_none runTc_sampleChallenges runTc_grindPoW
  runTc_eq_runT runTc_runT runT_of_runsFromG)
open LeanVM.Guest.B1.Tables (TSt TCar runT_of_runId tcar_none)
open _root_.LeanPcs

/-! ## leanPCS's run, a step backwards -/

/-- An accepted run of a sequence: its first part's, then the rest's. -/
theorem runLeanPcs_bind_some {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {st : LeanPcs.TypedState} {r : β × LeanPcs.TypedState} (h : runLeanPcs (p.bind f) st = some r) :
    ∃ a st1, runLeanPcs p st = some (a, st1) ∧ runLeanPcs (f a) st1 = some r := by
  have h' := h
  simp only [runLeanPcs] at h'
  rw [LeanPcs.runTyped_bind] at h'
  rcases hp : LeanPcs.runTyped (m := Id) (shake256_320With (M := Id) keccakF1600) keccakF1600 p
      st with _ | ⟨a, st1⟩
  · rw [hp] at h'
    exact absurd (show (none : Option (β × LeanPcs.TypedState)) = some r from h') (by simp)
  · rw [hp] at h'
    exact ⟨a, st1, hp, h'⟩

/-- **A first part that moves the sponge alone, backwards**: it ran in leanVM's carried run from
the carried sponge, and the rest ran from a sponge carrying what it left. -/
private theorem runLeanPcs_so_bind {α β : Type} {p : VerifierProgram α} (hp : SpongeOnly p)
    {f : α → VerifierProgram β} {F : Fs} {g : Option E} {sp : Sponge} (hs : TCar F g sp)
    {xs : List E} {os : List (List LeanPcs.Opening)} {R : List (Digest320 × ℕ × ℕ × ℕ)}
    {r : β × LeanPcs.TypedState} (h : runLeanPcs (p.bind f) ⟨sp, xs, os, R⟩ = some r) :
    ∃ a st1 sp1, runTc p ⟨F, g, xs, [], []⟩ = some (a, st1) ∧ TCar st1.sponge st1.ground sp1 ∧
      runLeanPcs (f a) ⟨sp1, st1.stream, os, R⟩ = some r := by
  obtain ⟨a, st2, h1, h2⟩ := runLeanPcs_bind_some h
  rw [runLeanPcs, runTyped_spongeOnly keccak256 _ keccakF1600 hp sp xs [] [] os R] at h1
  obtain ⟨⟨a', t⟩, ht, he⟩ := Option.map_eq_some_iff.mp h1
  simp only [Prod.mk.injEq] at he
  obtain ⟨ea, est⟩ := he
  subst a
  subst st2
  obtain ⟨s', hT, hcar⟩ := runT_of_runId _ ⟨F, g, xs, [], []⟩ sp hs a' t ht
  rw [← runTc_eq_runT] at hT
  exact ⟨a', _, t.sponge, hT, hcar, h2⟩

/-- A carried run, as one a `ret` follows: the form the primitives are read backwards in. -/
private theorem runTc_bind_ret {α : Type} {p : VerifierProgram α} {st : TSt} {r : α × TSt}
    (h : runTc p st = some r) : runTc (p.bind VerifierProgram.ret) st = some r := by
  rwa [VerifierProgram.bind_ret]

/-- leanPCS's commitment on two words, as `lean_pcs_grind`. -/
private theorem lean_pcs_commit {α : Type} (hh ww rr : ℕ) (k : VerifierProgram α) (st : KeccakState)
    (p : List (E × ℕ)) (x0 x1 : E) (rest : List E) (os : List (List LeanPcs.Opening))
    (R : List (Digest320 × ℕ × ℕ × ℕ)) :
    runLeanPcs (.commit hh ww rr k) ⟨⟨st, p, none⟩, x0 :: x1 :: rest, os, R⟩ =
      if x1.c2 = 0 then
        runLeanPcs k ⟨Id.run (Compile.absorb (m := Id) keccakF1600
          (Id.run (Compile.absorb (m := Id) keccakF1600 ⟨st, p, none⟩ x0 dsObserve)) x1 dsObserve),
          rest, os, R ++ [(rootOfScalars (x0, x1), hh, ww, rr)]⟩
      else none := rfl

/-- **A commitment, backwards**: its root's two scalars read, the last word of the second zero,
both absorbed, the root appended. -/
private theorem runLeanPcs_commit_bind {α : Type} {hh ww rr : ℕ} {f : Unit → VerifierProgram α}
    {F : Fs} {sp : Sponge} (hs : F.Carries sp) {xs : List E} {os : List (List LeanPcs.Opening)}
    {R : List (Digest320 × ℕ × ℕ × ℕ)} {r : α × LeanPcs.TypedState}
    (h : runLeanPcs ((VerifierProgram.readCommitment hh ww rr).bind f) ⟨sp, xs, os, R⟩ = some r) :
    ∃ x0 x1 xs' sp', xs = x0 :: x1 :: xs' ∧ x1.c2 = 0 ∧
      ((F.absorb x0 dsObserve).absorb x1 dsObserve).Carries sp' ∧
      runLeanPcs (f ()) ⟨sp', xs', os, R ++ [(rootOfScalars (x0, x1), hh, ww, rr)]⟩ = some r := by
  obtain ⟨st, p, g⟩ := sp
  have hg : g = none := hs.2.2
  subst hg
  rcases xs with _ | ⟨x0, _ | ⟨x1, xs'⟩⟩
  · exact absurd (show (none : Option (α × LeanPcs.TypedState)) = some r from h) (by simp)
  · exact absurd (show (none : Option (α × LeanPcs.TypedState)) = some r from h) (by simp)
  · have h' : runLeanPcs (.commit hh ww rr (f ())) ⟨⟨st, p, none⟩, x0 :: x1 :: xs', os, R⟩ = some r := h
    rw [lean_pcs_commit] at h'
    by_cases h1 : x1.c2 = 0
    · rw [ite_eq_left h1] at h'
      exact ⟨x0, x1, xs', _, rfl, h1,
        carries_absorb (carries_absorb hs x0 dsObserve) x1 dsObserve, h'⟩
    · rw [ite_eq_right h1] at h'
      exact absurd h' (by simp)

/-- An accepted phase: one opening a position, its leaves the rows. -/
private theorem openPhase_inv {root : Digest320} {height width row : ℕ} {ps : List ℕ}
    {phase : List LeanPcs.Opening} {rows : List (List K)}
    (h : LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row ps phase = some rows) :
    phase.length = ps.length ∧ rows = phase.map (·.leaf) := by
  have h' : Id.run (LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row ps phase) =
      some rows := h
  refine ⟨by rw [← (LeanPcs.openPhase_some treeHash h').2.1, List.length_map], ?_⟩
  unfold LeanPcs.openPhaseWithHash at h
  split_ifs at h
  change (if _ then _ else _) = _ at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- **A query, backwards**: its commitment read, one phase consumed, the tree's check accepting it
at the positions, its leaves returned. -/
private theorem runLeanPcs_query_bind {α : Type} {i : ℕ} {ps : List ℕ}
    {f : List (List K) → VerifierProgram α} {sp : Sponge} {xs : List E}
    {os : List (List LeanPcs.Opening)} {R : List (Digest320 × ℕ × ℕ × ℕ)}
    {r : α × LeanPcs.TypedState}
    (h : runLeanPcs ((VerifierProgram.queryOpenings i ps).bind f) ⟨sp, xs, os, R⟩ = some r) :
    ∃ root height width row phase rest, R[i]? = some (root, height, width, row) ∧
      os = phase :: rest ∧ phase.length = ps.length ∧
      LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row ps phase =
        some (phase.map (·.leaf)) ∧
      runLeanPcs (f (phase.map (·.leaf))) ⟨sp, xs, rest, R⟩ = some r := by
  obtain ⟨root, height, width, row, phase, rest, rows, hr, ho, hopen, hk⟩ :=
    (LeanPcs.runTyped_query_eq_some_iff _ _ i ps f ⟨sp, xs, os, R⟩ r).mp h
  obtain ⟨hl, hrows⟩ := openPhase_inv hopen
  subst hrows
  exact ⟨root, height, width, row, phase, rest, hr, ho, hl, hopen, hk⟩

/-- A `require`, backwards: its condition, and the rest runs. -/
private theorem runLeanPcs_require_bind {α : Type} {c : Prop} [Decidable c]
    {f : Unit → VerifierProgram α} {st : LeanPcs.TypedState} {r : α × LeanPcs.TypedState}
    (h : runLeanPcs ((VerifierProgram.require c).bind f) st = some r) :
    c ∧ runLeanPcs (f ()) st = some r := by
  unfold VerifierProgram.require at h
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h
    exact absurd (show (none : Option (α × LeanPcs.TypedState)) = some r from h) (by simp)

/-! ## A level's rest, backwards -/

/-- **A level before the final one after its folds, backwards**: an accepted run of
`Whir.levelNext` from a sponge carried as `F`, against a commitment already read, read the words
`x0, x1, y0, nn` and one phase, with `levelNext_runs`' conditions. -/
theorem levelNext_inv {logN index : ℕ} {level next : Whir.Level} {s : WhirState}
    {alphas : List E} {F : Fs} {sp : Sponge} (hs : F.Carries sp) {xs : List E}
    {os : List (List LeanPcs.Opening)} {R : List (Digest320 × ℕ × ℕ × ℕ)}
    (hR : index < R.length)
    (hP : 1 ≤ 192 / (logN - s.alphas.length + level.logInvRate)) (hQ : 0 < level.queries)
    {a : WhirState} {st' : LeanPcs.TypedState}
    (h : runLeanPcs (levelNext logN index level next s alphas) ⟨sp, xs, os, R⟩ = some (a, st')) :
    ∃ root height width row x0 x1 y0 nn qs phase xs' orest,
      R[index]? = some (root, height, width, row) ∧ x1.c2 = 0 ∧
      ((oodPt F x0 x1 (logN - s.alphas.length)).2.absorb y0 dsObserve).GrindOk
        Whir.queryGrindingBits nn ∧
      qs = sqPositions (logN - s.alphas.length + level.logInvRate)
        (sqSample (challengeOf (oodQ F x0 x1 (logN - s.alphas.length) y0 nn))
          (oodQ F x0 x1 (logN - s.alphas.length) y0 nn)) level.queries ∧
      LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row qs phase =
        some (phase.map (·.leaf)) ∧
      xs = [x0, x1, y0, nn] ++ xs' ∧ os = phase :: orest := by
  unfold levelNext at h
  simp only [VerifierProgram.bind_eq] at h
  obtain ⟨x0, x1, xs1, sp1, hx1, htop, hc1, g1⟩ := runLeanPcs_commit_bind hs h
  clear h
  subst hx1
  obtain ⟨ood, t2, sp2, h2, hc2, g2⟩ :=
    runLeanPcs_so_bind (spongeOnly_sampleChallenges _) (tcar_none.mpr hc1) g1
  obtain ⟨e2a, e2b⟩ := Prod.mk.inj
    (runTc_ret_inv (runTc_sampleChallenges _ _ _ rfl (runTc_bind_ret h2)))
  subst ood
  subst t2
  simp only at hc2 g2
  obtain ⟨y0, t3, sp3, h3, hc3, g3⟩ := runLeanPcs_so_bind spongeOnly_readScalar hc2 g2
  obtain ⟨y, xs2, hx2, -, e3⟩ := runTc_readE (runTc_bind_ret h3)
  obtain ⟨e3a, e3b⟩ := Prod.mk.inj (runTc_ret_inv e3)
  subst y
  subst t3
  simp only at hx2 hc3 g3
  subst hx2
  obtain ⟨u, t4, sp4, h4, hc4, g4⟩ := runLeanPcs_so_bind (spongeOnly_grindProofOfWork _) hc3 g3
  obtain ⟨nn, xs3, hx3, -, hok, e4⟩ := runTc_grindPoW (by decide) (runTc_bind_ret h4)
  obtain ⟨-, e4b⟩ := Prod.mk.inj (runTc_ret_inv e4)
  subst t4
  simp only at hx3 hok hc4 g4
  subst hx3
  obtain ⟨qs, t5, sp5, h5, hc5, g5⟩ := runLeanPcs_so_bind (spongeOnly_sampleQueries _ _) hc4 g4
  obtain ⟨F2, -, hfq⟩ := runT_of_runsFromG
    (sampleQueries_runG (logN - s.alphas.length + level.logInvRate) level.queries hP hQ
      (oodQ F x0 x1 (logN - s.alphas.length) y0 nn)
      (challengeOf (oodQ F x0 x1 (logN - s.alphas.length) y0 nn)))
    ⟨⟨oodQ F x0 x1 (logN - s.alphas.length) y0 nn, [],
      some (challengeOf (oodQ F x0 x1 (logN - s.alphas.length) y0 nn))⟩, rfl, rfl, rfl⟩ xs3 [] []
  obtain ⟨hqs, e5b⟩ := Prod.mk.inj (Option.some.inj ((runTc_runT _ _ _ h5).symm.trans hfq))
  subst t5
  simp only at hc5 g5
  obtain ⟨lam, t6, sp6, h6, hc6, g6⟩ := runLeanPcs_so_bind spongeOnly_sampleChallenge hc5 g5
  obtain ⟨-, e6b⟩ := Prod.mk.inj (runTc_ret_inv (runTc_sampleE_none (runTc_bind_ret h6) rfl))
  subst t6
  simp only at g6
  obtain ⟨root, height, width, row, phase, orest, hroot, hos, -, hopen, -⟩ := runLeanPcs_query_bind g6
  rw [List.getElem?_append_left hR] at hroot
  exact ⟨root, height, width, row, x0, x1, y0, nn, qs, phase, xs3, orest, hroot, htop, hok, hqs,
    hopen, rfl, hos⟩

/-- **The final level after its folds, backwards**: an accepted run of `Whir.levelLast` from a
sponge carried as `F` read the final polynomial, the query nonce, one phase and the closing
rounds' words, with `levelLast_runs`' conditions. -/
theorem levelLast_inv {logN laneFolds index : ℕ} {level : Whir.Level} {s : WhirState}
    {alphas : List E} {F : Fs} {sp : Sponge} (hs : F.Carries sp) {xs : List E}
    {os : List (List LeanPcs.Opening)} {R : List (Digest320 × ℕ × ℕ × ℕ)}
    (hP : 1 ≤ 192 / (logN - s.alphas.length + level.logInvRate)) (hQ : 0 < level.queries)
    {a : WhirEnd} {st' : LeanPcs.TypedState}
    (h : runLeanPcs (levelLast logN laneFolds index level s alphas) ⟨sp, xs, os, R⟩ = some (a, st')) :
    ∃ root height width row fold nn qs F3 phase crounds tail claim' S' xs' orest,
      R[index]? = some (root, height, width, row) ∧
      fold.length = 2 ^ (logN - s.alphas.length) ∧
      (F.absorbAll fold dsObserve).GrindOk Whir.queryGrindingBits nn ∧
      qs = sqPositions (logN - s.alphas.length + level.logInvRate)
        (sqSample (challengeOf ((F.absorbAll fold dsObserve).nonceState nn))
          ((F.absorbAll fold dsObserve).nonceState nn)) level.queries ∧
      F3 = ((⟨(F.absorbAll fold dsObserve).nonceState nn, []⟩ : Fs).squeezeN
        (sqCount (192 / (logN - s.alphas.length + level.logInvRate)) level.queries - 1)).2 ∧
      phase.length = qs.length ∧
      LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row qs phase =
        some (phase.map (·.leaf)) ∧
      (∀ k (_ : k < qs.length) (ho : k < phase.length),
        foldRow (specLanes index phase[k].leaf) alphas =
          novelEval fold (subspaceAt (logN - s.alphas.length) (K.ofBits qs[k]))) ∧
      crounds.length = logN - s.alphas.length ∧
      foldRun 0 crounds F3.state s.claim = some (tail, claim', S') ∧
      xs = fold ++ [nn] ++ foldWords 0 crounds ++ xs' ∧ os = phase :: orest := by
  unfold levelLast at h
  simp only [VerifierProgram.bind_eq] at h
  obtain ⟨fold, t1, sp1, h1, hc1, g1⟩ :=
    runLeanPcs_so_bind (spongeOnly_readScalars _) (tcar_none.mpr hs) h
  clear h
  obtain ⟨ys, xs1, hfl, hx1, e1⟩ := runTc_readScalars _ _ _ rfl (runTc_bind_ret h1)
  obtain ⟨e1a, e1b⟩ := Prod.mk.inj (runTc_ret_inv e1)
  subst ys
  subst t1
  simp only at hx1 hc1 g1
  subst hx1
  obtain ⟨u, t2, sp2, h2, hc2, g2⟩ := runLeanPcs_so_bind (spongeOnly_grindProofOfWork _) hc1 g1
  obtain ⟨nn, xs2, hx2, -, hok, e2⟩ := runTc_grindPoW (by decide) (runTc_bind_ret h2)
  obtain ⟨-, e2b⟩ := Prod.mk.inj (runTc_ret_inv e2)
  subst t2
  simp only at hx2 hok hc2 g2
  subst hx2
  obtain ⟨qs, t3, sp3, h3, hc3, g3⟩ := runLeanPcs_so_bind (spongeOnly_sampleQueries _ _) hc2 g2
  obtain ⟨F2, hsim, hfq⟩ := runT_of_runsFromG
    (sampleQueries_runG (logN - s.alphas.length + level.logInvRate) level.queries hP hQ
      ((F.absorbAll fold dsObserve).nonceState nn)
      (challengeOf ((F.absorbAll fold dsObserve).nonceState nn)))
    ⟨⟨(F.absorbAll fold dsObserve).nonceState nn, [],
      some (challengeOf ((F.absorbAll fold dsObserve).nonceState nn))⟩, rfl, rfl, rfl⟩ xs2 [] []
  obtain ⟨hqs, e3b⟩ := Prod.mk.inj (Option.some.inj ((runTc_runT _ _ _ h3).symm.trans hfq))
  subst t3
  simp only at hc3 g3
  obtain ⟨root, height, width, row, phase, orest, hroot, hos, hpl, hopen, g4⟩ :=
    runLeanPcs_query_bind g3
  obtain ⟨hreq0, g5⟩ := runLeanPcs_require_bind g4
  have hreq : ∀ k (_ : k < qs.length) (ho : k < phase.length),
      foldRow (specLanes index phase[k].leaf) alphas =
        novelEval fold (subspaceAt (logN - s.alphas.length) (K.ofBits qs[k])) := by
    intro k hk ho
    have hr := zip_all_get hreq0 k hk (by rw [List.length_map]; exact ho)
    simp only [List.getElem_map, decide_eq_true_eq] at hr
    exact hr
  obtain ⟨p, st6, h6, -⟩ := runLeanPcs_bind_some g5
  rw [← foldRounds_zero] at h6
  have hc : (⟨(((⟨(F.absorbAll fold dsObserve).nonceState nn, []⟩ : Fs).squeezeN
      (sqCount (192 / (logN - s.alphas.length + level.logInvRate)) level.queries - 1)).2).state,
      []⟩ : Fs).Carries sp3 :=
    ⟨hc3.1.trans hsim.1,
      (hc3.2.1.trans hsim.2).trans (congrArg Fs.pend (squeezeN_mk _ _)), hc3.2.2⟩
  obtain ⟨crounds, xs', ⟨tail, claim', S'⟩, hcl, hx3, hclose, -, -, -⟩ := foldRun_of_runLeanPcs hc h6
  exact ⟨root, height, width, row, fold, nn, qs, _, phase, crounds, tail, claim', S', xs', orest,
    hroot, hfl, hok, hqs, rfl, hpl, hopen, hreq, hcl, hclose, by rw [hx3]; simp, hos⟩

/-! ## The levels, backwards -/

/-- **A level before the final one, backwards**: an accepted run of `levelStep` from a sponge the
guest carries as `⟨S, []⟩`, against a commitment already read, read the words of some fold rounds
on which `foldRun` runs from the Spec's claim, then `x0, x1, y0, nn` and one phase, with
`levelStep_runs`' conditions, and returned what it returns. -/
theorem levelStep_inv {logN index : ℕ} {level : Level} {next : Whir.Level} {ws : WhirState}
    {S : KeccakState} {sp : Sponge} (hs : (⟨S, []⟩ : Fs).Carries sp) {xs : List E}
    {os : List (List LeanPcs.Opening)} {R : List (Digest320 × ℕ × ℕ × ℕ)}
    (hR : index < R.length)
    (hP : 1 ≤ 192 / (logN - (ws.alphas.length + level.whir.fold) + level.whir.logInvRate))
    (hQ : 0 < level.whir.queries) {a : WhirState} {st' : LeanPcs.TypedState}
    (h : runLeanPcs (levelStep logN index level next ws) ⟨sp, xs, os, R⟩ = some (a, st')) :
    ∃ rounds as claim' S' root height width row x0 x1 y0 nn mu qs F3 phase xs' orest,
      rounds.length = level.whir.fold ∧
      foldRun level.foldGrindingBits rounds S ws.claim = some (as, claim', S') ∧
      R[index]? = some (root, height, width, row) ∧ x1.c2 = 0 ∧
      mu = logN - (ws.alphas ++ as).length ∧
      ((oodPt ⟨S', []⟩ x0 x1 mu).2.absorb y0 dsObserve).GrindOk Whir.queryGrindingBits nn ∧
      qs = sqPositions (mu + level.whir.logInvRate)
        (sqSample (challengeOf (oodQ ⟨S', []⟩ x0 x1 mu y0 nn)) (oodQ ⟨S', []⟩ x0 x1 mu y0 nn))
        level.whir.queries ∧
      F3 = ((⟨oodQ ⟨S', []⟩ x0 x1 mu y0 nn, []⟩ : Fs).squeezeN
        (sqCount (192 / (mu + level.whir.logInvRate)) level.whir.queries - 1)).2 ∧
      LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row qs phase =
        some (phase.map (·.leaf)) ∧
      xs = foldWords level.foldGrindingBits rounds ++ [x0, x1, y0, nn] ++ xs' ∧
      os = phase :: orest ∧
      a = glueLevel { ws with claim := claim', alphas := ws.alphas ++ as }
        F3.squeeze.1 mu (oodPt ⟨S', []⟩ x0 x1 mu).1 y0 qs (powers F3.squeeze.1 qs.length)
        (levelBatched index as (phase.map (·.leaf)) F3.squeeze.1 qs.length) ∧
      F3.squeeze.2.Carries st'.sponge ∧
      st' = ⟨st'.sponge, xs', orest, R ++ [(rootOfScalars (x0, x1),
        (levelHeight mu next, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold))]⟩ := by
  have h0 := h
  rw [levelStep_eq] at h
  obtain ⟨r, st1, hA, hB⟩ := runLeanPcs_bind_some h
  obtain ⟨rounds, xs0, ⟨as, claim', S'⟩, hrl, hx0, hfold, er, hcar1, est1⟩ :=
    foldRun_of_runLeanPcs hs hA
  subst r
  rw [est1] at hB
  simp only at hB hcar1
  have hP' : 1 ≤ 192 / (logN - (ws.alphas ++ as).length + level.whir.logInvRate) := by
    rw [List.length_append, show as.length = level.whir.fold from (length_foldRun hfold).trans hrl]
    exact hP
  obtain ⟨root, height, width, row, x0, x1, y0, nn, qs, phase, xs', orest, hroot, hx1, hok, hqs,
    hopen, hx, hos⟩ := levelNext_inv (level := level.whir)
      (s := { ws with claim := claim', alphas := ws.alphas ++ as }) hcar1 hR hP' hQ hB
  have hxs : xs = foldWords level.foldGrindingBits rounds ++ [x0, x1, y0, nn] ++ xs' := by
    rw [hx0, hx, List.append_assoc]
  subst hxs
  subst hos
  obtain ⟨sp', hsp', hrun⟩ := levelStep_runs logN index level next ws hrl hfold R hroot x0 x1 y0 nn
    hx1 (mu := logN - (ws.alphas ++ as).length) rfl hP' hQ hok qs hqs _ rfl phase hopen sp hs xs'
    orest
  have hz : claim' + (ws.claim - ws.claim) * as.prod = claim' := by
    rw [sub_self, zero_mul, add_zero]
  rw [hz] at hrun
  obtain ⟨ea, est⟩ := Prod.mk.inj (Option.some.inj (h0.symm.trans hrun))
  subst a
  subst st'
  exact ⟨rounds, as, claim', S', root, height, width, row, x0, x1, y0, nn, _, qs, _, phase, xs',
    orest, hrl, hfold, hroot, hx1, rfl, hok, hqs, rfl, hopen, rfl, rfl, rfl, hsp', rfl⟩

/-- **The final level, backwards**: an accepted run of `finalStep` from a sponge the guest carries
as `⟨S, []⟩` read the words of some fold rounds on which `foldRun` runs from the Spec's claim, the
final polynomial, the query nonce, one phase and the closing rounds' words, with
`finalStep_runs`' conditions, and returned what it returns. -/
theorem finalStep_inv {logN laneFolds index : ℕ} {level : Level} {ws : WhirState}
    {S : KeccakState} {sp : Sponge} (hs : (⟨S, []⟩ : Fs).Carries sp) {xs : List E}
    {os : List (List LeanPcs.Opening)} {R : List (Digest320 × ℕ × ℕ × ℕ)}
    (hP : 1 ≤ 192 / (logN - (ws.alphas.length + level.whir.fold) + level.whir.logInvRate))
    (hQ : 0 < level.whir.queries) {e : WhirEnd} {st' : LeanPcs.TypedState}
    (h : runLeanPcs (finalStep logN laneFolds index level ws) ⟨sp, xs, os, R⟩ = some (e, st')) :
    ∃ rounds as claim1 S1 root height width row mu fold nn qs F3 phase crounds tail claimF S2 xs'
        orest,
      rounds.length = level.whir.fold ∧
      foldRun level.foldGrindingBits rounds S ws.claim = some (as, claim1, S1) ∧
      R[index]? = some (root, height, width, row) ∧
      mu = logN - (ws.alphas ++ as).length ∧ fold.length = 2 ^ mu ∧
      ((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).GrindOk Whir.queryGrindingBits nn ∧
      qs = sqPositions (mu + level.whir.logInvRate)
        (sqSample (challengeOf (((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn))
          (((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn)) level.whir.queries ∧
      F3 = ((⟨((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn, []⟩ : Fs).squeezeN
        (sqCount (192 / (mu + level.whir.logInvRate)) level.whir.queries - 1)).2 ∧
      phase.length = qs.length ∧
      LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row qs phase =
        some (phase.map (·.leaf)) ∧
      (∀ k (_ : k < qs.length) (ho : k < phase.length),
        foldRow (specLanes index phase[k].leaf) as =
          novelEval fold (subspaceAt mu (K.ofBits qs[k]))) ∧
      crounds.length = mu ∧
      foldRun 0 crounds F3.state claim1 = some (tail, claimF, S2) ∧
      xs = foldWords level.foldGrindingBits rounds ++ (fold ++ [nn] ++ foldWords 0 crounds) ++ xs' ∧
      os = phase :: orest ∧
      e = { point := (ws.alphas ++ as ++ tail).drop laneFolds ++
              (ws.alphas ++ as ++ tail).take laneFolds,
            inner := gluedWeight ws.glued (ws.alphas ++ as ++ tail),
            residual := multilinearEval fold tail,
            target := claimF } ∧
      (⟨S2, []⟩ : Fs).Carries st'.sponge ∧ st' = ⟨st'.sponge, xs', orest, R⟩ := by
  have h0 := h
  rw [finalStep_eq] at h
  obtain ⟨r, st1, hA, hB⟩ := runLeanPcs_bind_some h
  obtain ⟨rounds, xs0, ⟨as, claim1, S1⟩, hrl, hx0, hfold, er, hcar1, est1⟩ :=
    foldRun_of_runLeanPcs hs hA
  subst r
  rw [est1] at hB
  have hC := hB
  simp only at hC hcar1
  have hP' : 1 ≤ 192 / (logN - (ws.alphas ++ as).length + level.whir.logInvRate) := by
    rw [List.length_append, show as.length = level.whir.fold from (length_foldRun hfold).trans hrl]
    exact hP
  obtain ⟨root, height, width, row, fold, nn, qs, F3, phase, crounds, tail, claimF, S2, xs', orest,
    hroot, hfl, hok, hqs, hF3, hpl, hopen, hreq, hcl, hclose, hx, hos⟩ :=
    levelLast_inv (level := level.whir)
      (s := { ws with claim := claim1, alphas := ws.alphas ++ as }) hcar1 hP' hQ hC
  have hxs : xs =
      foldWords level.foldGrindingBits rounds ++ (fold ++ [nn] ++ foldWords 0 crounds) ++ xs' := by
    rw [hx0, hx]
    simp only [List.append_assoc]
  subst hxs
  subst hos
  obtain ⟨sp', hsp', hrun⟩ := finalStep_runs logN laneFolds index level ws hrl hfold R hroot
    (mu := logN - (ws.alphas ++ as).length) rfl fold hfl nn hP' hQ hok qs hqs F3 hF3 phase hpl
    hopen hreq hcl hclose sp hs xs' orest
  have hz : claimF + (ws.claim - ws.claim) * as.prod * tail.prod = claimF := by
    rw [sub_self, zero_mul, zero_mul, add_zero]
  rw [hz] at hrun
  obtain ⟨ee, est⟩ := Prod.mk.inj (Option.some.inj (h0.symm.trans hrun))
  subst e
  subst st'
  exact ⟨rounds, as, claim1, S1, root, height, width, row, _, fold, nn, qs, F3, phase, crounds,
    tail, claimF, S2, xs', orest, hrl, hfold, hroot, rfl, hfl, hok, hqs, hF3, hpl, hopen, hreq,
    hcl, hclose, rfl, rfl, rfl, hsp', rfl⟩

end LeanVM.Guest.B1.LeanPcs

end
