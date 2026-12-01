module

public import Rv64mc.Model.Complete.C7bSteps
public import Rv64mc.Model.Complete.C7bLadder
public import Rv64mc.Model.Complete.C7bClaims

/-!
# Completeness, track C: the WHIR levels

`CompRoots.whirLevels`: `verify_whir`'s level loop returns wherever the statement's `whirLevels`
runs, by induction on the ladder as `SimRoots.whirLevels`, from the transcripts whose roots are
the level's (`LevelRoots`), on glued claims both ways (`GluedComp`) and a basis that returns at
every point of the stack's variables. A non-final level reads the next root by `TM.commit`, whose
completeness is track A's `CommitGoal`, taken as a hypothesis. The Rust-only failure points are
discharged as follows: `Subspace::new(mu)` by `mu < 64`; the Merkle opening by
`CompRoots.merkle_bind`; the final checks and the batched queries by `finalChecksRust_eq` and
`batchedRust_eq`, on rows of `2^fold` lanes (the leaf width the opening fixes) and the fold bound
of `ladder_foldsFit`; the terminal weight by `terminalWeightRust_isSome`; the residual by
`multilinearEvalRust_eq` on `2^mu` coefficients.
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

@[expose] public section

private theorem take_succ_sum {ls : List Whir.Level} {index : ℕ} {level : Whir.Level}
    (h : ls[index]? = some level) :
    ((ls.take (index + 1)).map (·.fold)).sum = ((ls.take index).map (·.fold)).sum + level.fold := by
  rw [List.take_add_one, h]
  simp

/-- A level's rows, `2^fold` lanes each (level `0`'s leaf image, a deeper level's regrouped). -/
private theorem lanes_length {index fold : ℕ} {row : List K}
    (h : row.length = if index = 0 then 2 ^ fold else 2 * 2 ^ fold) :
    (lanesOfRust index (row.map BF64.toBitVec)).length = 2 ^ fold := by
  rw [lanesOfRust_eq]
  split_ifs at h ⊢
  · simp [h]
  · rw [extRow_length, h]; omega

theorem CompRoots.whirLevels (hcommit : CommitGoal) (logN : ℕ) (ls : List Whir.Level)
    (hf : LadderFacts logN ls) (hfit : FoldsFit logN ls) {basis : List E → Option E}
    {evaluateBasis : List E → E} (hb : ∀ x v, x.length = logN → basis x = some v → v = evaluateBasis x)
    (hbc : ∀ x : List E, x.length = logN → (basis x).isSome) :
    ∀ (rest : List Whir.Level) (index : ℕ) (s : WhirLocals) (s' : WhirState) (d : Digest),
      ls.drop index = rest → s.claim = s'.claim → s.alphas = s'.alphas →
      List.Forall₂ (GluedComp logN) s.glued s'.glued → s.currentRoot = digestBits d →
      s.alphas.length = ((ls.take index).map (·.fold)).sum →
      CompRoots (fun roots ↦ ∀ level ∈ rest.head?,
          LevelRoots index d (levelOpenShape logN s.alphas.length index level) roots)
        (whirLevelsRust logN (configOf ls) basis index (rest.map fun l ↦ (l.fold, l.logInvRate)) s)
        (whirLevels logN 6 evaluateBasis index rest s')
  | [], index, s, s', d, _, _, _, _, _, _ => by
    simp only [List.map_nil, whirLevelsRust, LeanVM.Protocol.Verifier.whirLevels]
    exact Comp.toRoots (Comp.fail_left _)
  | level :: rest, index, s, s', d, hdrop, hc, ha, hg, hr, hal0 => by
    have hmem : level ∈ ls := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hf.2.2.2.1 level hmem
    have hls : ls[index]? = some level := by
      have h0 : (ls.drop index)[0]? = some level := by rw [hdrop]; rfl
      rwa [List.getElem?_drop, Nat.add_zero] at h0
    have hsum : s.alphas.length + ((level :: rest).map (·.fold)).sum ≤ logN := by
      have h1 := List.sum_take_add_sum_drop (ls.map (·.fold)) index
      rw [← List.map_take, ← List.map_drop, hdrop] at h1
      have := hf.2.2.2.2
      omega
    have hfit' : level.fold ≤ 2 ^ (logN - (s.alphas.length + level.fold)) := by
      have hlt : index < ls.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hls; cases hls
      have := hfit index hlt
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hls
      rwa [hls, take_succ_sum (by rw [List.getElem?_eq_getElem hlt, hls]), ← hal0] at this
    simp only [List.map_cons, List.sum_cons] at hsum
    have hal := congrArg List.length ha
    rw [ha] at hal0
    simp only [List.map_cons, whirLevelsRust, LeanVM.Protocol.Verifier.whirLevels]
    rw [hc, ha]
    refine CompRoots.bindR (Comp.foldRounds level.fold s')
      (SimR.and_returns (SimR.foldRounds level.fold s') (Returns.foldRounds _ _ _))
      (NoCommit.foldRounds _ _) fun a b hab ↦ ?_
    obtain ⟨claim, alphas, rounds⟩ := a
    obtain ⟨s₂, rounds'⟩ := b
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hrl⟩ := hab
    dsimp only at h1 h2 h3 h4 h5 hrl ⊢
    subst h2 h3
    have hlen := congrArg List.length hdrop
    rw [List.length_drop, List.length_cons] at hlen
    have hmu : logN - s₂.alphas.length < 64 := by have := hf.1; omega
    have hdepth : logN - s₂.alphas.length + level.logInvRate < 64 := by have := hf.1; omega
    have hfold : level.fold < 64 := by omega
    have hfold' : level.fold ≤ 2 ^ (logN - s₂.alphas.length) := by
      rw [h5, ← hal]; exact hfit'
    have hqueries : (configOf ls).queries.getD index 0 = level.queries := by
      simp [configOf, List.getD_eq_getElem?_getD, hls]
    have hfl : (configOf ls).folds.length = ls.length := by simp [configOf]
    have hg₂ : List.Forall₂ (GluedComp logN) s.glued s₂.glued := h4 ▸ hg
    rw [hqueries, hfl, Nat.mod_eq_of_lt hmu, Nat.mod_eq_of_lt hfold]
    refine CompRoots.ofOption_bind (SubspaceRust.new_eq hmu) ?_
    cases rest with
    | nil =>
      simp only [List.length_nil] at hlen
      rw [ite_eq_left (by omega)]
      have hlaneFolds : (configOf ls).folds.getD 0 0 = 6 := by
        have h6 := hf.2.2.1
        cases ls with
        | nil => cases h6
        | cons l ls => simpa [configOf] using h6
      subst h1
      dsimp only
      refine CompRoots.bindR (Comp.nextScalars _)
        (SimR.and_returns (Sim.nextScalars _) (Returns.nextScalars _)) (NoCommit.readScalars _)
        fun folded b hfb ↦ ?_
      obtain ⟨rfl, hfdl⟩ := hfb
      refine CompRoots.bindE (Comp.grindCheck _) (Sim.grindCheck _) (NoCommit.grindProofOfWork _)
        fun _ ↦ ?_
      refine CompRoots.bindR (Comp.sampleQueries (by omega) hdepth level.queries)
        (SimR.sampleQueries (by omega) hdepth level.queries) (NoCommit.sampleQueries _ _)
        fun qs ps hq ↦ ?_
      rw [hr, one_shl_eq hdepth]
      refine CompRoots.merkle_bind (i := index)
        (height := logN - s₂.alphas.length + level.logInvRate) (fun roots hroots ↦ ?_) hdepth hq
        fun rows hrows ↦ ?_
      · obtain ⟨-, h⟩ := hroots level rfl
        rw [h, levelOpenShape, show logN - s'.alphas.length - level.fold =
          logN - s₂.alphas.length by omega]
      refine Comp.toRoots (Comp.whenChecked_bind (Comp.require_right fun hall ↦ ?_))
      refine Comp.ofOption_bind (finalChecksRust_eq hmu (SubspaceRust.new_eq hmu) ?_ ?_) ?_
      · rw [hfdl, pow_succ]; omega
      · intro x hx
        rw [List.zip_map_right, List.mem_map] at hx
        obtain ⟨⟨q, row⟩, hy, rfl⟩ := hx
        have hrow := hrows row (List.of_mem_zip hy).2
        refine ⟨by rw [hrl]; exact lanes_length hrow, ?_⟩
        have hmem' : (q.toNat, row) ∈ ps.zip rows := by
          rw [← hq, List.zip_map_left]
          exact List.mem_map_of_mem (f := Prod.map BitVec.toNat id) hy
        have := List.all_eq_true.1 hall _ hmem'
        simp only [decide_eq_true_eq] at this
        simpa [lanesOfRust_eq, ofBits_toNat] using this
      refine Comp.sumcheck_bind _ (by norm_num) (by norm_num) _ fun tail v htail ↦ ?_
      simp only [List.length_replicate] at htail
      refine Comp.checked_bind ?_
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hpt : (s₂.alphas ++ tail).length = logN := by
        simp only [List.length_append, htail]; omega
      rw [hlaneFolds]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (terminalWeightRust_isSome 6 hpt
        (hbc _ (by simp only [List.length_append, List.length_drop, List.length_take, hpt]; omega))
        hg₂)
      refine Comp.ofOption_bind hw (Comp.ofOption_bind (multilinearEvalRust_eq _ _
        ⟨by rw [htail]; exact hmu, by rw [List.length_take, hfdl, htail]; omega⟩) ?_)
      refine Comp.require_iff ?_
      rw [terminalWeightRust_some _ _ (fun v hv ↦ hb _ v (by
        simp only [List.length_append, List.length_drop, List.length_take, hpt]; omega) hv)
        (hg₂.imp fun _ _ h ↦ h.1) hw]
    | cons next rest =>
      simp only [List.length_cons] at hlen
      rw [ite_eq_right (by omega)]
      have hnext : ls[index + 1]? = some next := by
        have h0 : (ls.drop index)[1]? = some next := by rw [hdrop]; rfl
        rwa [List.getElem?_drop] at h0
      have hnf : (configOf ls).folds.getD (index + 1) 0 = next.fold := by
        simp [configOf, List.getD_eq_getElem?_getD, hnext]
      have hnr : (configOf ls).logInvRates.getD (index + 1) 0 = next.logInvRate := by
        simp [configOf, List.getD_eq_getElem?_getD, hnext]
      rw [hnf, hnr]
      subst h1
      simp only [levelShape]
      refine CompRoots.commit_bind (hcommit _ _) fun d' ↦ ?_
      refine CompRoots.bindR (Comp.nextScalars _)
        (SimR.and_returns (Sim.nextScalars _) (Returns.nextScalars _)) (NoCommit.readScalars _)
        fun high b hhb ↦ ?_
      obtain ⟨rfl, hhl⟩ := hhb
      simp only [readOodRust, bind_assoc, pure_bind]
      refine CompRoots.bindE (Comp.grindCheck _) (Sim.grindCheck _) (NoCommit.grindProofOfWork _)
        fun _ ↦ ?_
      refine CompRoots.bindR (Comp.samples _)
        (SimR.and_returns (Sim.samples _) (Returns.samples _)) (NoCommit.sampleChallenges _)
        fun oodPoint b hob ↦ ?_
      obtain ⟨rfl, hol⟩ := hob
      refine CompRoots.bindE Comp.nextScalar Sim.nextScalar NoCommit.readScalar fun oodValue ↦ ?_
      refine CompRoots.bindE (Comp.grindCheck _) (Sim.grindCheck _) (NoCommit.grindProofOfWork _)
        fun _ ↦ ?_
      refine CompRoots.bindR (Comp.sampleQueries (by omega) hdepth level.queries)
        (SimR.sampleQueries (by omega) hdepth level.queries) (NoCommit.sampleQueries _ _)
        fun qs ps hq ↦ ?_
      refine CompRoots.bindE Comp.sample Sim.sample NoCommit.sampleChallenge fun lam ↦ ?_
      rw [hr, one_shl_eq hdepth]
      refine CompRoots.merkle_bind (i := index)
        (height := logN - s₂.alphas.length + level.logInvRate) (fun roots hroots ↦ ?_) hdepth hq
        fun rows hrows ↦ ?_
      · obtain ⟨old, hold, rfl⟩ := hroots
        obtain ⟨hl, h⟩ := hold level rfl
        rw [List.getElem?_append_left (by omega), h, levelOpenShape,
          show logN - s'.alphas.length - level.fold = logN - s₂.alphas.length by omega]
      have hlanes : ∀ x ∈ qs.zip (rows.map (·.map BF64.toBitVec)),
          (lanesOfRust index x.2).length = 2 ^ rounds.length := by
        intro x hx
        rw [List.zip_map_right, List.mem_map] at hx
        obtain ⟨⟨q, row⟩, hy, rfl⟩ := hx
        rw [hrl]
        exact lanes_length (hrows row (List.of_mem_zip hy).2)
      refine CompRoots.ofOption_bind (batchedRust_eq hmu (SubspaceRust.new_eq hmu)
        (by rw [hhl, pow_succ]; omega) hlanes) ?_
      have hqw : (powersM (limbs lam) qs.length).map ofLimbsW = powers lam ps.length := by
        rw [powersM_eq, List.map_map, ← hq, List.length_map]
        simp [Function.comp_def, ofLimbsW_limbs]
      have hdrop' : ls.drop (index + 1) = next :: rest := by
        rw [← List.drop_drop, hdrop]; rfl
      refine CompRoots.weaken ?_ (CompRoots.whirLevels hcommit logN ls hf hfit hb hbc (next :: rest)
        (index + 1) _ _ d' hdrop' ?_ rfl ?_ rfl ?_)
      · intro roots ⟨old, hold, hroots⟩ l hl
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl
        subst hl hroots
        obtain ⟨hlen', -⟩ := hold level rfl
        refine ⟨by simp [hlen'], ?_⟩
        rw [List.getElem?_append_right (by omega), show index + 1 - old.length = 0 by omega]
        simp [levelOpenShape]
      · simp only [glueLevel]
        rw [hqw]
        congr 3
        rw [← List.map_uncurry_zip_eq_zipWith, ← hq]
        simp only [List.zip_map_left, List.zip_map_right, List.map_map]
        refine List.map_congr_left fun x _ ↦ ?_
        obtain ⟨⟨q, row⟩, w⟩ := x
        simp [lanesOfRust_eq, ofBits_toNat]
      · simp only [glueLevel, List.append_assoc, List.singleton_append]
        refine List.rel_append hg₂ (List.Forall₂.cons
          (gluedCompOod logN lam s₂.alphas.length oodPoint (by rw [hol]))
          (List.Forall₂.cons ?_ List.Forall₂.nil))
        rw [hqw, ← hq]
        exact gluedCompQueries logN (lam * lam) s₂.alphas.length _ qs _ rfl hmu
      · dsimp only
        rw [take_succ_sum hls, h5, hal0]

end

/-- info: 'Rv64mc.Model.CompRoots.whirLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.whirLevels

end Rv64mc.Model
