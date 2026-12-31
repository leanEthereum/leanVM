module

public import NativeVm.Equiv.WhirPure
public import NativeVm.Equiv.Opening

/-!
# The stacked opening, the model against the statement

`Sim.sampleQueries` reads the statement's positions when `depth ≤ 64`. `Sim.foldRounds`
advances the plain sumcheck and appends the same challenges. `Sim.whirLevels` uses these
to open each level, glue its claims and check the final polynomial, starting from states
related by `WhirStateW.Rel`. `ladder_depth` bounds every query position. `Sim.verifyWhir`
and `Sim.verifyStackedOpening` compose the ladder with batching the original claims.
-/

@[expose] public section

namespace NativeVm.Equiv

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

/-! ## Query positions -/

theorem Sim.sampleQueriesAux {depth : ℕ} (hd : depth ≤ 64) : ∀ fuel remaining : ℕ,
    Sim (Model.sampleQueriesAux depth fuel remaining) (Verifier.sampleQueriesAux depth fuel remaining)
      fun a b ↦ a.toList.map UInt64.toNat = b
  | 0, _ => Sim.pure rfl
  | fuel + 1, remaining => by
    unfold Model.sampleQueriesAux Verifier.sampleQueriesAux
    by_cases h : remaining = 0
    · simp only [h, ite_true]
      exact Sim.pure rfl
    · simp only [h, ite_false]
      refine Sim.bind Sim.sampleChallenge fun c c' hc ↦ ?_
      refine Sim.bind (Sim.sampleQueriesAux hd fuel _) fun rest rest' hr ↦ Sim.pure ?_
      subst hc hr
      simp [Function.comp_def, queryBits_toNat _ _ hd]

theorem Sim.sampleQueries {depth : ℕ} (hd : depth ≤ 64) (count : ℕ) :
    Sim (Model.sampleQueries depth count) (Verifier.sampleQueries depth count)
      fun a b ↦ a.toList.map UInt64.toNat = b :=
  Sim.sampleQueriesAux hd count count

/-! ## Fold rounds -/

theorem Sim.foldRounds (n : ℕ) {s : WhirStateW} {s' : Verifier.WhirState} (h : s.Rel s') :
    Sim (Model.foldRounds n s) (Verifier.sumcheck s'.claim 3 (List.replicate n none))
      fun a b ↦ a.1.Rel { s' with claim := b.2, alphas := s'.alphas ++ b.1 } ∧
        a.2.toList.map EW.toE = b.1 := by
  unfold Model.foldRounds
  rw [← bind_pure (Verifier.sumcheck s'.claim 3 (List.replicate n none))]
  refine Sim.bind (Sim.sumcheckPlain h.claim 3 n) fun ⟨alphas, claim⟩ ⟨alphas', claim'⟩
    ⟨ha, hc⟩ ↦ Sim.pure ⟨⟨hc, ?_, h.glued⟩, ha⟩
  rw [Array.toList_append, List.map_append, h.alphas, ha]

/-! ## A level's pure steps -/

private theorem finalOk_eq (index mu : ℕ) {fold : ℕ} (hfold : index = 0 → fold = Whir.initialFold)
    (alphas folded : Array EW)
    (queries : Array UInt64) (words : Array (Array UInt64)) {alphas' folded' : List E}
    {queries' : List ℕ} {words' : List (List K)}
    (ha : alphas.toList.map EW.toE = alphas') (hf : folded.toList.map EW.toE = folded')
    (hq : queries.toList.map UInt64.toNat = queries')
    (hw : words.toList.map (·.toList.map K.ofLane) = words') :
    finalOk index mu alphas folded queries words =
      (List.zip queries' words').all fun row ↦
        Verifier.foldRow (Verifier.lanesOf index fold row.2) alphas' =
          Verifier.novelEval folded' (Verifier.subspaceAt mu (K.ofBits row.1)) := by
  rw [finalOk, ← Array.all_toList, Array.toList_zip, ← hq, ← hw, List.zip_map, List.all_map]
  refine congrArg (List.all _) (funext fun pair ↦ ?_)
  rcases pair with ⟨q, row⟩
  rw [Function.comp_apply, Prod.map_apply, Bool.eq_iff_iff, EW.beq_iff_toE, ← subspaceAt,
    toE_foldRow, toE_novelEval, toList_map_lanes index hfold, toList_map_subspaceAt, ofBits_toNat, ha, hf,
    decide_eq_true_iff]

private theorem foldl_glued_toE (point : Array EW) (gs : List GluedClaimW) (weight : EW) :
    (gs.foldl (fun w g ↦ w + g.eval (point.extract g.foldStart point.size)) weight).toE =
      (gs.flatMap GluedClaimW.toSpec).foldl (fun w g ↦
        w + g.scalar * g.weightAt ((point.toList.map EW.toE).drop g.foldStart)) weight.toE := by
  induction gs generalizing weight with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons, List.foldl_append]
    congr 1
    simp only [GluedClaimW.toSpec, GluedClaimW.eval, List.foldl_cons, List.foldl_nil,
      EW.toE_add, EW.toE_mul, EW.toE_square, toE_eqEval, toE_inducedWeight, toList_extract_end,
      List.map_drop, add_assoc]

private theorem finalWeight_toE {basis : BasisW} {eval : List E → E} (hb : basis.Rel eval)
    {s : WhirStateW} {s' : Verifier.WhirState} (hs : s.Rel s')
    (laneFolds : ℕ) {tail : Array EW} {tail' : List E} (ht : tail.toList.map EW.toE = tail') :
    (finalWeight laneFolds basis s tail).toE =
      s'.glued.foldl (fun w g ↦ w + g.scalar * g.weightAt ((s'.alphas ++ tail').drop g.foldStart))
        (eval ((s'.alphas ++ tail').drop laneFolds ++ (s'.alphas ++ tail').take laneFolds)) := by
  have hpoint : (s.alphas ++ tail).toList.map EW.toE = s'.alphas ++ tail' := by
    rw [Array.toList_append, List.map_append, hs.alphas, ht]
  unfold finalWeight
  rw [← Array.foldl_toList, foldl_glued_toE, hs.glued, hb, hpoint,
    Array.toList_append, List.map_append, toList_extract_end, toList_extract_zero,
    List.map_drop, List.map_take, hpoint]

theorem glueLevel_rel {s : WhirStateW} {s' : Verifier.WhirState} (h : s.Rel s') {lam : EW} {lam' : E}
    (hl : lam.toE = lam') (mu : ℕ) {oodPoint : Array EW} {oodPoint' : List E}
    (hp : oodPoint.toList.map EW.toE = oodPoint') (hm : oodPoint'.length = mu)
    {oodValue : EW} {oodValue' : E} (hv : oodValue.toE = oodValue')
    {queries : Array UInt64} {queries' : List ℕ} (hq : queries.toList.map UInt64.toNat = queries')
    {batched : EW} {batched' : E} (hb : batched.toE = batched') :
    (Model.glueLevel s lam oodPoint oodValue queries batched).Rel
      (Verifier.glueLevel s' lam' mu oodPoint' oodValue' queries' (Verifier.powers lam' queries'.length)
        batched') := by
  have hsize : s.alphas.size = s'.alphas.length := by
    rw [← h.alphas, List.length_map, Array.length_toList]
  have hpSize : oodPoint.size = mu := by rw [← hm, ← hp, List.length_map, Array.length_toList]
  have hqSize : queries.size = queries'.length := by rw [← hq, List.length_map, Array.length_toList]
  refine ⟨?_, h.alphas, ?_⟩
  · simp [Model.glueLevel, Verifier.glueLevel, h.claim, hl, hv, hb, EW.toE_square]
  · simp only [Model.glueLevel, Verifier.glueLevel, Array.toList_push, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, h.glued, GluedClaimW.toSpec, hl,
      hsize, hp, hpSize, hq, hqSize]

/-! ## The ladder's depths -/

theorem levelsFrom_rate : ∀ (fuel remaining prevFold prevRate reduction : ℕ),
    ∀ g ∈ Whir.levelsFrom fuel remaining prevFold prevRate reduction,
      g.2 + Whir.residualMaxLog + 1 ≤ prevRate + prevFold + remaining
  | 0, _, _, _, _, g, hg => by simp [Whir.levelsFrom] at hg
  | fuel + 1, remaining, prevFold, prevRate, reduction, g, hg => by
    rw [Whir.levelsFrom] at hg
    split at hg
    · simp at hg
    · rename_i hrem
      rcases List.mem_cons.mp hg with rfl | hg
      · simp only; omega
      · have := levelsFrom_rate fuel _ _ _ _ g hg
        simp only [Whir.subsequentFold] at this ⊢
        omega

theorem mem_zipWith_level {geometry : List (ℕ × ℕ)} {queries : List ℕ} {l : Whir.Level}
    (hl : l ∈ List.zipWith (fun (g : ℕ × ℕ) q ↦ (⟨g.1, g.2, q⟩ : Whir.Level)) geometry queries) :
    ∃ g ∈ geometry, l.logInvRate = g.2 := by
  induction geometry generalizing queries with
  | nil => simp at hl
  | cons g gs ih =>
    cases queries with
    | nil => simp at hl
    | cons q qs =>
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨g, List.mem_cons_self .., rfl⟩
      · obtain ⟨g', hg', h⟩ := ih hl
        exact ⟨g', List.mem_cons_of_mem _ hg', h⟩

/-- Every level of the ladder queries positions of at most `64` bits: `μ + ν ≤ 32 + 30`. -/
theorem ladder_depth {logN logInvRate : ℕ} {config : List Whir.Level}
    (h : Whir.ladder logN logInvRate = some config) : ∀ l ∈ config, logN + l.logInvRate ≤ 64 := by
  intro l hl
  unfold Whir.ladder at h
  split at h
  · rename_i hadm
    obtain ⟨h16, h30, -, h4⟩ := hadm
    dsimp only at h
    split at h
    · cases h
      obtain ⟨g, hg, hr⟩ := mem_zipWith_level hl
      rw [hr]
      unfold Whir.ladderShape at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp only; simp only [Whir.minLogStack, Whir.maxLogStack] at h16 h30; omega
      · have := levelsFrom_rate _ _ _ _ _ g hg
        simp only [Whir.initialFold, Whir.residualMaxLog, Whir.minLogStack, Whir.maxLogStack] at this h16 h30
        omega
    · cases h
  · cases h

/-- Level `0` of a ladder folds `initialFold` variables. -/
theorem ladder_head_fold {logN logInvRate : ℕ} {level : Whir.Level} {rest : List Whir.Level}
    (h : Whir.ladder logN logInvRate = some (level :: rest)) : level.fold = Whir.initialFold := by
  unfold Whir.ladder at h
  split at h
  · dsimp only at h
    split at h
    · obtain h := Option.some.inj h
      revert h
      unfold Whir.ladderShape
      generalize (Whir.queryTable.getD (logInvRate - 1) []).getD (logN - Whir.minLogStack) [] = qs
      rcases qs with _ | ⟨q, qs⟩
      · simp
      · simp only [List.zipWith_cons_cons, List.cons.injEq]
        rintro ⟨rfl, -⟩
        rfl
    · cases h
  · cases h

/-! ## The level loop -/

/-- A level's openings followed by the rest of the level: the rows' leaves at the queries are the
statement's openings. -/
theorem Sim.queryLeaves_bind {α β : Type} {R : α → β → Prop} (i : ℕ) (qs : Array UInt64)
    {qs' : List ℕ} (hq : qs.toList.map UInt64.toNat = qs') {k : Array (Array UInt64) → VM α}
    {k' : List (List K) → VerifierProgram β}
    (hk : ∀ a b, a.toList.map (·.toList.map K.ofLane) = b → a.size = qs.size → Sim (k a) (k' b) R) :
    Sim (do
        let rows ← Model.queryOpenings i qs
        let words ← Model.liftOpt (qs.mapM rows.leaf)
        k words)
      (VerifierProgram.queryOpenings i qs' >>= k') R := by
  subst hq
  simpa only [bind_assoc] using Sim.bind (Sim.queryLeavesSized i qs) (fun a b h ↦ hk a b h.1 h.2)

/-- **The level loop**: from related states, every level of the ladder. -/
theorem Sim.whirLevels {logN laneFolds : ℕ} {basis : BasisW} {evaluateBasis : List E → E}
    (hb : basis.Rel evaluateBasis) :
    ∀ (levels : List Whir.Level) (index : ℕ) {s : WhirStateW} {s' : Verifier.WhirState},
      (∀ l ∈ levels, logN + l.logInvRate ≤ 64) →
      (index = 0 → ∀ l ∈ levels.head?, l.fold = Whir.initialFold) → s.Rel s' →
      Sim (Model.whirLevels logN laneFolds basis index levels s)
        (Verifier.whirLevels logN laneFolds evaluateBasis index levels s') fun _ _ ↦ True
  | [], _, _, _, _, _, _ => Sim.reject
  | level :: rest, index, s, s', hdepth, hhead, hs => by
    have hfold : index = 0 → level.fold = Whir.initialFold := fun h ↦ hhead h level rfl
    rw [Model.whirLevels, Verifier.whirLevels]
    refine Sim.bind (Sim.foldRounds _ hs) fun ⟨s1, alphas⟩ ⟨alphas', claim'⟩ ⟨h1, ha⟩ ↦ ?_
    let s1' : Verifier.WhirState := { s' with claim := claim', alphas := s'.alphas ++ alphas' }
    have hmu : s1.alphas.size = s1'.alphas.length := by
      rw [← h1.alphas, List.length_map, Array.length_toList]
    have hd : logN - s1'.alphas.length + level.logInvRate ≤ 64 := by
      have := hdepth level List.mem_cons_self
      omega
    dsimp only
    rw [hmu]
    cases rest with
    | nil =>
      refine Sim.bind (Sim.readScalars _) fun folded folded' ⟨hf, _⟩ ↦ ?_
      refine Sim.bind (Sim.grind _) fun _ _ _ ↦ ?_
      refine Sim.bind (Sim.sampleQueries hd _) fun queries queries' hq ↦ ?_
      refine Sim.queryLeaves_bind _ _ hq fun words words' hw _ ↦ ?_
      refine Sim.bind (Sim.require (by rw [finalOk_eq index _ hfold _ _ _ _ ha hf hq hw])) fun _ _ _ ↦ ?_
      refine Sim.bind (Sim.sumcheckPlain h1.claim 3 _) fun ⟨tail, claim⟩ ⟨tail', claim'⟩ ⟨ht, hc⟩ ↦ ?_
      refine Sim.require ?_
      rw [EW.beq_iff_toE, EW.toE_mul, toE_multilinearEval,
        finalWeight_toE hb h1 laneFolds ht, hf, ht, hc]
    | cons next rest =>
      simp only [Model.levelShape, Verifier.levelHeight]
      refine Sim.bind (Sim.readCommitment _ _) fun _ _ _ ↦ ?_
      refine Sim.bind (Sim.sampleChallenges _) fun oodPoint oodPoint' ⟨hp, hm⟩ ↦ ?_
      refine Sim.bind Sim.readScalar fun oodValue oodValue' hv ↦ ?_
      refine Sim.bind (Sim.grind _) fun _ _ _ ↦ ?_
      refine Sim.bind (Sim.sampleQueries hd _) fun queries queries' hq ↦ ?_
      refine Sim.bind Sim.sampleChallenge fun lam lam' hl ↦ ?_
      refine Sim.queryLeaves_bind _ _ hq fun words words' hw hsize ↦ ?_
      refine Sim.whirLevels hb (next :: rest) (index + 1)
        (fun l hl ↦ hdepth l (List.mem_cons_of_mem _ hl)) (fun h ↦ absurd h index.succ_ne_zero)
        (glueLevel_rel h1 hl _ hp hm hv hq ?_)
      rw [toE_batchedOf index hfold, hw, ha, hl, hsize, ← hq, List.length_map, Array.length_toList]

/-! ## The opening -/

theorem Sim.verifyWhir {logN logInvRate : ℕ} {target : EW} {target' : E} (ht : target.toE = target')
    {basis : BasisW} {evaluateBasis : List E → E} (hb : basis.Rel evaluateBasis) :
    Sim (Model.verifyWhir logN logInvRate target basis)
      (Verifier.verifyWhir logN logInvRate target' evaluateBasis) fun _ _ ↦ True := by
  unfold Model.verifyWhir Verifier.verifyWhir
  refine Sim.bind (Sim.liftOpt (R := fun c c' ↦ c = c' ∧ Whir.ladder logN logInvRate = some c) ?_)
    fun config config' ⟨hc, hl⟩ ↦ ?_
  · cases h : Whir.ladder logN logInvRate
    · exact .none
    · exact .some ⟨rfl, rfl⟩
  subst hc
  have hhead : ∀ l ∈ config.head?, l.fold = Whir.initialFold := by
    rcases config with _ | ⟨level, rest⟩
    · simp
    · intro l h
      cases h
      exact ladder_head_fold hl
  exact Sim.whirLevels hb config 0 (ladder_depth hl) (fun _ ↦ hhead) ⟨ht, rfl, rfl⟩

/-- **The stacked opening**, on related claims. -/
theorem Sim.verifyStackedOpening (stackLog logInvRate : ℕ) {claims : Array StackClaimW}
    {claims' : List Verifier.StackClaim} (hc : List.Forall₂ StackClaimW.Rel claims.toList claims') :
    Sim (Model.verifyStackedOpening stackLog logInvRate claims)
      (Verifier.verifyStackedOpening stackLog logInvRate claims') fun _ _ ↦ True := by
  unfold Model.verifyStackedOpening Verifier.verifyStackedOpening
  have hsize : claims.size = claims'.length := by
    rw [← hc.length_eq, Array.length_toList]
  refine Sim.bind (Sim.require (by rw [hsize, decide_eq_true_iff])) fun _ _ _ ↦ ?_
  refine Sim.bind Sim.sampleChallenge fun c c' hcc ↦ ?_
  have hs : (powers c claims.size).toList.map EW.toE = Verifier.powers c' claims'.length := by
    rw [toList_map_powers, hcc, hsize]
  refine Sim.verifyWhir ?_ (BasisW.rel_mk hs hc)
  rw [toE_dot, hs, Array.toList_map, List.map_map]
  congr 1
  clear hs hsize
  generalize claims.toList = l at hc ⊢
  induction hc with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ _ h.2 ih

end NativeVm.Equiv
