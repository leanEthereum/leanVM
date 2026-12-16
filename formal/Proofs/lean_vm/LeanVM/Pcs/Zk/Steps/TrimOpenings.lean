module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The openings of the Merkle-lazy opening are the verifier's

The Merkle-lazy environment (`driveLazy`, with `expectedOpening` for the stopped runs) answers
every query of the prover's moves with `expectedOpening` of the history before it
(`lazyProve_openings`): a query that counts is answered with the opening of the verifier's program,
which is the one that `whirOpenings` reads off the challenges sampled so far (`Asks`,
`asks_verifyWhir`), and a query that counts no more with `expectedOpening` itself.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec

/-! ## The openings a program asks -/

/-- **A program asks the openings of `whirOpenings`**: from commitments of the heights `heights`,
after the challenges `challenges` and `asked` openings, every opening it asks, of a commitment in
place and its positions read in that commitment's code, is the next that `whirOpenings` reads off
the challenges sampled so far. -/
def Asks {A : Type} (levels : List Level) : List Nat → List E → Nat → PcsProgram A → Prop
  | _, _, _, .ret _ => True
  | _, _, _, .fail => True
  | heights, challenges, asked, .read k => ∀ x, Asks levels heights challenges asked (k x)
  | heights, challenges, asked, .sample k =>
    ∀ c, Asks levels heights (challenges ++ [c]) asked (k c)
  | heights, challenges, asked, .grind _ k => Asks levels heights challenges asked k
  | heights, challenges, asked, .commit height _ _ k =>
    Asks levels (heights ++ [height]) challenges asked k
  | heights, challenges, asked, .query i positions _ k =>
    (∀ height, heights[i]? = some height →
      (i, positions.map (· % 2 ^ height)) =
        (whirOpenings 0 levels challenges).getD asked (0, [])) ∧
    ∀ rows, Asks levels heights challenges (asked + 1) (k rows)

/-- **`Asks`, with a condition on the end**: every opening the program asks is the next of
`whirOpenings`, and its value satisfies `post` with the heights, the challenges and the number of
openings it ends with. -/
def AsksP {A : Type} (levels : List Level) (post : A → List Nat → List E → Nat → Prop) :
    List Nat → List E → Nat → PcsProgram A → Prop
  | heights, challenges, asked, .ret a => post a heights challenges asked
  | _, _, _, .fail => True
  | heights, challenges, asked, .read k => ∀ x, AsksP levels post heights challenges asked (k x)
  | heights, challenges, asked, .sample k =>
    ∀ c, AsksP levels post heights (challenges ++ [c]) asked (k c)
  | heights, challenges, asked, .grind _ k => AsksP levels post heights challenges asked k
  | heights, challenges, asked, .commit height _ _ k =>
    AsksP levels post (heights ++ [height]) challenges asked k
  | heights, challenges, asked, .query i positions _ k =>
    (∀ height, heights[i]? = some height →
      (i, positions.map (· % 2 ^ height)) =
        (whirOpenings 0 levels challenges).getD asked (0, [])) ∧
    ∀ rows, AsksP levels post heights challenges (asked + 1) (k rows)

/-- **A piece of a program samples `R`**: from any heights, challenges and openings, it commits
and opens nothing, and ends with challenges extended by samples `xs` with `R a xs`, `a` its
value. -/
def Samples {A : Type} (levels : List Level) (R : A → List E → Prop) (P : PcsProgram A) : Prop :=
  ∀ heights challenges asked, AsksP levels (fun a heights' challenges' asked' ↦
    heights' = heights ∧ asked' = asked ∧ ∃ xs, challenges' = challenges ++ xs ∧ R a xs)
    heights challenges asked P

namespace AsksP

variable {levels : List Level} {A B : Type}

/-- `AsksP` is `Asks` with a condition on the end. -/
theorem asks : ∀ {P : PcsProgram A} {heights : List Nat} {challenges : List E} {asked : Nat}
    {post : A → List Nat → List E → Nat → Prop},
    AsksP levels post heights challenges asked P → Asks levels heights challenges asked P := by
  intro P
  induction P with
  | ret _ => intros; trivial
  | fail => intros; trivial
  | read k ih => intro _ _ _ _ h x; exact ih x (h x)
  | sample k ih => intro _ _ _ _ h c; exact ih c (h c)
  | grind _ k ih => intro _ _ _ _ h; exact ih h
  | commit _ _ _ k ih => intro _ _ _ _ h; exact ih h
  | query _ _ _ k ih => intro _ _ _ _ h; exact ⟨h.1, fun rows ↦ ih rows (h.2 rows)⟩

/-- **A program, then a continuation** that asks the openings from where the program ends. -/
theorem bind {post : A → List Nat → List E → Nat → Prop}
    {post' : B → List Nat → List E → Nat → Prop} {f : A → PcsProgram B}
    (hf : ∀ a heights challenges asked, post a heights challenges asked →
      AsksP levels post' heights challenges asked (f a)) :
    ∀ {P : PcsProgram A} {heights : List Nat} {challenges : List E} {asked : Nat},
      AsksP levels post heights challenges asked P →
      AsksP levels post' heights challenges asked (P >>= f) := by
  intro P
  induction P with
  | ret a => intro _ _ _ h; exact hf _ _ _ _ h
  | fail => intros; trivial
  | read k ih => intro _ _ _ h x; exact ih x (h x)
  | sample k ih => intro _ _ _ h c; exact ih c (h c)
  | grind _ k ih => intro _ _ _ h; exact ih h
  | commit _ _ _ k ih => intro _ _ _ h; exact ih h
  | query _ _ _ k ih => intro _ _ _ h; exact ⟨h.1, fun rows ↦ ih rows (h.2 rows)⟩

/-- **A piece that samples, then a continuation** from the challenges it sampled. -/
theorem bind_samples {R : A → List E → Prop} {P : PcsProgram A} (hP : Samples levels R P)
    {post : B → List Nat → List E → Nat → Prop} {f : A → PcsProgram B} {heights : List Nat}
    {challenges : List E} {asked : Nat}
    (hf : ∀ a xs, R a xs → AsksP levels post heights (challenges ++ xs) asked (f a)) :
    AsksP levels post heights challenges asked (P >>= f) := by
  refine bind (fun a heights' challenges' asked' h ↦ ?_) (hP heights challenges asked)
  obtain ⟨rfl, rfl, xs, rfl, hR⟩ := h
  exact hf a xs hR

end AsksP

/-! ### The pieces of the verifier's program -/

section Pieces

variable (levels : List Level)

/-- A read samples nothing. -/
theorem samples_readScalar :
    Samples levels (fun _ xs ↦ xs = []) (PcsProgram.lift VerifierProgram.readScalar) := by
  intro _ challenges _ _
  exact ⟨rfl, rfl, [], (List.append_nil challenges).symm, rfl⟩

/-- A sample samples its value. -/
theorem samples_sampleChallenge :
    Samples levels (fun c xs ↦ xs = [c]) (PcsProgram.lift VerifierProgram.sampleChallenge) := by
  intro _ challenges _ c
  exact ⟨rfl, rfl, [c], rfl, rfl⟩

/-- Reads sample nothing. -/
theorem samples_readScalars (n : Nat) :
    Samples levels (fun _ xs ↦ xs = []) (PcsProgram.lift (VerifierProgram.readScalars n)) := by
  induction n with
  | zero => intro _ challenges _; exact ⟨rfl, rfl, [], (List.append_nil challenges).symm, rfl⟩
  | succ n ih =>
    intro heights challenges asked
    rw [VerifierProgram.readScalars, Calls.lift_bind]
    refine AsksP.bind_samples (samples_readScalar levels) fun _ xs hxs ↦ ?_
    rw [Calls.lift_bind]
    refine AsksP.bind_samples ih fun _ ys hys ↦ ?_
    subst hxs hys
    exact ⟨rfl, rfl, [], by simp, rfl⟩

/-- `n` samples sample their values. -/
theorem samples_sampleChallenges (n : Nat) :
    Samples levels (fun cs xs ↦ xs = cs ∧ cs.length = n)
      (PcsProgram.lift (VerifierProgram.sampleChallenges n)) := by
  induction n with
  | zero => intro _ challenges _; exact ⟨rfl, rfl, [], (List.append_nil challenges).symm, rfl, rfl⟩
  | succ n ih =>
    intro heights challenges asked
    rw [VerifierProgram.sampleChallenges, Calls.lift_bind]
    refine AsksP.bind_samples (samples_sampleChallenge levels) fun c xs hxs ↦ ?_
    rw [Calls.lift_bind]
    refine AsksP.bind_samples ih fun cs ys ⟨hys, hlen⟩ ↦ ?_
    subst xs ys
    exact ⟨rfl, rfl, c :: cs, by simp, rfl, by simp [hlen]⟩

/-- A proof of work samples nothing. -/
theorem samples_grindProofOfWork (bits : Nat) :
    Samples levels (fun _ xs ↦ xs = [])
      (PcsProgram.lift (VerifierProgram.grindProofOfWork bits)) := by
  intro _ challenges _
  unfold VerifierProgram.grindProofOfWork
  split
  · exact ⟨rfl, rfl, [], (List.append_nil challenges).symm, rfl⟩
  · exact ⟨rfl, rfl, [], (List.append_nil challenges).symm, rfl⟩

/-- A check samples nothing. -/
theorem samples_require (p : Prop) [Decidable p] :
    Samples levels (fun _ xs ↦ xs = []) (PcsProgram.lift (VerifierProgram.require p)) := by
  intro _ challenges _
  unfold VerifierProgram.require
  split
  · exact ⟨rfl, rfl, [], (List.append_nil challenges).symm, rfl⟩
  · trivial

/-- A sumcheck of `k` plain rounds samples its `k` challenges. -/
theorem samples_sumcheck (k : Nat) (claim : E) :
    Samples levels (fun r xs ↦ xs = r.1 ∧ r.1.length = k)
      (PcsProgram.lift (sumcheck claim 3 (List.replicate k none))) := by
  induction k generalizing claim with
  | zero => intro _ challenges _; exact ⟨rfl, rfl, [], (List.append_nil challenges).symm, rfl, rfl⟩
  | succ k ih =>
    intro heights challenges asked
    rw [List.replicate_succ, sumcheck, Calls.lift_bind]
    refine AsksP.bind_samples (R := fun _ xs ↦ xs = []) ?_ fun _ xs hxs ↦ ?_
    · intro heights challenges asked
      rw [sumcheckRoundPoly, Calls.lift_bind]
      refine AsksP.bind_samples (samples_readScalar levels) fun _ ys hys ↦ ?_
      rw [Calls.lift_bind]
      refine AsksP.bind_samples (samples_readScalars levels _) fun _ zs hzs ↦ ?_
      subst ys zs
      exact ⟨rfl, rfl, [], by simp, rfl⟩
    · subst xs
      rw [Calls.lift_bind]
      refine AsksP.bind_samples (samples_sampleChallenge levels) fun c ys hys ↦ ?_
      rw [Calls.lift_bind]
      refine AsksP.bind_samples (ih _) fun ⟨point, final⟩ zs ⟨hzs, hlen⟩ ↦ ?_
      subst ys zs
      exact ⟨rfl, rfl, c :: point, by simp, rfl, by simp [hlen]⟩

/-- **The loop of `sampleQueries`** samples the challenges that `queryPositionsAux` reads, and
its positions are reduced. -/
theorem samples_sampleQueriesAux (depth fuel remaining : Nat) :
    Samples levels (fun positions xs ↦
      (∀ ext, queryPositionsAux depth fuel remaining (xs ++ ext) = (positions, ext)) ∧
        positions.map (· % 2 ^ depth) = positions)
      (PcsProgram.lift (sampleQueriesAux depth fuel remaining)) := by
  induction fuel generalizing remaining with
  | zero =>
    intro _ challenges _
    exact ⟨rfl, rfl, [], (List.append_nil challenges).symm, fun _ ↦ rfl, rfl⟩
  | succ fuel ih =>
    intro heights challenges asked
    rw [sampleQueriesAux]
    split
    · next h =>
      exact ⟨rfl, rfl, [], (List.append_nil challenges).symm,
        fun _ ↦ by simp [queryPositionsAux, h], rfl⟩
    · next h =>
      rw [Calls.lift_bind]
      refine AsksP.bind_samples (samples_sampleChallenge levels) fun c xs hxs ↦ ?_
      subst xs
      dsimp only
      rw [Calls.lift_bind]
      refine AsksP.bind_samples (ih _) fun rest ys ⟨hq, hmod⟩ ↦ ?_
      refine ⟨rfl, rfl, c :: ys, by simp, fun ext ↦ ?_, ?_⟩
      · simp only [queryPositionsAux, h, ↓reduceIte, List.cons_append, List.headD_cons,
          List.tail_cons, hq]
      · simp only [List.map_append, List.map_map, Function.comp_def, Nat.mod_mod, hmod]

/-- The rounds of a level sample `ε` and its `ℓ` fold challenges. -/
theorem samples_sumcheckRounds (level : Level) (stateOf : E → WhirState) :
    Samples levels (fun _ xs ↦ ∃ epsilon alphas, xs = epsilon :: alphas ∧
      alphas.length = level.fold) (sumcheckRounds level stateOf) := by
  intro heights challenges asked
  unfold LeanPcs.sumcheckRounds
  refine AsksP.bind_samples (samples_readScalar levels) fun _ xs hxs ↦ ?_
  refine AsksP.bind_samples (samples_sampleChallenge levels) fun epsilon ys hys ↦ ?_
  refine AsksP.bind_samples (samples_sumcheck levels _ _) fun ⟨alphas, _⟩ zs ⟨hzs, hlen⟩ ↦ ?_
  subst xs ys zs
  exact ⟨rfl, rfl, epsilon :: alphas, by simp, epsilon, alphas, rfl, hlen⟩

end Pieces

/-- The challenges of a level's rounds leave the stream after them. -/
theorem roundChallenges_rest (level : Level) (epsilon : E) {alphas : List E}
    (h : alphas.length = level.fold) (ys : List E) :
    (roundChallenges level (epsilon :: (alphas ++ ys))).rest = ys := by
  simp only [roundChallenges, List.tail_cons, ← h, List.drop_left]

/-- **The code switch of level `index`** opens level `index` as `whirOpenings` reads it off the
challenges after its rounds, commits the next level, and leaves the challenges after its own. -/
theorem asksP_codeSwitch (levels : List Level) (index : Nat) (level next : Level) (eqs : List E)
    (s : WhirState) {heights : List Nat} {challenges : List E}
    (hlen : heights.length = index + 1) (hheight : heights[index]? = some level.logDomain)
    (hopen : ∀ ys, (whirOpenings 0 levels (challenges ++ ys)).getD index (0, []) =
      (index, (switchChallenges level ys).queries)) :
    AsksP levels (fun _ heights' challenges' asked' ↦ heights' = heights ++ [next.logDomain] ∧
      asked' = index + 1 ∧ ∃ xs, challenges' = challenges ++ xs ∧
        ∀ ext, (switchChallenges level (xs ++ ext)).rest = ext)
      heights challenges index (codeSwitch index level next eqs s) := by
  unfold LeanPcs.codeSwitch
  refine AsksP.bind (post := fun _ heights' challenges' asked' ↦
    heights' = heights ++ [next.logDomain] ∧ challenges' = challenges ∧ asked' = index)
    (fun _ heights' challenges' asked' h ↦ ?_) ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine AsksP.bind_samples (samples_sampleChallenges levels _) fun oodPoint xs ⟨hxs, hood⟩ ↦ ?_
  refine AsksP.bind_samples (samples_sampleChallenges levels _) fun betas ys ⟨hys, hbetas⟩ ↦ ?_
  refine AsksP.bind_samples (samples_readScalar levels) fun _ zs hzs ↦ ?_
  refine AsksP.bind_samples (samples_grindProofOfWork levels _) fun _ ws hws ↦ ?_
  refine AsksP.bind_samples (samples_sampleQueriesAux levels _ _ _) fun queries qs ⟨hq, hmod⟩ ↦ ?_
  refine AsksP.bind_samples (samples_sampleChallenge levels) fun lam ls hls ↦ ?_
  subst xs ys zs ws ls
  have hswitch : ∀ ext, (switchChallenges level (oodPoint ++ (betas ++ (qs ++ ext)))).queries =
      queries ∧ (switchChallenges level (oodPoint ++ (betas ++ (qs ++ ext)))).rest = ext.tail := by
    intro ext
    have hdrop : (oodPoint ++ (betas ++ (qs ++ ext))).drop (level.logLaneLen + level.padLen) =
        qs ++ ext := by
      rw [← hood, ← hbetas, ← List.append_assoc, ← List.length_append, List.drop_left]
    refine ⟨?_, ?_⟩ <;> simp only [switchChallenges, hdrop, queryPositions, hq]
  refine ⟨fun height hh ↦ ?_, fun _ ↦ ⟨rfl, rfl, oodPoint ++ (betas ++ (qs ++ [lam])), ?_, ?_⟩⟩
  · rw [List.getElem?_append_left (by omega), hheight] at hh
    obtain rfl := Option.some.inj hh
    simp only [List.append_assoc, List.append_nil]
    rw [hmod, hopen, (hswitch [lam]).1]
  · simp only [List.append_assoc, List.append_nil]
  · intro ext
    simp only [List.append_assoc, List.cons_append]
    exact (hswitch (lam :: ext)).2

/-- **The base case of level `index`** opens level `index` as `whirOpenings` reads it off the
challenges after its rounds. -/
theorem asksP_baseCase (levels : List Level) (index : Nat) (level : Level) (eqs : List E)
    (s : WhirState) {heights : List Nat} {challenges : List E}
    (hheight : heights[index]? = some level.logDomain)
    (hopen : ∀ ys, (whirOpenings 0 levels (challenges ++ ys)).getD index (0, []) =
      (index, (baseChallenges level ys).queries)) :
    AsksP levels (fun _ _ _ _ ↦ True) heights challenges index (baseCase index level eqs s) := by
  unfold LeanPcs.baseCase
  refine AsksP.bind_samples (samples_readScalar levels) fun _ xs hxs ↦ ?_
  refine AsksP.bind_samples (samples_sampleChallenge levels) fun gammaStar ys hys ↦ ?_
  refine AsksP.bind_samples (samples_readScalars levels _) fun _ zs hzs ↦ ?_
  refine AsksP.bind_samples (samples_grindProofOfWork levels _) fun _ ws hws ↦ ?_
  refine AsksP.bind_samples (samples_sampleQueriesAux levels _ _ _) fun queries qs ⟨hq, hmod⟩ ↦ ?_
  refine AsksP.bind_samples (samples_sumcheck levels _ _) fun ⟨tail, _⟩ ts ⟨hts, _⟩ ↦ ?_
  refine AsksP.bind_samples (samples_require levels _) fun _ rs hrs ↦ ?_
  subst xs ys zs ws ts rs
  refine ⟨fun height hh ↦ ?_, fun _ ↦ trivial⟩
  obtain rfl := Option.some.inj (hheight.symm.trans hh)
  have hbase : (baseChallenges level (gammaStar :: (qs ++ tail))).queries = queries := by
    simp only [baseChallenges, List.tail_cons, queryPositions, hq]
  simp only [List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
  rw [hmod, hopen, hbase]

/-- **The levels from level `index` ask the openings of `whirOpenings`**, after the challenges
`pre` and `index` openings, level `index` committed as commitment `index`, when the openings that
`whirOpenings` reads off `pre` and the challenges after it are, from the `index`-th on, those it
reads off the challenges after `pre` from level `index` on. -/
theorem asksP_whirLevels (levels : List Level) (rest : List Level) :
    ∀ (level : Level) (index : Nat) (stateOf : E → WhirState) (heights : List Nat)
      (pre : List E), heights.length = index + 1 → heights[index]? = some level.logDomain →
      (∀ ext j, (whirOpenings 0 levels (pre ++ ext)).getD (index + j) (0, []) =
        (whirOpenings index (level :: rest) ext).getD j (0, [])) →
      AsksP levels (fun _ _ _ _ ↦ True) heights pre index
        (whirLevels index (level :: rest) stateOf) := by
  induction rest with
  | nil =>
    intro level index stateOf heights pre _ hheight hw
    unfold LeanPcs.whirLevels
    refine AsksP.bind_samples (samples_sumcheckRounds levels level stateOf)
      fun ⟨eqs, s⟩ xs ⟨epsilon, alphas, hxs, halphas⟩ ↦ ?_
    subst hxs
    refine AsksP.bind (fun _ _ _ _ _ ↦ trivial)
      (asksP_baseCase levels index level eqs s hheight fun ys ↦ ?_)
    have h := hw (epsilon :: (alphas ++ ys)) 0
    simp only [whirOpenings, List.getD_cons_zero, Nat.add_zero,
      roundChallenges_rest level epsilon halphas] at h
    simpa only [List.append_assoc, List.cons_append] using h
  | cons next rest ih =>
    intro level index stateOf heights pre hlen hheight hw
    unfold LeanPcs.whirLevels
    refine AsksP.bind_samples (samples_sumcheckRounds levels level stateOf)
      fun ⟨eqs, s⟩ xs ⟨epsilon, alphas, hxs, halphas⟩ ↦ ?_
    subst hxs
    refine AsksP.bind ?_ (asksP_codeSwitch levels index level next eqs s hlen hheight fun ys ↦ ?_)
    · rintro ⟨s', _⟩ heights' challenges' asked' ⟨rfl, rfl, xs, rfl, hrest⟩
      refine AsksP.bind (fun _ _ _ _ _ ↦ trivial) (ih next (index + 1) (fun _ ↦ s') _ _
        (by simp [hlen]) (by rw [List.getElem?_append_right (by omega), hlen]; simp)
        fun ext j ↦ ?_)
      have h := hw (epsilon :: (alphas ++ (xs ++ ext))) (j + 1)
      simp only [whirOpenings, List.getD_cons_succ, roundChallenges_rest level epsilon halphas,
        hrest] at h
      rw [show index + 1 + j = index + (j + 1) by omega]
      simpa only [List.append_assoc, List.cons_append] using h
    · have h := hw (epsilon :: (alphas ++ ys)) 0
      simp only [whirOpenings, List.getD_cons_zero, Nat.add_zero,
        roundChallenges_rest level epsilon halphas] at h
      simpa only [List.append_assoc, List.cons_append] using h

/-- **The verifier's program asks the openings of `whirOpenings`**, from the commitment of level
`0`: the positions it samples for level `i` are those that `whirOpenings` reads off its challenges,
and it opens level `i` as commitment `i`. -/
theorem asks_verifyWhir (first : Level) (rest : List Level) (claims : List (List E × E)) :
    Asks (A := List (List E)) (first :: rest) [first.logDomain] [] 0
      (verifyWhir (first :: rest) claims) :=
  (asksP_whirLevels (first :: rest) rest first 0 _ [first.logDomain] [] rfl rfl
    fun ext j ↦ by rw [List.nil_append, Nat.zero_add]).asks

/-! ## The history's openings -/

/-- **Every query of a history is answered with `expectedOpening`** of the history before it. -/
def Openings (levels : List Level) (heard : History) : Prop :=
  ∀ before opening, before ++ [⟨.query, opening⟩] <+: heard →
    opening = expectedOpening levels before

/-- The empty history has no query. -/
theorem openings_nil (levels : List Level) : Openings levels [] := by
  intro before opening h
  have := List.prefix_nil.mp h
  simp at this

/-- A move that is not a query keeps the openings. -/
theorem Openings.snoc {levels : List Level} {heard : History} (h : Openings levels heard)
    (q : Move Unit) (r : q.Answer) (hq : q ≠ .query) : Openings levels (heard ++ [⟨q, r⟩]) := by
  intro before opening hpre
  rcases List.prefix_concat_iff.mp hpre with heq | hpre
  · have := (List.append_inj' heq rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact absurd (congrArg Sigma.fst this).symm hq
  · exact h before opening hpre

/-- A query answered with `expectedOpening` keeps the openings. -/
theorem Openings.snoc_query {levels : List Level} {heard : History} (h : Openings levels heard)
    (opening : Nat × List Nat) (ho : opening = expectedOpening levels heard) :
    Openings levels (heard ++ [⟨.query, opening⟩]) := by
  intro before opening' hpre
  rcases List.prefix_concat_iff.mp hpre with heq | hpre
  · obtain ⟨h1, h2⟩ := List.append_inj' heq rfl
    simp only [List.cons.injEq, and_true] at h2
    cases h2
    rw [h1]
    exact ho
  · exact h before opening' hpre

/-- A move that is not a query adds no opening to the history's. -/
theorem openingsOf_append_of_ne (heard : History) (q : Move Unit) (r : q.Answer)
    (hq : q ≠ .query) : openingsOf (heard ++ [⟨q, r⟩]) = openingsOf heard := by
  cases q <;> simp_all [openingsOf, List.filterMap_append]

/-- A query adds its opening to the history's. -/
theorem openingsOf_append_query (heard : History) (opening : Nat × List Nat) :
    openingsOf (heard ++ [⟨.query, opening⟩]) = openingsOf heard ++ [opening] := by
  simp [openingsOf, List.filterMap_append]

/-- A move that is not a sample adds no challenge to the history's. -/
theorem challengesOf_append_of_ne (heard : History) (q : Move Unit) (r : q.Answer)
    (hq : q ≠ .sample) : challengesOf (heard ++ [⟨q, r⟩]) = challengesOf heard := by
  cases q <;> simp_all [challengesOf, List.filterMap_append]

/-- A sample adds its challenge to the history's. -/
theorem challengesOf_append_sample (heard : History) (c : E) :
    challengesOf (heard ++ [⟨.sample, c⟩]) = challengesOf heard ++ [c] := by
  simp [challengesOf, List.filterMap_append]

/-! ## The Merkle-lazy environment -/

section Driver

variable {A : Type} (levels : List Level) (fuel : Nat)

/-- **What the program left to a driver asks**: while an opening awaits its rows, what follows
them; otherwise the program. -/
def DAsks (d : LazyDriver A) : Prop :=
  if d.awaiting then
    ∃ i ps c k, d.program = .query i ps c k ∧
      ∀ rows, Asks levels (d.trees.map (·.1.height)) (challengesOf d.heard)
        (openingsOf d.heard).length (k rows)
  else Asks levels (d.trees.map (·.1.height)) (challengesOf d.heard)
    (openingsOf d.heard).length d.program

/-- `DAsks` while no opening awaits its rows. -/
theorem dasks_of_not_awaiting {d : LazyDriver A} (ha : d.awaiting = false) :
    DAsks levels d ↔ Asks levels (d.trees.map (·.1.height)) (challengesOf d.heard)
      (openingsOf d.heard).length d.program := by
  simp [DAsks, ha]

/-- `DAsks` while an opening awaits its rows. -/
theorem dasks_of_awaiting {d : LazyDriver A} (ha : d.awaiting = true) :
    DAsks levels d ↔ ∃ i ps c k, d.program = .query i ps c k ∧
      ∀ rows, Asks levels (d.trees.map (·.1.height)) (challengesOf d.heard)
        (openingsOf d.heard).length (k rows) := by
  simp [DAsks, ha]

/-- **The driver's state answers as the verifier**: the queries of its history are answered with
`expectedOpening`, and its program, while its moves count, asks the openings of `whirOpenings`. -/
structure OpOK (d : LazyDriver A) : Prop where
  openings : Openings levels d.heard
  asks : d.stopped = false → DAsks levels d

/-- A stopped state that hears a move that is not a query answers as the verifier. -/
theorem opOK_stop {d : LazyDriver A} (h : OpOK levels d) (q : Move Unit) (r : q.Answer)
    (hq : q ≠ .query) : OpOK levels (d.stop.hear q r) :=
  ⟨h.openings.snoc q r hq, fun hs ↦ by cases hs⟩

/-- A stopped state that hears a query answered with `expectedOpening` answers as the
verifier. -/
theorem opOK_stop_query {d : LazyDriver A} (h : OpOK levels d) :
    OpOK levels (d.stop.hear .query (expectedOpening levels d.heard)) :=
  ⟨h.openings.snoc_query _ rfl, fun hs ↦ by cases hs⟩

/-- A value of `pure a` is `a`. -/
theorem mem_support_pure' {α : Type} {a z : α}
    (h : z ∈ support (pure a : OracleComp LSpec α)) : z = a := by
  simpa using h

/-- A value of a bind is one of its continuation, from a value of its first part. -/
theorem mem_support_bind' {α β : Type} {X : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {z : β} (h : z ∈ support (X >>= f)) : ∃ x, x ∈ support X ∧ z ∈ support (f x) :=
  (mem_support_bind_iff _ _ _).mp h

/-- `Asks` at equal heights, challenges and openings. -/
theorem asks_congr {heights heights' : List Nat} {challenges challenges' : List E}
    {asked asked' : Nat} {P : PcsProgram A} (hh : heights' = heights)
    (hc : challenges' = challenges) (hn : asked' = asked)
    (h : Asks levels heights challenges asked P) : Asks levels heights' challenges' asked' P := by
  subst hh hc hn
  exact h

/-- A move that is not a query keeps the number of openings. -/
theorem length_openingsOf_append_of_ne (heard : History) (q : Move Unit) (r : q.Answer)
    (hq : q ≠ .query) : (openingsOf (heard ++ [⟨q, r⟩])).length = (openingsOf heard).length := by
  rw [openingsOf_append_of_ne heard q r hq]

/-- A query is one more opening. -/
theorem length_openingsOf_append_query (heard : History) (opening : Nat × List Nat) :
    (openingsOf (heard ++ [⟨.query, opening⟩])).length = (openingsOf heard).length + 1 := by
  rw [openingsOf_append_query, List.length_append]
  rfl

/-- The move `send` keeps the driver's state answering as the verifier. -/
theorem drive_opOK_send (x : E) (d : LazyDriver A) (hd : OpOK levels d)
    {z : Unit × LazyDriver A}
    (hz : z ∈ support ((driveLazy lazyOps fuel (expectedOpening levels) (.send x)).run d)) :
    OpOK levels z.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · next _ _ _ k hs ha hp =>
    obtain ⟨sp, -, hz⟩ := mem_support_bind' hz
    obtain rfl := mem_support_pure' hz
    have h := (dasks_of_not_awaiting levels ha).mp (hd.asks hs)
    rw [hp] at h
    exact ⟨hd.openings.snoc _ _ (by simp), fun _ ↦ (dasks_of_not_awaiting levels (by exact ha)).mpr
      (asks_congr levels rfl (challengesOf_append_of_ne _ (.send x) () (by simp))
        (length_openingsOf_append_of_ne _ (.send x) () (by simp)) (h x))⟩
  · obtain rfl := mem_support_pure' hz
    exact opOK_stop levels hd _ _ (by simp)

/-- The move `sample` keeps the driver's state answering as the verifier. -/
theorem drive_opOK_sample (d : LazyDriver A) (hd : OpOK levels d) {z : E × LazyDriver A}
    (hz : z ∈ support ((driveLazy lazyOps fuel (expectedOpening levels) .sample).run d)) :
    OpOK levels z.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · next _ _ _ k hs ha hp =>
    obtain ⟨⟨c, sp⟩, -, hz⟩ := mem_support_bind' hz
    obtain rfl := mem_support_pure' hz
    have h := (dasks_of_not_awaiting levels ha).mp (hd.asks hs)
    rw [hp] at h
    exact ⟨hd.openings.snoc _ _ (by simp), fun _ ↦ (dasks_of_not_awaiting levels (by exact ha)).mpr
      (asks_congr levels rfl (challengesOf_append_sample _ c)
        (length_openingsOf_append_of_ne _ .sample c (by simp)) (h c))⟩
  · obtain rfl := mem_support_pure' hz
    exact opOK_stop levels hd _ _ (by simp)

/-- The move `grind` keeps the driver's state answering as the verifier. -/
theorem drive_opOK_grind (d : LazyDriver A) (hd : OpOK levels d) {z : Unit × LazyDriver A}
    (hz : z ∈ support ((driveLazy lazyOps fuel (expectedOpening levels) .grind).run d)) :
    OpOK levels z.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · next _ _ _ bits k hs ha hp =>
    obtain ⟨res, -, hz⟩ := mem_support_bind' hz
    rcases res with _ | n
    · obtain rfl := mem_support_pure' hz
      exact ⟨hd.openings.snoc _ _ (by simp), fun hs' ↦ by cases hs'⟩
    · obtain ⟨⟨l, sp⟩, -, hz⟩ := mem_support_bind' hz
      obtain rfl := mem_support_pure' hz
      have h := (dasks_of_not_awaiting levels ha).mp (hd.asks hs)
      rw [hp] at h
      exact ⟨hd.openings.snoc _ _ (by simp), fun _ ↦
        (dasks_of_not_awaiting levels (by exact ha)).mpr
        (asks_congr levels rfl (challengesOf_append_of_ne _ .grind () (by simp))
          (length_openingsOf_append_of_ne _ .grind () (by simp)) h)⟩
  · obtain rfl := mem_support_pure' hz
    exact opOK_stop levels hd _ _ (by simp)

/-- The move `commit` keeps the driver's state answering as the verifier. -/
theorem drive_opOK_commit (word : Word) (d : LazyDriver A) (hd : OpOK levels d)
    {z : Unit × LazyDriver A}
    (hz : z ∈ support ((driveLazy lazyOps fuel (expectedOpening levels) (.commit word)).run d)) :
    OpOK levels z.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · next _ _ _ height w row k hs ha hp =>
    obtain ⟨_, -, hz⟩ := mem_support_bind' hz
    obtain ⟨lv, -, hz⟩ := mem_support_bind' hz
    obtain ⟨sp0, -, hz⟩ := mem_support_bind' hz
    obtain ⟨sp1, -, hz⟩ := mem_support_bind' hz
    obtain rfl := mem_support_pure' hz
    have h := (dasks_of_not_awaiting levels ha).mp (hd.asks hs)
    rw [hp] at h
    exact ⟨hd.openings.snoc _ _ (by simp), fun _ ↦ (dasks_of_not_awaiting levels (by exact ha)).mpr
      (asks_congr levels (List.map_append ..)
        (challengesOf_append_of_ne _ (.commit ()) () (by simp))
        (length_openingsOf_append_of_ne _ (.commit ()) () (by simp)) h)⟩
  · obtain rfl := mem_support_pure' hz
    exact opOK_stop levels hd _ _ (by simp)

/-- The move `query` is answered with `expectedOpening`: the opening of the verifier's program
while the moves count, `expectedOpening` itself after. -/
theorem drive_opOK_query (d : LazyDriver A) (hd : OpOK levels d)
    {z : (Nat × List Nat) × LazyDriver A}
    (hz : z ∈ support ((driveLazy lazyOps fuel (expectedOpening levels) .query).run d)) :
    OpOK levels z.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · next _ _ _ i ps c k hs ha hp =>
    have h := (dasks_of_not_awaiting levels ha).mp (hd.asks hs)
    rw [hp] at h
    split at hz
    · obtain rfl := mem_support_pure' hz
      exact opOK_stop_query levels hd
    · next tree row htree =>
      obtain rfl := mem_support_pure' hz
      have hopen : (i, ps.map (· % 2 ^ tree.height)) = expectedOpening levels d.heard :=
        h.1 tree.height (by rw [List.getElem?_map, htree]; rfl)
      exact ⟨hd.openings.snoc_query _ hopen, fun _ ↦ (dasks_of_awaiting levels (by rfl)).mpr
        ⟨i, ps, c, k, hp, fun rows ↦ asks_congr levels rfl
          (challengesOf_append_of_ne _ .query _ (by simp))
          (length_openingsOf_append_query _ _) (h.2 rows)⟩⟩
  · obtain rfl := mem_support_pure' hz
    exact opOK_stop_query levels hd

/-- The move `rows` keeps the driver's state answering as the verifier. -/
theorem drive_opOK_rows (opened : List (List K)) (d : LazyDriver A) (hd : OpOK levels d)
    {z : Unit × LazyDriver A}
    (hz : z ∈ support ((driveLazy lazyOps fuel (expectedOpening levels) (.rows opened)).run d)) :
    OpOK levels z.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · next _ _ _ i ps c k hs ha hp =>
    obtain ⟨i', ps', c', k', hp', h⟩ := (dasks_of_awaiting levels ha).mp (hd.asks hs)
    rw [hp] at hp'
    cases hp'
    split at hz
    · obtain rfl := mem_support_pure' hz
      exact opOK_stop levels hd _ _ (by simp)
    · obtain ⟨_, -, hz⟩ := mem_support_bind' hz
      obtain rfl := mem_support_pure' hz
      exact ⟨hd.openings.snoc _ _ (by simp), fun _ ↦ (dasks_of_not_awaiting levels (by rfl)).mpr
        (asks_congr levels rfl (challengesOf_append_of_ne _ (.rows opened) () (by simp))
          (length_openingsOf_append_of_ne _ (.rows opened) () (by simp)) (h opened))⟩
  · obtain rfl := mem_support_pure' hz
    exact opOK_stop levels hd _ _ (by simp)

/-- **A move of the Merkle-lazy environment keeps the driver's state answering as the
verifier.** -/
theorem drive_opOK (q : Move Word) (d : LazyDriver A) (hd : OpOK levels d)
    {z : q.Answer × LazyDriver A}
    (hz : z ∈ support ((driveLazy lazyOps fuel (expectedOpening levels) q).run d)) :
    OpOK levels z.2 := by
  cases q with
  | send x => exact drive_opOK_send levels fuel x d hd hz
  | sample => exact drive_opOK_sample levels fuel d hd hz
  | grind => exact drive_opOK_grind levels fuel d hd hz
  | commit word => exact drive_opOK_commit levels fuel word d hd hz
  | query => exact drive_opOK_query levels fuel d hd hz
  | rows opened => exact drive_opOK_rows levels fuel opened d hd hz

/-- **The Merkle-lazy environment answers as the verifier** along a script's moves. -/
theorem interp_opOK {α : Type} (c : Rpm.Free (Move Word) Move.Answer α) :
    ∀ (d : LazyDriver A), OpOK levels d →
      ∀ z ∈ support ((c.interp (driveLazy lazyOps fuel (expectedOpening levels))).run d),
        OpOK levels z.2 := by
  induction c with
  | pure a =>
    intro d hd z hz
    obtain rfl := mem_support_pure' (a := (a, d)) hz
    exact hd
  | query q k ih =>
    intro d hd z hz
    rw [Rpm.Free.interp_query, StateT.run_bind] at hz
    obtain ⟨y, hy, hz⟩ := mem_support_bind' hz
    exact ih y.1 y.2 (drive_opOK levels fuel q d hd hy) z hz

end Driver

/-- **Every query of a Merkle-lazy opening is answered with `expectedOpening`** of the history
before it. -/
theorem lazyProve_openings {shape : Shape} {first : Level}
    {rest : List Level} (hl : ladder shape.n shape.logInvRate = some (first :: rest))
    (commitment : Commitment) (claim : PcsClaim shape.n) (firstLevels : Array (Array Digest256))
    (usedWords : List E × List E → Vector K (2 ^ shape.n)) {z : Option Proof × ProveView}
    (hz : z ∈ support (lazyProve lazyOps shape commitment claim firstLevels none usedWords)) :
    Openings (first :: rest) z.2.heard := by
  unfold lazyProve at hz
  simp only [Option.mapM_none, pure_bind, hl] at hz
  obtain ⟨ood, -, hz⟩ := mem_support_bind' hz
  obtain ⟨seed, -, hz⟩ := mem_support_bind' hz
  obtain ⟨coins, -, hz⟩ := mem_support_bind' hz
  obtain ⟨u, -, hz⟩ := mem_support_bind' hz
  obtain ⟨⟨a, driver⟩, hdr, hz⟩ := mem_support_bind' hz
  have hok := interp_opOK (first :: rest) proverFuel _ _
    ⟨openings_nil _, fun _ ↦ (dasks_of_not_awaiting _ (by rfl)).mpr
      (asks_verifyWhir first rest _)⟩ _ hdr
  dsimp only at hz
  split at hz
  · obtain rfl := mem_support_pure' hz
    exact hok.openings
  · obtain ⟨res, -, hz⟩ := mem_support_bind' hz
    split at hz <;>
    · obtain rfl := mem_support_pure' hz
      exact hok.openings


end LeanPcs.Zk

end
