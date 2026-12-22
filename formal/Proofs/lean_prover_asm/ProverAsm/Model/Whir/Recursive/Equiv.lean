module

public import ProverAsm.Model.Whir.Recursive.Prover
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Pi

/-!
# The WHIR recursive prover's model is the specification's levels

`recursiveProver_eq`: the model's script (`recursiveProver`) is the specification's `levelsA`
from the level-`0` tables, for any lanes whose message, fold and finish are the specification's
round coefficients, fold and tables (`LanesSpec`), any glue chunk sizes, any running claim, and a
ladder that `Fits` the stack; `fits_of_ladder` gives `Fits` for `Whir.ladder`'s levels, and
`recursiveProver_openingLevels` the levels `openingFast` runs, from its weight and stack tables.

The rounds: `foldLoop_bind` (a level's `fold_rounds`), `tailLoop_bind` (the tail sumcheck) and
`level0Loop_bind` (level `0`'s lanes) are `sumcheckBy prodRound prodFold` on the tables `(w, p)`,
the continuations agreeing where the tables have the sizes the rounds leave. A level after its
rounds (`levelBody_final`, `levelBody_cons`) is the specification's (`afterFolds`) by the kernels'
lemmas: the commitment `ligeroCommitExt_eq`, the out-of-domain value `oodValue_eq`, the queries
`sampleQueriesOrdered_eq`, the glue `glueW_eq`.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Recursive

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

/-! ## Sizes -/

theorem size_foldPairsA (r : E) (t : Array E) : (foldPairsA r t).size = t.size / 2 := by
  simp [foldPairsA]

theorem two_pow_div_two {m : Nat} (h : 0 < m) : 2 ^ m / 2 = 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel]

theorem size_eqTable_foldl (z : List E) :
    ∀ out : Array E, (z.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) out).size =
      out.size * 2 ^ z.length := by
  induction z with
  | nil => intro out; simp
  | cons r z ih =>
    intro out
    rw [List.foldl_cons, ih]
    simp only [Array.size_append, Array.size_map, List.length_cons, Nat.pow_succ]
    ring

theorem size_eqTable (z : List E) : (eqTable z).size = 2 ^ z.length := by
  rw [eqTable, size_eqTable_foldl]; simp

theorem size_tensorA (ws : List K) : (tensorA ws).size = 2 ^ ws.length := by
  have key : ∀ v : Array K, (ws.foldl (fun v w ↦ v ++ v.map (· * w)) v).size = v.size * 2 ^ ws.length := by
    induction ws with
    | nil => intro v; simp
    | cons w ws ih =>
      intro v
      rw [List.foldl_cons, ih]
      simp only [Array.size_append, Array.size_map, List.length_cons, Nat.pow_succ]
      ring
  rw [tensorA, key]; simp

theorem size_queryTableA (m : Nat) (queries : List Nat) (ws : List E) :
    (queryTableA m queries ws).size = 2 ^ m := by
  unfold queryTableA
  generalize List.zip ws queries = l
  have key : ∀ (acc : Array E), acc.size = 2 ^ m →
      (l.foldl (fun acc wq ↦ Array.zipWith (fun a b ↦ a + wq.1 * ofK b) acc
        (tensorA ((List.range m).map fun c ↦ hatAt c wq.2))) acc).size = 2 ^ m := by
    induction l with
    | nil => intro acc h; exact h
    | cons wq l ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      simp [h, size_tensorA]
  exact key _ (by simp)

/-! ## The rounds -/

theorem sendMsg_eq (m : SumcheckMessage) : sendMsg m = Script.sendList [m.u0, m.u2] := rfl

/-- The message of `p` against `w` on the wire is the specification's round coefficients of
`(w, p)`. -/
theorem msgSum_wire (p w : Array E) (h : p.size = w.size) :
    [(msgSum p w).u0, (msgSum p w).u2] = wire none (prodRound (w, p)) := by
  rw [wire_prodRound]
  simp only [msgSum, Prod.fst_sum, Prod.snd_sum, pairTerms, h, List.cons.injEq, and_true]
  constructor
  · exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _

theorem sumcheckBy_nil {σ : Type} (round : σ → List E) (fold : σ → E → σ) (st : σ) :
    sumcheckBy round fold [] st = .ret ([], st) := rfl

theorem sumcheckBy_cons {σ : Type} (round : σ → List E) (fold : σ → E → σ) (mode : Option E)
    (modes : List (Option E)) (st : σ) :
    sumcheckBy round fold (mode :: modes) st =
      (Script.sendList (wire mode (round st))).bind fun _ ↦ Script.sampleE.bind fun c ↦
        (sumcheckBy round fold modes (fold st c)).bind fun r ↦ .ret (c :: r.1, r.2) := rfl

/-- The rounds' specification, continued with `g` of the tables left. -/
theorem sumcheck_succ_bind {β σ : Type} (round : σ → List E) (fold : σ → E → σ) (k : Nat) (st : σ)
    (g : σ → Script β) :
    (sumcheckBy round fold (List.replicate (k + 1) none) st).bind (fun r ↦ g r.2) =
      (Script.sendList (wire none (round st))).bind fun _ ↦ Script.sampleE.bind fun c ↦
        (sumcheckBy round fold (List.replicate k none) (fold st c)).bind fun r ↦ g r.2 := by
  rw [List.replicate_succ, sumcheckBy_cons, Script.bind_assoc]
  refine Script.bind_congr fun _ ↦ ?_
  show Script.sample _ = Script.sample _
  congr 1
  funext c
  simp only [Script.ret_bind]
  rw [Script.bind_assoc]
  rfl

/-- **`fold_rounds`' loop is the specification's rounds**, `left` of them from tables of `2^m`. -/
theorem foldLoop_bind {β : Type} (f : Array E × Array E × List E × E → Script β)
    (g : Array E × Array E → Script β) :
    ∀ left m (p w : Array E) msg claim rs, p.size = 2 ^ m → w.size = 2 ^ m → left ≤ m →
      (0 < left → msg = msgSum p w) →
      (∀ p' w' rs' c', p'.size = 2 ^ (m - left) → w'.size = 2 ^ (m - left) →
        f (p', w', rs', c') = g (w', p')) →
      (foldLoop left p w msg claim rs).bind f =
        (sumcheckBy prodRound prodFold (List.replicate left none) (w, p)).bind fun r ↦ g r.2
  | 0, m, p, w, msg, claim, rs, hp, hw, _, _, hfg => by
    show f (p, w, rs, claim) = g (w, p)
    exact hfg p w rs claim (by simpa using hp) (by simpa using hw)
  | left + 1, m, p, w, msg, claim, rs, hp, hw, hle, hmsg, hfg => by
    rw [sumcheck_succ_bind, ← msgSum_wire p w (by rw [hp, hw]), ← hmsg (by omega), ← sendMsg_eq]
    rw [foldLoop, Script.bind_assoc]
    refine Script.bind_congr fun _ ↦ ?_
    show Script.sample _ = Script.sample _
    congr 1
    funext r
    simp only [Script.ret_bind]
    have hm : 0 < m := by omega
    have hp' : (foldPairsA r p).size = 2 ^ (m - 1) := by rw [size_foldPairsA, hp, two_pow_div_two hm]
    have hw' : (foldPairsA r w).size = 2 ^ (m - 1) := by rw [size_foldPairsA, hw, two_pow_div_two hm]
    split
    · rename_i h0
      subst h0
      rw [foldLsb_eq, foldLsb_eq, Script.ret_bind, List.replicate_zero, sumcheckBy_nil,
        Script.ret_bind]
      exact hfg _ _ _ _ (by rw [hp']) (by rw [hw'])
    · rename_i h0
      rw [foldAndMsgLsb_eq]
      exact foldLoop_bind f g left (m - 1) _ _ _ _ _ hp' hw' (by omega) (fun _ ↦ rfl)
        fun p' w' rs' c' h1 h2 ↦ hfg p' w' rs' c' (by rw [h1]; congr 1; omega)
          (by rw [h2]; congr 1; omega)

theorem foldPairsA_two (r : E) (t : Array E) (h : t.size = 2) :
    foldPairsA r t = #[interp (t.getD 0 0) (t.getD 1 0) r] := by
  apply Array.ext
  · simp [foldPairsA, h]
  · intro i h1 _
    have hi : i = 0 := by simp [foldPairsA, h] at h1; omega
    subst hi
    simp [foldPairsA, interp_eq, Array.getD_eq_getD_getElem?, h]

/-- **The tail sumcheck's loop is the specification's rounds** on tables of `2^j`. -/
theorem tailLoop_bind {β : Type} (g : Script β) :
    ∀ j (f w : Array E) msg claim, f.size = 2 ^ j → w.size = 2 ^ j → (0 < j → msg = msgSum f w) →
      (tailLoop j f w msg claim).bind (fun _ ↦ g) =
        (sumcheckBy prodRound prodFold (List.replicate j none) (w, f)).bind fun _ ↦ g
  | 0, f, w, msg, claim, _, _, _ => rfl
  | j + 1, f, w, msg, claim, hf, hw, hmsg => by
    have hrhs := sumcheck_succ_bind prodRound prodFold j (w, f) fun _ ↦ g
    rw [hrhs, ← msgSum_wire f w (by rw [hf, hw]), ← hmsg (by omega), ← sendMsg_eq]
    rw [tailLoop, Script.bind_assoc]
    refine Script.bind_congr fun _ ↦ ?_
    show Script.sample _ = Script.sample _
    congr 1
    funext r
    simp only [Script.ret_bind]
    have hf' : (foldPairsA r f).size = 2 ^ j := by rw [size_foldPairsA, hf, two_pow_div_two (by omega)]; rfl
    have hw' : (foldPairsA r w).size = 2 ^ j := by rw [size_foldPairsA, hw, two_pow_div_two (by omega)]; rfl
    split
    · rename_i h2
      rw [foldAndMsgLsb_eq]
      exact tailLoop_bind g j _ _ _ _ hf' hw' fun _ ↦ rfl
    · rename_i h2
      have hj : j = 0 := by
        rcases Nat.eq_zero_or_pos j with h | h
        · exact h
        · exfalso; rw [hf] at h2; exact h2 (by
            calc 2 < 2 ^ 2 := by decide
              _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega))
      subst hj
      rw [← foldPairsA_two r f hf, ← foldPairsA_two r w hw]
      rfl

/-- What the lanes owe, on the states `inv` that the rounds reach: while the tables `tab st = (w, p)`
have more than `2^n` entries, their message on the wire and their fold are the specification's (and
the fold stays in `inv`); once they have `2^n`, their finish is the tables. -/
structure LanesSpec {σ : Type} (L : LaneRounds σ) (tab : σ → Array E × Array E) (inv : σ → Prop) (n : Nat) :
    Prop where
  message : ∀ st, inv st → 2 ^ n < (tab st).1.size →
    [(L.message st).u0, (L.message st).u2] = wire none (prodRound (tab st))
  fold : ∀ st r, inv st → 2 ^ n < (tab st).1.size → inv (L.fold st r) ∧ tab (L.fold st r) = prodFold (tab st) r
  finish : ∀ st, inv st → (tab st).1.size = 2 ^ n → L.finish st = ((tab st).2, (tab st).1)

/-- **Level `0`'s rounds on the lanes are the specification's rounds** on their tables. -/
theorem level0Loop_bind {σ β : Type} (L : LaneRounds σ) (tab : σ → Array E × Array E) (inv : σ → Prop)
    (n : Nat) (hL : LanesSpec L tab inv n) (f : σ × E × List E → Script β) (g : Array E × Array E → Script β) :
    ∀ k m st claim rs, inv st → (tab st).1.size = 2 ^ m → (tab st).2.size = 2 ^ m → n + k = m →
      (∀ st' c rs', inv st' → (tab st').1.size = 2 ^ (m - k) → (tab st').2.size = 2 ^ (m - k) →
        f (st', c, rs') = g (tab st')) →
      (level0Loop L k st claim rs).bind f =
        (sumcheckBy prodRound prodFold (List.replicate k none) (tab st)).bind fun r ↦ g r.2
  | 0, m, st, claim, rs, hi, h1, h2, _, hfg => by
    show f (st, claim, rs) = g (tab st)
    exact hfg st claim rs hi (by simpa using h1) (by simpa using h2)
  | k + 1, m, st, claim, rs, hi, h1, h2, hnk, hfg => by
    have hlt : 2 ^ n < (tab st).1.size := by rw [h1]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [sumcheck_succ_bind, ← hL.message st hi hlt, ← sendMsg_eq]
    rw [level0Loop, Script.bind_assoc]
    refine Script.bind_congr fun _ ↦ ?_
    show Script.sample _ = Script.sample _
    congr 1
    funext r
    simp only [Script.ret_bind]
    have hm : 0 < m := by omega
    obtain ⟨hi', hf⟩ := hL.fold st r hi hlt
    have h1' : (tab (L.fold st r)).1.size = 2 ^ (m - 1) := by
      rw [hf]; simp only [prodFold]; rw [size_foldPairsA, h1, two_pow_div_two hm]
    have h2' : (tab (L.fold st r)).2.size = 2 ^ (m - 1) := by
      rw [hf]; simp only [prodFold]; rw [size_foldPairsA, h2, two_pow_div_two hm]
    rw [← hf]
    exact level0Loop_bind L tab inv n hL f g k (m - 1) _ _ _ hi' h1' h2' (by omega)
      fun st' c rs' hi'' h1 h2 ↦ hfg st' c rs' hi'' (by rw [h1]; congr 1; omega) (by rw [h2]; congr 1; omega)

/-! ## A level after its rounds -/

/-- The specification's level after its rounds, `mu` the variables left. -/
def afterFolds (mu : Nat) (level : Whir.Level) (rest : List Whir.Level) (w p : Array E) :
    Script Unit :=
  let depth := mu + level.logInvRate
  match rest with
  | [] => do
    Script.sendList p.toList
    Script.grindBits Whir.queryGrindingBits
    let _ ← Script.follow (sampleQueries depth level.queries)
    let _ ← Script.queryS
    (foldRoundsA mu w p).bind fun _ ↦ .ret ()
  | next :: _ => do
    Script.commitS (levelWordFast (mu - next.fold) next.fold next.logInvRate p)
    let z ← Script.sampleN mu
    let e := eqTable z
    Script.sendE (dotA p e)
    Script.grindBits Whir.queryGrindingBits
    let queries ← Script.follow (sampleQueries depth level.queries)
    let lam ← Script.sampleE
    let _ ← Script.queryS
    levelsA mu rest (glueTablesA lam w [e, queryTableA mu queries (powers lam queries.length)]) p

theorem levelsA_cons (mu : Nat) (level : Whir.Level) (rest : List Whir.Level) (w p : Array E) :
    levelsA mu (level :: rest) w p =
      (foldRoundsA level.fold w p).bind fun wp ↦ afterFolds (mu - level.fold) level rest wp.1 wp.2 :=
  rfl

theorem levelBody_final (chunkOf : Nat → Nat) (nLanes : Nat) (first : Bool) (level : Whir.Level)
    (mu : Nat) (p w : Array E) (rs : List E) (claim : E)
    (next : Array E → Array E → List E → E → Nat → Script Unit)
    (hp : p.size = 2 ^ mu) (hw : w.size = 2 ^ mu) (hd : mu + level.logInvRate ≤ 64) :
    levelBody chunkOf nLanes first level [] p w rs claim (2 ^ (mu + level.logInvRate)) next =
      afterFolds mu level [] w p := by
  simp only [levelBody, afterFolds, Script.bind_eq, Script.pure_eq,
    sampleQueriesOrdered_eq _ _ hd]
  refine Script.bind_congr fun _ ↦ Script.bind_congr fun _ ↦ Script.bind_congr fun _ ↦
    Script.bind_congr fun _ ↦ ?_
  unfold tailSumcheck foldRoundsA
  rw [hp, Nat.log2_two_pow, roundMsgLsb_eq, Script.bind_assoc]
  exact tailLoop_bind _ mu p w _ _ hp hw fun _ ↦ rfl

theorem levelBody_cons (chunkOf : Nat → Nat) (nLanes : Nat) (first : Bool) (level nextLevel : Whir.Level)
    (rest : List Whir.Level) (mu : Nat) (p w : Array E) (rs : List E) (claim : E)
    (next : Array E → Array E → List E → E → Nat → Script Unit)
    (hp : p.size = 2 ^ mu) (hw : w.size = 2 ^ mu) (hd : mu + level.logInvRate ≤ 64)
    (hnext : ∀ w' rs' c', w'.size = 2 ^ mu →
      next p w' rs' c' (2 ^ (mu - nextLevel.fold + nextLevel.logInvRate)) =
        levelsA mu (nextLevel :: rest) w' p) :
    levelBody chunkOf nLanes first level (nextLevel :: rest) p w rs claim
        (2 ^ (mu + level.logInvRate)) next =
      afterFolds mu level (nextLevel :: rest) w p := by
  simp only [levelBody, afterFolds, Script.bind_eq, hp, Nat.log2_two_pow,
    sampleQueriesOrdered_eq _ _ hd, ligeroCommitExt_eq]
  refine Script.bind_congr fun _ ↦ Script.sampleN_bind_congr mu fun z hz ↦ ?_
  have he : (eqTable z).size = p.size := by rw [size_eqTable, hz, hp]
  rw [oodValue_eq p _ he]
  refine Script.bind_congr fun _ ↦ Script.bind_congr fun _ ↦ Script.bind_congr fun queries ↦
    Script.bind_congr fun lam ↦ Script.bind_congr fun rows ↦ ?_
  have hglue := glueW_eq w (chunkOf w.size) [eqTable z, queryTableA mu queries (powers lam queries.length)]
    lam (by
      intro T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · rw [he, hp, hw]
      · rw [size_queryTableA, hw])
  simp only [glue, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hglue ⊢
  rw [hglue]
  exact hnext _ _ _ (by rw [← hglue]; simp [glueW, hw])

/-! ## The levels -/

/-- The ladder fits a stack of `2^mu` cells: each level folds no more variables than remain, and
its queries' depth, the variables left after its folds plus its rate exponent, is at most `64`
bits. -/
def Fits : Nat → List Whir.Level → Prop
  | _, [] => True
  | mu, l :: rest => l.fold ≤ mu ∧ mu - l.fold + l.logInvRate ≤ 64 ∧ Fits (mu - l.fold) rest

/-- **The levels' loop after level `0` is the specification's levels.** -/
theorem levelLoop_eq (chunkOf : Nat → Nat) (nLanes : Nat) :
    ∀ (rest : List Whir.Level) (level : Whir.Level) (mu : Nat) (p w : Array E) (rs : List E)
      (claim : E), p.size = 2 ^ mu → w.size = 2 ^ mu → Fits mu (level :: rest) →
      levelLoop chunkOf nLanes (level :: rest) false p w rs claim
          (2 ^ (mu - level.fold + level.logInvRate)) =
        levelsA mu (level :: rest) w p
  | rest, level, mu, p, w, rs, claim, hp, hw, ⟨hfold, hdepth, hfit⟩ => by
    rw [levelsA_cons, foldRoundsA, Script.bind_assoc]
    show (foldRounds p w claim level.fold).bind _ = _
    unfold foldRounds
    rw [roundMsgLsb_eq]
    refine foldLoop_bind _ (fun wp ↦ afterFolds (mu - level.fold) level rest wp.1 wp.2) level.fold
      mu p w _ claim [] hp hw hfold (fun _ ↦ rfl) fun p' w' rs' c' h1 h2 ↦ ?_
    show levelBody chunkOf nLanes false level rest p' w' rs' c'
      (2 ^ (mu - level.fold + level.logInvRate)) (levelLoop chunkOf nLanes rest false) = _
    match rest, hfit with
    | [], _ => exact levelBody_final _ _ _ _ _ _ _ _ _ _ h1 h2 hdepth
    | nextLevel :: rest', hfit' =>
      exact levelBody_cons _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hdepth fun w'' rs'' c'' hw'' ↦
        levelLoop_eq chunkOf nLanes rest' nextLevel (mu - level.fold) p' w'' rs'' c'' h1 hw''
          hfit'

/-- **`recursive_prover_with_prepared_basis` is the specification's levels**: from lanes whose
rounds are the specification's on their tables `tab st0 = (w, p)` of `2^log_n` entries until level
`0`'s rounds leave `2^n` (`hn`), from a state `st0` in `inv`, for any target, committed lanes and
glue chunk sizes, over a ladder that fits the stack. -/
theorem recursiveProver_eq {σ : Type} (config : List Whir.Level) (logN : Nat) (L : LaneRounds σ)
    (tab : σ → Array E × Array E) (inv : σ → Prop) (n : Nat) (hL : LanesSpec L tab inv n) (st0 : σ)
    (hinv : inv st0) (hn : ∀ l ∈ config.head?, n + l.fold = logN) (target : E) (nLanes : Nat)
    (chunkOf : Nat → Nat) (h1 : (tab st0).1.size = 2 ^ logN) (h2 : (tab st0).2.size = 2 ^ logN)
    (hfit : Fits logN config) :
    recursiveProver config logN L st0 target nLanes chunkOf = levelsA logN config (tab st0).1 (tab st0).2 := by
  match config, hfit with
  | [], _ => rfl
  | level0 :: rest, ⟨hfold, hdepth, hfit'⟩ =>
    rw [levelsA_cons, foldRoundsA, Script.bind_assoc]
    show (level0Loop L level0.fold st0 target []).bind _ = _
    have hn0 := hn level0 rfl
    refine level0Loop_bind L tab inv n hL _ (fun wp ↦ afterFolds (logN - level0.fold) level0 rest wp.1 wp.2)
      level0.fold logN st0 target [] hinv h1 h2 hn0 fun st' c rs' hi' h1' h2' ↦ ?_
    show (match L.finish st' with
      | (p, w) => levelLoop chunkOf nLanes (level0 :: rest) true p w rs' c
          (2 ^ (logN - level0.fold + level0.logInvRate))) = _
    rw [hL.finish st' hi' (by rw [h1']; congr 1; omega)]
    show levelBody chunkOf nLanes true level0 rest (tab st').2 (tab st').1 rs' c
      (2 ^ (logN - level0.fold + level0.logInvRate)) (levelLoop chunkOf nLanes rest false) = _
    match rest, hfit' with
    | [], _ => exact levelBody_final _ _ _ _ _ _ _ _ _ _ h2' h1' hdepth
    | nextLevel :: rest', hfit'' =>
      exact levelBody_cons _ _ _ _ _ _ _ _ _ _ _ _ h2' h1' hdepth fun w'' rs'' c'' hw'' ↦
        levelLoop_eq chunkOf nLanes rest' nextLevel (logN - level0.fold) _ w'' rs'' c'' h2' hw''
          hfit''

/-! ## The ladder fits -/

/-- The geometry fits: `Fits` on the pairs (fold, rate exponent). -/
def FitsShape : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | mu, l :: rest => l.1 ≤ mu ∧ mu - l.1 + l.2 ≤ 64 ∧ FitsShape (mu - l.1) rest

theorem fits_zipWith : ∀ (mu : Nat) (geom : List (Nat × Nat)) (qs : List Nat), FitsShape mu geom →
    Fits mu (List.zipWith (fun (g : Nat × Nat) q ↦ (⟨g.1, g.2, q⟩ : Whir.Level)) geom qs)
  | _, [], _, _ => trivial
  | _, _ :: _, [], _ => trivial
  | _, _ :: geom, _ :: qs, ⟨h1, h2, h3⟩ => ⟨h1, h2, fits_zipWith _ geom qs h3⟩

/-- The later levels fit: each remaining variable count and rate exponent keep the depth, which
drops by one a level, within `64`. -/
theorem fitsShape_levelsFrom : ∀ fuel remaining prevFold prevRate reduction,
    reduction ≤ prevFold → remaining + prevRate + prevFold - reduction ≤ 64 →
    FitsShape remaining (Whir.levelsFrom fuel remaining prevFold prevRate reduction)
  | 0, _, _, _, _, _, _ => trivial
  | fuel + 1, remaining, prevFold, prevRate, reduction, hred, hb => by
    unfold Whir.levelsFrom
    split
    · trivial
    · rename_i hrem
      refine ⟨Nat.min_le_right _ _, ?_, fitsShape_levelsFrom fuel _ _ _ _ ?_ ?_⟩
      · simp only [Whir.subsequentFold]; omega
      · simp only [Whir.subsequentReduction, Whir.residualMaxLog, Whir.subsequentFold] at *; omega
      · simp only [Whir.subsequentReduction, Whir.residualMaxLog, Whir.subsequentFold] at *; omega

/-- **The ladder fits the stack.** -/
theorem fits_of_ladder (μ R : Nat) (config : List Whir.Level) (h : Whir.ladder μ R = some config) :
    Fits μ config := by
  unfold Whir.ladder at h
  split at h
  · rename_i hadm
    obtain ⟨hmin, hmax, hR1, hR4⟩ := hadm
    simp only at h
    split at h
    · cases h
      apply fits_zipWith
      unfold Whir.ladderShape
      simp only [Whir.minLogStack, Whir.maxLogStack, Whir.initialFold] at *
      refine ⟨by omega, by omega, fitsShape_levelsFrom _ _ _ _ _ ?_ ?_⟩
      · simp only [Whir.initialReduction]; omega
      · simp only [Whir.initialReduction]; omega
    · cases h
  · cases h

/-- **The recursive prover is `openingFast`'s levels**: on the ladder of a stack of `2^μ` cells at
rate exponent `R`, from lanes whose tables start as the weight table of the claims and the stack
table (`basisTableA`, `stackTableA`), as `openingFast` runs `levelsA`. -/
theorem recursiveProver_openingLevels {σ : Type} (μ R : Nat) (config : List Whir.Level)
    (hcfg : Whir.ladder μ R = some config) (stack : Array K) (scales : List E)
    (claims : List ClaimDesc) (L : LaneRounds σ) (tab : σ → Array E × Array E)
    (inv : σ → Prop) (n : Nat) (hL : LanesSpec L tab inv n) (st0 : σ) (hinv : inv st0)
    (hn : ∀ l ∈ config.head?, n + l.fold = μ)
    (htab : tab st0 = (basisTableA μ scales claims, stackTableA μ stack)) (target : E) (nLanes : Nat) (chunkOf : Nat → Nat) :
    recursiveProver config μ L st0 target nLanes chunkOf =
      levelsA μ config (basisTableA μ scales claims) (stackTableA μ stack) := by
  have h1 : (basisTableA μ scales claims).size = 2 ^ μ := by
    unfold basisTableA; split <;> simp
  have h2 : (stackTableA μ stack).size = 2 ^ μ := by simp [stackTableA]
  rw [recursiveProver_eq config μ L tab inv n hL st0 hinv hn target nLanes chunkOf (by rw [htab]; exact h1)
    (by rw [htab]; exact h2) (fits_of_ladder μ R config hcfg), htab]

end ProverAsm.Model.Whir.Recursive

end
