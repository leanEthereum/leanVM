module

public import LeanVM.Protocol.Whir.Complete.Levels
public import LeanVM.Protocol.Whir.Complete.Opening
public import Spec.Schemes.LeanPcsProver
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Prover.WhirTables
import LeanVM.Prover.Mle
import LeanVM.Prover.Ntt
import LeanVM.Prover.Assemble

/-!
# The honest opening follows the verifier's program

`follows_verifyWhir`: on a valid shape, the honest prover's program of the opening
(`LeanPcs.Prover.proveWhir`) follows the verifier's (`verifyWhir`) from the commitment of level
`0`, for the claim and the out-of-domain claim that hold of the words: every round polynomial,
every out-of-domain value, every opening and the terminal check pass, whatever the challenges.

The levels are leanVM's with a proof of work before each fold challenge, so the proof is
leanVM's (`LeanVM.Protocol.Whir.Complete`): the fold rounds with their grinds
(`follows_groundFoldRounds`), the levels from leanVM's invariant `LevelInv` (`follows_levelsA`),
and the invariant at level `0` from the two batched claims (`follows_verifyWhir`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd LeanVM.Prover
  LeanVM.Prover.Enc Finset

/-! ## The fold rounds -/

/-- **The fold rounds follow the verifier's**: from the claim `⟨w, g⟩` on tables of `2^n · M`
entries, `n` rounds, each with its grind, end at the tables folded at the challenges, the claim
their pairing. -/
theorem follows_groundFoldRounds (bits : ℕ) (cs : Commits) : ∀ (n M : ℕ) (w g : Array E),
    w.size = 2 ^ n * M → g.size = 2 ^ n * M →
    Follows (fun cs' (a : Array E × Array E) (b : List E × E) ↦ cs' = cs ∧ b.1.length = n ∧
        a = (foldAllA b.1 w, foldAllA b.1 g) ∧
        b.2 = dot (foldAllA b.1 w).toList (foldAllA b.1 g).toList)
      (Prover.groundFoldRounds bits n w g) (foldRounds bits n (dot w.toList g.toList)) cs
  | 0, M, w, g, _, _ => by
    simp [Prover.groundFoldRounds, foldRounds, Follows, foldAllA]
  | n + 1, M, w, g, hw, hg => by
    unfold Prover.groundFoldRounds foldRounds
    rw [prodRound_eq w g (by rw [hw, hg])]
    have hgrind : Follows (fun cs' (_ : Unit) (_ : Unit) ↦ cs' = cs) (Script.grindBits bits)
        (VerifierProgram.grindProofOfWork bits) cs := Follows.grindBits_grindP bits cs
    simp only [wire, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      sumcheckRoundPoly, VerifierProgram.bind_eq, VerifierProgram.pure_eq, Script.sendList,
      Script.sampleE, VerifierProgram.readScalar, VerifierProgram.readScalars,
      VerifierProgram.sampleChallenge, Script.bind_eq, Script.bind, VerifierProgram.bind]
    refine Follows.bind (fun cs₁ _ _ h ↦ ?_) _ _ _ hgrind
    subst h
    intro c
    have hW : w.toList.length = g.toList.length := by simp [hw, hg]
    have hE : Even w.toList.length := by
      simp only [Array.length_toList, hw, pow_succ]
      exact ⟨2 ^ n * M, by ring⟩
    have hpoly := polyEval_roundQuad c w.toList g.toList hW hE
    simp only [roundQuad] at hpoly
    beta_reduce
    rw [hpoly, ← toList_foldPairsA, ← toList_foldPairsA]
    simp only [prodFold]
    have hs : ∀ t : Array E, t.size = 2 ^ (n + 1) * M → (foldPairsA c t).size = 2 ^ n * M :=
      fun t ht ↦ by
        simp only [foldPairsA, Array.size_ofFn, ht, pow_succ]
        rw [mul_comm (2 ^ n) 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [← Script.bind_ret (Prover.groundFoldRounds bits n (foldPairsA c w) (foldPairsA c g))]
    refine Follows.bind (fun cs₂ a b h ↦ ?_) _ _ _
      (follows_groundFoldRounds bits cs₁ n M (foldPairsA c w) (foldPairsA c g) (hs w hw)
        (hs g hg))
    obtain ⟨rfl, hl, hab, hb⟩ := h
    refine ⟨rfl, by simp [hl], ?_, ?_⟩
    all_goals simp only [hab, hb, foldAllA, List.foldl_cons]

/-! ## The levels -/

/-- The ladder's arithmetic the honest levels use: each level folds at most its variables, and
at most `30` variables are left after its folds. -/
def ladderOK : ℕ → List Level → Bool
  | _, [] => false
  | mu, [level] => decide (level.whir.fold ≤ mu) && decide (mu - level.whir.fold ≤ 30)
  | mu, level :: next :: rest => decide (level.whir.fold ≤ mu) &&
      decide (mu - level.whir.fold ≤ 30) && ladderOK (mu - level.whir.fold) (next :: rest)

/-- A ladder whose head level is valid has a fold within the budget and a remainder below 31. -/
theorem ladderOK_cons {mu : ℕ} {l : Level} {r : List Level} (h : ladderOK mu (l :: r) = true) :
    l.whir.fold ≤ mu ∧ mu - l.whir.fold ≤ 30 := by
  cases r with
  | nil => simp only [ladderOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  | cons n r =>
    simp only [ladderOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

/-- **The honest levels follow the verifier's**, from leanVM's invariant of a level. -/
theorem follows_levelsA (μ lf : ℕ) (B : List E → E) :
    ∀ (levels : List Level) (index mu : ℕ) (w p : Array E) (sv : WhirState) (cs : Commits)
      (word : Word) (width : ℕ), ladderOK mu levels = true → cs.length = index + 1 →
      (∀ level ∈ levels.head?,
        cs[index]? = some (mu - level.whir.fold + level.whir.logInvRate, width, word) ∧
        LevelInv μ lf B (mu - level.whir.fold) level.whir.fold
          (2 ^ (mu - level.whir.fold + level.whir.logInvRate))
          (fun q ↦ lanesOfV index (word q)) sv w p) →
      Follows (fun _ _ _ ↦ True) (Prover.levelsA mu levels w p)
        (whirLevels μ lf B index levels sv) cs
  | [], _, _, _, _, _, _, _, _, hok, _, _ => by simp [ladderOK] at hok
  | ⟨level, bits⟩ :: rest, index, mu, w, p, sv, cs, word, width, hok, hcs, hpre => by
    obtain ⟨hcsi, hI⟩ := hpre ⟨level, bits⟩ rfl
    obtain ⟨hw, hp, hclaim, hlen, hW, hrows⟩ := hI
    obtain ⟨h1, h30⟩ := ladderOK_cons hok
    dsimp only at hcsi hw hp hlen hW hrows h1 h30
    set κ := mu - level.fold with hκ
    unfold Prover.levelsA whirLevels
    simp only [Script.bind_eq, VerifierProgram.bind_eq]
    rw [hclaim]
    refine Follows.bind (fun cs₁ tables ⟨αs, claim'⟩ h ↦ ?_) _ _ _
      (follows_groundFoldRounds bits cs level.fold (2 ^ κ) w p hw hp)
    simp only at h
    obtain ⟨hc, hl, rfl, rfl⟩ := h
    subst cs₁
    set w' := foldAllA αs w with hw'def
    set p' := foldAllA αs p with hp'def
    have hw' : w'.size = 2 ^ κ := size_foldAllA αs w _ (by rw [hl]; exact hw)
    have hp' : p'.size = 2 ^ κ := size_foldAllA αs p _ (by rw [hl]; exact hp)
    have hmu : μ - (sv.alphas ++ αs).length = κ := by simp only [List.length_append]; omega
    simp only [hmu]
    have hW' : ∀ x, x.length = κ →
        runW B lf { sv with claim := dot w'.toList p'.toList, alphas := sv.alphas ++ αs } x =
          multilinearEval w'.toList x := fun x hx ↦ by
      rw [runW_append, hW (αs ++ x) (by simp [hl, hx]; omega), multilinearEval_eq_foldAll,
        multilinearEval_eq_foldAll, foldAll_append, hw'def, toList_foldAllA]
    have hrow0 : ∀ q < 2 ^ (κ + level.logInvRate),
        foldRow (lanesOfV index (word q)) αs = laneVal p' 0 0 (K.ofBits q) := by
      intro q hq
      obtain ⟨hl1, hv⟩ := hrows q hq
      exact foldRow_laneVal _ αs p _ (2 ^ κ) (by rw [hp, hl, mul_comm]) (by rw [hl1, hl])
        (by rw [hl]; exact hv)
    have hans : ∀ qs : List ℕ, (∀ q ∈ qs, q < 2 ^ (κ + level.logInvRate)) →
        answerOf cs index qs = some (qs.map word) := by
      intro qs hqs
      rw [answerOf, hcsi, Option.map_some]
      exact congrArg some (List.map_congr_left fun q hq ↦ by
        simp only; rw [Nat.mod_eq_of_lt (hqs q hq)])
    cases rest with
    | nil =>
      dsimp only
      have hplen : p'.toList.length = 2 ^ κ := by simp [hp']
      rw [← hplen]
      refine Follows.bind (fun cs₂ _ folded h ↦ ?_) _ _ _ (Follows.sendList_readN cs p'.toList)
      obtain ⟨rfl, rfl⟩ := h
      refine Follows.bind (fun cs₃ _ _ h ↦ ?_) _ _ _ (Follows.grindBits_grindP _ cs₂)
      subst h
      refine Follows.bind (fun cs₄ _ queries h ↦ ?_) _ _ _ (follows_sampleQueries _ _ cs₃)
      obtain ⟨rfl, rfl, hq⟩ := h
      refine Follows.bind (fun cs₅ _ words h ↦ ?_) _ _ _ (Follows.queryS_queryP (hans _ hq)
        fun c hc ↦ by rw [hcsi] at hc; obtain rfl := Option.some.inj hc; exact hq)
      obtain ⟨rfl, -, rfl⟩ := h
      rw [require_bind_of]
      · simp only [foldRoundsA, Script.bind_assoc, Script.ret_bind]
        refine Follows.bind (fun cs₆ _ b h ↦ ?_) _ _ _
          (follows_prodSumcheck cs₅ κ 1 w' p' (by simp [hw']) (by simp [hp']))
        obtain ⟨-, -, hbl, -, hb⟩ := h
        rw [require_bind_of]
        · trivial
        · change runW B lf
            { sv with claim := dot w'.toList p'.toList, alphas := sv.alphas ++ αs } b.1 * _ = _
          rw [hW' b.1 hbl, hb, dot_foldAllA b.1 w' p' (by rw [hw', hbl]) (by rw [hp', hbl])]
      · simp only [lanesOfV] at hrow0
        rw [← List.map_prod_left_eq_zip, List.all_eq_true]
        intro x hx
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hx
        refine decide_eq_true ?_
        rw [hrow0 q (hq q hq'), novelEval_subspaceAt (by omega) _ (by
            rw [hplen, pow_succ]; omega), laneVal_zero]
        simp only [hplen, Enc.array_getD_toList, hp']
    | cons next rest' =>
      obtain ⟨next, nextBits⟩ := next
      dsimp only
      simp only [levelHeight]
      have hok' : ladderOK κ (⟨next, nextBits⟩ :: rest') = true := by
        rw [ladderOK] at hok
        simp only [Bool.and_eq_true] at hok
        exact hok.2
      obtain ⟨hn1, -⟩ := ladderOK_cons hok'
      dsimp only at hn1
      have hwf := levelWordFast_eq (κ := κ - next.fold) (by omega) next.fold next.logInvRate p'
      refine Follows.bind (fun cs₂ _ _ h ↦ ?_) _ _ _
        (Follows.commitS_commitP
          (rowShaped_self.mpr (by rw [hwf]; exact wellShaped_levelWord _ _ _ _)) cs)
      subst h
      refine Follows.bind (fun cs₄ z z' h ↦ ?_) _ _ _ (Follows.sampleN_sampleN _ κ)
      obtain ⟨rfl, rfl, hz⟩ := h
      refine Follows.bind (fun cs₆ _ y h ↦ ?_) _ _ _ (Follows.sendE_readE (dotA p' (eqTable z)) _)
      obtain ⟨rfl, rfl⟩ := h
      refine Follows.bind (fun cs₇ _ _ h ↦ ?_) _ _ _ (Follows.grindBits_grindP _ _)
      subst h
      refine Follows.bind (fun cs₈ queries queries' h ↦ ?_) _ _ _ (follows_sampleQueries _ _ _)
      obtain ⟨rfl, rfl, hq⟩ := h
      refine Follows.bind (fun cs₁₀ lam lam' h ↦ ?_) _ _ _ (Follows.sampleE_sampleE _)
      obtain ⟨rfl, rfl⟩ := h
      have hans' : answerOf (cs ++ [(κ - next.fold + next.logInvRate, 3 * 2 ^ next.fold,
          levelWordFast (κ - next.fold) next.fold next.logInvRate p')]) index queries =
            some (queries.map word) := by
        rw [answerOf, List.getElem?_append_left (by omega), hcsi, Option.map_some]
        exact congrArg some (List.map_congr_left fun q hq' ↦ by
          simp only; rw [Nat.mod_eq_of_lt (hq q hq')])
      refine Follows.bind (fun cs₁₁ _ words h ↦ ?_) _ _ _ (Follows.queryS_queryP hans'
        fun c hc ↦ by
          rw [List.getElem?_append_left (by omega), hcsi] at hc
          obtain rfl := Option.some.inj hc
          exact hq)
      obtain ⟨rfl, -, rfl⟩ := h
      refine follows_levelsA μ lf B (⟨next, nextBits⟩ :: rest') (index + 1) κ _ p' _ _
        (levelWordFast (κ - next.fold) next.fold next.logInvRate p') (3 * 2 ^ next.fold) hok'
        (by simp [hcs]) ?_
      intro level' hl'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl'
      subst hl'
      refine ⟨by rw [List.getElem?_append_right (by omega)]; simp [hcs]; rfl, ?_⟩
      refine levelInv_next hn1 (by omega) hp' hw' rfl (by simp only [List.length_append]; omega)
        hW' z hz lam queries _ ?_ _ ?_
      · exact batched_eq (lanesOfV index) word αs p' hp' (by omega) queries _
          fun q hq' ↦ hrow0 q (hq q hq')
      · intro q hq'
        simp only [lanesOfV, Nat.add_one_ne_zero, ite_false]
        rw [hwf, extRow_levelWord _ _ _ _ hq']

/-! ## The ladder of a valid shape -/

/-- What the proofs read of the ladder of a shape: it starts with the lane fold at the shape's
rate, the honest levels' arithmetic holds, every level queries, and no fold grind asks for more
than `Whir.queryGrindingBits` bits. -/
def ladderCheck (n logInvRate : ℕ) : Bool :=
  match ladder n logInvRate with
  | some (first :: rest) =>
    decide (first.whir.fold = laneBits) && decide (first.whir.logInvRate = logInvRate) &&
      ladderOK n (first :: rest) &&
      (first :: rest).all fun level ↦ decide (level.whir.queries ≠ 0) &&
        decide (level.foldGrindingBits ≤ Whir.queryGrindingBits)
  | _ => false

/-- **The ladder of every valid shape passes `ladderCheck`.** -/
theorem ladderCheck_of_valid {shape : Shape} (h : shape.Valid) :
    ladderCheck shape.n shape.logInvRate = true := by
  have key : ∀ n < maxVariables + 1, ∀ r < 5, Shape.Valid ⟨n, r⟩ → ladderCheck n r = true := by
    decide +kernel
  exact key shape.n (Nat.lt_succ_of_le h.2.1) shape.logInvRate (Nat.lt_succ_of_le h.2.2.2) h

/-- The levels of a valid shape, the first made explicit. -/
theorem exists_ladder {shape : Shape} (h : shape.Valid) :
    ∃ first rest, ladder shape.n shape.logInvRate = some (first :: rest) ∧
      first.whir.fold = laneBits ∧ first.whir.logInvRate = shape.logInvRate ∧
      ladderOK shape.n (first :: rest) = true ∧
      ∀ level ∈ first :: rest,
        level.whir.queries ≠ 0 ∧ level.foldGrindingBits ≤ Whir.queryGrindingBits := by
  have hc := ladderCheck_of_valid h
  unfold ladderCheck at hc
  split at hc
  · next first rest hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    exact ⟨first, rest, hl, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  · exact absurd hc (by simp)

/-! ## The opening -/

/-- The words as a column of leanVM's stack. -/
def columnOf {n : ℕ} (words : Vector K (2 ^ n)) : Column n := ⟨words⟩

/-- A claim at a point on the words holds of their column. -/
theorem holds_columnOf {n : ℕ} (words : Vector K (2 ^ n)) (z : List E) (hz : z.length = n) :
    StackClaim.Holds n (fun x ↦ eqEval z x, multilinearEval (words.toList.map ofK) z)
      (columnOf words) := by
  rw [StackClaim.Holds, Fin.sum_univ_eq_sum_range
    (fun x ↦ eqEval z (boolPoint n x) * ofK ((columnOf words).values.getD x 0)),
    multilinearEval_eq_sum n _ z (by simp) hz]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i < 2 ^ n := mem_range.mp hi
  rw [mul_comm, eqEval_comm]
  congr 1
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
  simp [columnOf, Vector.getD, hi']

/-- **The honest opening follows the verifier's**: on a valid shape, from the commitment of
level `0` to the words, for the claim at `point` and the out-of-domain claim at `oodPoint`, both
the values of the words' multilinear extension. -/
theorem follows_verifyWhir {shape : Shape} (hs : shape.Valid) {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) (words : Vector K (2 ^ shape.n))
    (point oodPoint : List E) (hp : point.length = shape.n) (ho : oodPoint.length = shape.n) :
    Follows (fun _ _ _ ↦ True)
      (Prover.proveWhir levels shape.n words.toArray point oodPoint)
      (verifyWhir levels shape.n point (multilinearEval (words.toList.map ofK) point) oodPoint
        (multilinearEval (words.toList.map ofK) oodPoint))
      [(shape.n - laneBits + shape.logInvRate, 2 ^ laneBits,
        stackWordFast shape.n shape.logInvRate words.toArray)] := by
  obtain ⟨first, rest, hl', hf, hr, hok, -⟩ := exists_ladder hs
  obtain rfl : levels = first :: rest := Option.some.inj (hl.symm.trans hl')
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  dsimp only at hf hr
  subst hf hr
  have hμ6 : laneBits ≤ shape.n := le_trans (by decide) hs.1
  have hn64 : shape.n ≤ 64 := le_trans hs.2.1 (by decide)
  set q := columnOf words with hq
  set v := multilinearEval (words.toList.map ofK) point
  set vo := multilinearEval (words.toList.map ofK) oodPoint
  unfold Prover.proveWhir verifyWhir
  simp only [Script.bind_eq, VerifierProgram.bind_eq]
  refine Follows.bind (fun cs c c' h ↦ ?_) _ _ _ (Follows.sampleE_sampleE _)
  obtain ⟨rfl, rfl⟩ := h
  simp only [List.head?_cons, Option.map_some, Option.getD_some]
  set claims : List StackClaim := [(fun x ↦ eqEval point x, v), (fun x ↦ eqEval oodPoint x, vo)]
    with hclaims
  have hholds : ∀ cl ∈ claims, StackClaim.Holds shape.n cl q := by
    intro cl hcl
    simp only [hclaims, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact holds_columnOf words point hp
    · exact holds_columnOf words oodPoint ho
  have hml : ∀ cl ∈ claims, IsMultilinearFn shape.n cl.1 := by
    intro cl hcl
    simp only [hclaims, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact hp ▸ isMultilinearFn_eqEval point
    · exact ho ▸ isMultilinearFn_eqEval oodPoint
  have hbt : (basisTableA shape.n [1, c] [.ood point 0, .ood oodPoint 0]).toList =
      basisTable shape.n [1, c] claims := by
    rw [toList_basisTableA]
    simp [basisTable, batchedBasis, hclaims, ClaimDesc.denote]
  have hstt : (stackTableA shape.n words.toArray).toList = stackTable shape.n q :=
    toList_stackTableA q
  have hst : (stackTableA shape.n words.toArray).size =
      2 ^ laneBits * 2 ^ (shape.n - laneBits) := by
    rw [← Array.length_toList, hstt]
    simp [← pow_add, Nat.add_sub_cancel' hμ6]
  have hbs : (basisTableA shape.n [1, c] [.ood point 0, .ood oodPoint 0]).size =
      2 ^ laneBits * 2 ^ (shape.n - laneBits) := by
    rw [← Array.length_toList, hbt]
    simp [basisTable, ← pow_add, Nat.add_sub_cancel' hμ6]
  have hword : stackWordFast shape.n shape.logInvRate words.toArray =
      stackWord shape.n shape.logInvRate q := stackWordFast_eq hn64 shape.logInvRate q
  refine follows_levelsA shape.n laneBits _
    (⟨⟨laneBits, shape.logInvRate, queries⟩, bits⟩ :: rest) 0 shape.n _ _ _ _
    (stackWordFast shape.n shape.logInvRate words.toArray) (2 ^ laneBits) hok rfl ?_
  intro level hlv
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hlv
  subst hlv
  refine ⟨rfl, hbs, hst, ?_, ?_, ?_, ?_⟩
  · rw [hbt, hstt, ← dot_values_eq_dot hμ6 q [1, c] claims hholds]
    simp [hclaims, dot]
  · simp only [List.length_nil]; omega
  · intro x hx
    simp only [runW, List.nil_append, List.foldl_nil]
    simp only at hx
    rw [hbt, multilinearEval_basisTable hμ6 [1, c] claims hml x (by rw [hx]; omega)]
    simp [batchedBasis, hclaims, dot]
  · intro p hpp
    have h := laneCodes_eq (shape.n - laneBits) laneBits (stackTable shape.n q)
      (by simp [← pow_add, Nat.sub_add_cancel hμ6]) p
    simp only [lanesOfV, ite_true]
    rw [hword, readRow_stackWord hμ6 q hpp]
    rw [← hstt, Array.toArray_toList, hstt] at h
    exact h

end LeanPcs.Complete

end
