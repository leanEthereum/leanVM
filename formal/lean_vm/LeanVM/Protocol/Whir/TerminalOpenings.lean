module

public import LeanVM.Protocol.RunWithHash
import LeanVM.Protocol.OpenWithHash
import LeanVM.Protocol.WithHashBridge

/-!
# Terminal WHIR openings

A successful `verifyWhir` run checks every configured terminal query and
records the ordered batch as its last opening. The terminal sumcheck keeps
that batch in the opening log.
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Semantics (KeccakState)
open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol (Digest256)

variable {H : Bytes → Id Digest256} {F : KeccakState → Id KeccakState}

private theorem zipOpeningColumns (ops : List Opening) :
    (ops.map (·.leafIndex)).zip (ops.map (·.leaf)) =
      ops.map (fun op => (op.leafIndex, op.leaf)) := by
  induction ops with
  | nil => rfl
  | cons op rest ih => simp [ih]

/-- Every row returned by the compiled final-level query is checked by the
fold-versus-novel-evaluation guard, even when query positions repeat. -/
private theorem run_finalQuery {α : Type}
    {index mu : Nat} {rounds : List FoldRound} {folded : List E} {queries : List Nat}
    {next : VerifierProgram α} {before after : VerifierProgramState} {out : α}
    (h : (runWithHash H F (do
      let words ← VerifierProgram.queryOpenings index queries
      VerifierProgram.require ((List.zip queries words).all fun (query, row) =>
        foldRow (if index = 0 then row.reverse.map ofK else extRow row)
          (K.ofBits query) rounds = novelEval folded (subspaceAt mu (K.ofBits query)))
      next) before) = some (out, after)) :
    ∃ (root : LeanVM.Protocol.Digest256) (height width row : Nat)
        (openings : List Opening) (rest : Bytes),
      before.roots[index]? = some (root, height, width, row) ∧
      (openWithHash H root height width row queries before.proof) =
        some (openings, rest) ∧
      openings.map (·.leafIndex) = queries ∧
      (∀ op ∈ openings,
        foldRow (if index = 0 then op.leaf.reverse.map ofK else extRow op.leaf)
          (K.ofBits op.leafIndex) rounds =
          novelEval folded (subspaceAt mu (K.ofBits op.leafIndex))) ∧
      (runWithHash H F next
        { before with proof := rest, read := { before.read with
          openings := before.read.openings ++ [openings] } }) = some (out, after) := by
  change runWithHash H F (.query index queries _) before = _ at h
  obtain ⟨root, height, width, row, openings, rest, hroot, hopen, hnext⟩ :=
    (runWithHash_query_eq_some_iff H F _ _ _ _ _).mp h
  obtain ⟨⟨leafAt, pathAt, hrows⟩, _, _⟩ := openWithHash_id H hopen
  have horder : openings.map (·.leafIndex) = queries := by
    rw [hrows]
    simp [List.map_map, Function.comp_def]
  simp only [VerifierProgram.require, VerifierProgram.bind] at hnext
  by_cases hchecked : ((queries.zip (openings.map (·.leaf))).all fun (query, words) =>
      foldRow (if index = 0 then words.reverse.map ofK else extRow words)
        (K.ofBits query) rounds = novelEval folded (subspaceAt mu (K.ofBits query))) = true
  · rw [ite_eq_left hchecked] at hnext
    refine ⟨root, height, width, row, openings, rest, hroot, hopen, horder, ?_, hnext⟩
    rw [← horder, zipOpeningColumns] at hchecked
    simpa [List.all_eq_true] using hchecked
  · rw [ite_eq_right hchecked] at hnext
    cases hnext

private theorem run_bind_some {α β : Type}
    {program : VerifierProgram α} {next : α → VerifierProgram β}
    {before after : VerifierProgramState} {out : β}
    (h : (runWithHash H F (program >>= next) before) = some (out, after)) :
    ∃ (value : α) (mid : VerifierProgramState),
      (runWithHash H F program before) = some (value, mid) ∧
      (runWithHash H F (next value) mid) = some (out, after) := by
  change (runWithHash H F (program.bind next) before) = _ at h
  rw [runWithHash_bind] at h
  obtain ⟨⟨value, mid⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨value, mid, h1, h2⟩

private theorem run_sampleQueriesAux_shape
    {depth : Nat} (hdepth : 0 < 128 / depth) :
    ∀ {fuel remaining : Nat} {before after : VerifierProgramState} {queries : List Nat},
    remaining ≤ fuel →
    (runWithHash H F (sampleQueriesAux depth fuel remaining) before) =
      some (queries, after) →
    queries.length = remaining ∧ ∀ q ∈ queries, q < 2 ^ depth := by
  intro fuel
  induction fuel with
  | zero =>
    intro remaining before after queries hle h
    have hz : remaining = 0 := Nat.eq_zero_of_le_zero hle
    change some ([], before) = some (queries, after) at h
    cases h
    simp [hz]
  | succ fuel ih =>
    intro remaining before after queries hle h
    by_cases hz : remaining = 0
    · simp only [sampleQueriesAux, hz, ite_true] at h
      change some ([], before) = some (queries, after) at h
      cases h
      simp [hz]
    · simp only [sampleQueriesAux, ite_eq_right hz] at h
      obtain ⟨bits, mid, _, h⟩ := run_bind_some h
      obtain ⟨tail, last, htail, h⟩ := run_bind_some h
      let n := min (128 / depth) remaining
      let chunk := (List.range n).map fun c ↦ (eToNat bits >>> (c * depth)) % 2 ^ depth
      have hn : n ≤ remaining := min_le_right ..
      have hnpos : 0 < n := Nat.lt_min.mpr ⟨hdepth, Nat.pos_of_ne_zero hz⟩
      have hremain : remaining - n ≤ fuel := by omega
      obtain ⟨hlen, hrange⟩ := ih hremain htail
      change some (chunk ++ tail, last) = some (queries, after) at h
      cases h
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, chunk, List.length_map, List.length_range, hlen]
        omega
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
          exact Nat.mod_lt _ (Nat.two_pow_pos depth)
        · exact hrange q hq

private def noQueries {α : Type} : VerifierProgram α → Prop
  | .ret _ | .fail => True
  | .read k | .sample k => ∀ x, noQueries (k x)
  | .grind _ k | .commit _ _ _ k => noQueries k
  | .query .. => False

private theorem noQueries_bind {α β : Type} {program : VerifierProgram α}
    {next : α → VerifierProgram β} (hp : noQueries program) (hn : ∀ a, noQueries (next a)) :
    noQueries (program >>= next) := by
  induction program with
  | ret a => exact hn a
  | fail => trivial
  | read k ih | sample k ih =>
    intro x
    exact ih x (hp x)
  | grind _ k ih | commit _ _ _ k ih => exact ih hp
  | query _ _ _ _ => exact False.elim hp

private theorem run_noQueries {α : Type}
    {program : VerifierProgram α} (hp : noQueries program) :
    ∀ {before after : VerifierProgramState} {out : α},
    (runWithHash H F program before) = some (out, after) →
    after.read.openings = before.read.openings := by
  induction program with
  | ret a =>
    intro before after out h
    change some (a, before) = some (out, after) at h
    cases h
    rfl
  | fail =>
    intro before after out h
    change none = some (out, after) at h
    cases h
  | read k ih =>
    intro before after out h
    obtain ⟨x, _, _, _, hnext⟩ := (runWithHash_read_eq_some_iff H F k before _).mp h
    have hkeep := ih x (hp x) hnext
    exact hkeep
  | sample k ih =>
    intro before after out h
    have hkeep := ih _ (hp _) h
    exact hkeep
  | grind bits k ih =>
    intro before after out h
    obtain ⟨_, _, _, _, _, hnext⟩ := (runWithHash_grind_eq_some_iff H F bits k before _).mp h
    have hkeep := ih hp hnext
    exact hkeep
  | commit height width row k ih =>
    intro before after out h
    obtain ⟨_, _, _, _, _, _, _, hnext⟩ :=
      (runWithHash_commit_eq_some_iff H F height width row k before _).mp h
    have hkeep := ih hp hnext
    exact hkeep
  | query _ _ _ _ => exact False.elim hp

private theorem noQueries_readScalars :
    ∀ n : Nat, noQueries (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => noQueries_bind (fun _ => trivial)
      (fun _ => noQueries_bind (noQueries_readScalars n) (fun _ => trivial))

private theorem noQueries_grind (bits : Nat) :
    noQueries (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split <;> trivial

private theorem noQueries_roundPoly (count : Nat) (claim : E) (factor : Option E) :
    noQueries (sumcheckRoundPoly count claim factor) := by
  cases factor with
  | none => exact noQueries_bind (fun _ => trivial) (fun _ =>
      noQueries_bind (noQueries_readScalars _) (fun _ =>
        noQueries_bind (noQueries_grind _) (fun _ => trivial)))
  | some _ => exact noQueries_bind (noQueries_readScalars _) (fun _ =>
      noQueries_bind (noQueries_grind _) (fun _ => trivial))

private theorem noQueries_sumcheck (count : Nat) :
    ∀ (factors : List (Option E)) (claim : E), noQueries (sumcheck claim count factors)
  | [], _ => trivial
  | factor :: rest, claim => noQueries_bind (noQueries_roundPoly count claim factor)
      (fun _ => noQueries_bind (fun _ => trivial) (fun _ =>
        noQueries_bind (noQueries_sumcheck count rest _) (fun _ => trivial)))

private theorem noQueries_require (p : Prop) [Decidable p] :
    noQueries (VerifierProgram.require p) := by
  unfold VerifierProgram.require
  split <;> trivial

/-- At the final level of the concrete WHIR program, acceptance implies the
final query predicate for each entry of the decoded, ordered query batch. -/
private theorem whirLevels_terminal_checks_every_opening
    {logN laneFolds index : Nat} {basis : List E → E} {level : Whir.Level}
    {initial : WhirState} {before after : VerifierProgramState}
    (hRate : 0 < level.logInvRate) (hDepth : logN + level.logInvRate ≤ 128)
    (h : (runWithHash H F
      (whirLevels logN laneFolds basis index [level] initial) before) = some ((), after)) :
    ∃ (foldState : WhirState) (rounds : List FoldRound) (folded : List E)
        (afterFolds afterRead afterGrind afterSample : VerifierProgramState)
        (queries : List Nat) (openings : List Opening)
        (root : LeanVM.Protocol.Digest256) (height width row : Nat) (rest : Bytes),
      let mu := logN - foldState.alphas.length
      (runWithHash H F (foldRounds level.fold initial) before) =
        some ((foldState, rounds), afterFolds) ∧
      (runWithHash H F (VerifierProgram.readScalars (2 ^ mu + level.fold))
        afterFolds) = some (folded, afterRead) ∧
      (runWithHash H F (VerifierProgram.grindProofOfWork Whir.queryGrindingBits)
        afterRead) = some ((), afterGrind) ∧
      (runWithHash H F (sampleQueries (mu + level.logInvRate) level.queries)
        afterGrind) = some (queries, afterSample) ∧
      afterSample.roots[index]? = some (root, height, width, row) ∧
      (openWithHash H root height width row queries afterSample.proof) =
        some (openings, rest) ∧
      openings.map (·.leafIndex) = queries ∧
      openings.length = level.queries ∧
      after.read.openings = afterSample.read.openings ++ [openings] ∧
      ∀ op ∈ openings,
        op.leafIndex < 2 ^ (mu + level.logInvRate) ∧
        foldRow (if index = 0 then op.leaf.reverse.map ofK else extRow op.leaf)
          (K.ofBits op.leafIndex) rounds =
          novelEval folded (subspaceAt mu (K.ofBits op.leafIndex)) := by
  simp only [whirLevels] at h
  obtain ⟨⟨foldState, rounds⟩, afterFolds, hf, h⟩ := run_bind_some h
  obtain ⟨folded, afterRead, hd, h⟩ := run_bind_some h
  obtain ⟨grindResult, afterGrind, hg, h⟩ := run_bind_some h
  cases grindResult

  obtain ⟨queries, afterSample, hs, h⟩ := run_bind_some h
  obtain ⟨root, height, width, row, openings, rest, hr, ho, hp, hall, hfinish⟩ :=
    run_finalQuery h
  have hlog := run_noQueries (noQueries_bind (noQueries_sumcheck _ _ _)
    (fun _ => noQueries_require _)) hfinish
  let depth := logN - foldState.alphas.length + level.logInvRate
  have hdpos : 0 < depth := by dsimp [depth]; omega
  have hdle : depth ≤ 128 := by dsimp [depth]; omega
  have hdchunk : 0 < 128 / depth :=
    (Nat.le_div_iff_mul_le hdpos).mpr (by simpa only [Nat.one_mul] using hdle)
  obtain ⟨hcount, hbounds⟩ := run_sampleQueriesAux_shape (H := H) (F := F) hdchunk
    (Nat.le_refl level.queries) hs
  refine ⟨foldState, rounds, folded, afterFolds, afterRead, afterGrind, afterSample,
    queries, openings, root, height, width, row, rest, hf, hd, hg, hs, hr, ho, hp, ?_, hlog, ?_⟩
  · have hl := congrArg List.length hp
    simpa only [List.length_map, hcount] using hl
  · intro op hop
    exact ⟨hbounds _ (hp ▸ List.mem_map.mpr ⟨op, hop, rfl⟩), hall op hop⟩

private theorem whirLevels_terminal_run
    {logN laneFolds : Nat} {basis : List E → E} {after : VerifierProgramState} :
    ∀ (levels : List Whir.Level) {index : Nat} {initial : WhirState}
        {before : VerifierProgramState},
      (runWithHash H F
        (whirLevels logN laneFolds basis index levels initial) before) = some ((), after) →
      ∃ (earlier : List Whir.Level) (last : Whir.Level) (state : WhirState)
          (snapshot : VerifierProgramState),
        levels = earlier ++ [last] ∧
        (runWithHash H F
          (whirLevels logN laneFolds basis (index + earlier.length) [last] state) snapshot) =
          some ((), after) := by
  intro levels
  induction levels with
  | nil =>
    intro index initial before h
    change none = some ((), after) at h
    cases h
  | cons level levels ih =>
    intro index initial before h
    cases levels with
    | nil => exact ⟨[], level, initial, before, rfl, h⟩
    | cons next levels =>
      simp only [whirLevels] at h
      -- The non-terminal level folds, commits, then opens and glues its claims.
      obtain ⟨_, _, _, hCommit⟩ := run_bind_some h
      obtain ⟨_, _, _, hHigh⟩ := run_bind_some hCommit
      obtain ⟨_, _, _, hOodGrind⟩ := run_bind_some hHigh
      obtain ⟨_, _, _, hOodPoint⟩ := run_bind_some hOodGrind
      obtain ⟨_, _, _, hOodValue⟩ := run_bind_some hOodPoint
      obtain ⟨_, _, _, hQueryGrind⟩ := run_bind_some hOodValue
      obtain ⟨_, _, _, hQueries⟩ := run_bind_some hQueryGrind
      obtain ⟨_, _, _, hBatch⟩ := run_bind_some hQueries
      obtain ⟨_, _, _, hOpen⟩ := run_bind_some hBatch
      obtain ⟨_, _, _, h⟩ := run_bind_some hOpen
      obtain ⟨earlier, last, state, snapshot, hlevels, hrun⟩ := ih h
      refine ⟨level :: earlier, last, state, snapshot, congrArg (level :: ·) hlevels, ?_⟩
      have hindex : index + (level :: earlier).length = index + 1 + earlier.length := by
        simp only [List.length_cons]
        omega
      rw [hindex]
      exact hrun

private theorem ladder_terminal_sampler_bounds {logN rate : Nat} {levels : List Whir.Level}
    (h : Whir.ladder logN rate = some levels) :
    ∀ level ∈ levels, 0 < level.logInvRate ∧ logN + level.logInvRate ≤ 128 := by
  have hadm : Whir.Admissible logN rate := by
    unfold Whir.ladder at h
    by_cases hw : Whir.Admissible logN rate
    · exact hw
    · rw [ite_eq_right hw] at h
      cases h
  have bounds : logN < Whir.maxLogStack + 1 ∧ rate < 5 :=
    ⟨Nat.lt_succ_of_le hadm.2.1, Nat.lt_succ_of_le hadm.2.2.2⟩
  have finite : ∀ n < Whir.maxLogStack + 1, ∀ r < 5, Whir.Admissible n r →
      ((Whir.ladder n r).getD []).all
        (fun l => decide (0 < l.logInvRate ∧ n + l.logInvRate ≤ 128)) = true := by
    decide +kernel
  have hall := finite logN bounds.1 rate bounds.2 hadm
  rw [h] at hall
  intro l hl
  exact of_decide_eq_true (List.all_eq_true.mp hall l hl)

/-- A successful WHIR run under deterministic hash and permutation functions
has a successful terminal suffix with the same final state. The suffix
checks every configured query in order, with repeated positions preserved,
and the final state retains that batch as its last opening. -/
public theorem verifyWhir_terminal_openings
    {logN rate : Nat} {basis : List E → E} {target : E}
    {before after : VerifierProgramState}
    (h : (runWithHash H F (verifyWhir logN rate target basis) before) =
      some ((), after)) :
    ∃ (earlier : List Whir.Level) (level : Whir.Level) (initial foldState : WhirState)
        (rounds : List FoldRound) (folded : List E)
        (snapshot afterFolds afterRead afterGrind afterSample : VerifierProgramState)
        (queries : List Nat) (openings : List Opening)
        (root : LeanVM.Protocol.Digest256) (height width row : Nat) (rest : Bytes),
      let mu := logN - foldState.alphas.length
      Whir.ladder logN rate = some (earlier ++ [level]) ∧
      (runWithHash H F
        (whirLevels logN (((earlier ++ [level]).head?.map (·.fold)).getD 0)
          basis earlier.length [level] initial) snapshot) = some ((), after) ∧
      (runWithHash H F (foldRounds level.fold initial) snapshot) =
        some ((foldState, rounds), afterFolds) ∧
      (runWithHash H F (VerifierProgram.readScalars (2 ^ mu + level.fold))
        afterFolds) = some (folded, afterRead) ∧
      (runWithHash H F (VerifierProgram.grindProofOfWork Whir.queryGrindingBits)
        afterRead) = some ((), afterGrind) ∧
      (runWithHash H F (sampleQueries (mu + level.logInvRate) level.queries)
        afterGrind) = some (queries, afterSample) ∧
      afterSample.roots[earlier.length]? = some (root, height, width, row) ∧
      (openWithHash H root height width row queries afterSample.proof) =
        some (openings, rest) ∧
      openings.map (·.leafIndex) = queries ∧
      openings.length = level.queries ∧
      after.read.openings = afterSample.read.openings ++ [openings] ∧
      ∀ op ∈ openings,
        op.leafIndex < 2 ^ (mu + level.logInvRate) ∧
        foldRow (if earlier.length = 0 then op.leaf.reverse.map ofK else extRow op.leaf)
          (K.ofBits op.leafIndex) rounds =
          novelEval folded (subspaceAt mu (K.ofBits op.leafIndex)) := by
  cases hladder : Whir.ladder logN rate with
  | none =>
    simp only [verifyWhir, hladder, LeanVM.Protocol.Verifier.liftOption] at h
    change none = some ((), after) at h
    cases h
  | some levels =>
    simp only [verifyWhir, hladder, LeanVM.Protocol.Verifier.liftOption] at h
    obtain ⟨earlier, level, initial, snapshot, hlevels, hterminal⟩ :=
      whirLevels_terminal_run levels h
    have hs := ladder_terminal_sampler_bounds hladder level
      (hlevels.symm ▸ List.mem_append_right _ (List.mem_singleton_self level))
    rw [hlevels, Nat.zero_add] at hterminal
    obtain ⟨foldState, rounds, folded, afterFolds, afterRead, afterGrind, afterSample, queries,
      openings, root, height, width, row, rest, hf, hd, hg, hsample, hr, ho, hp, hn, hlog, hall⟩ :=
      whirLevels_terminal_checks_every_opening hs.1 hs.2 hterminal
    exact ⟨earlier, level, initial, foldState, rounds, folded, snapshot, afterFolds, afterRead,
      afterGrind, afterSample, queries, openings, root, height, width, row, rest,
      congrArg some hlevels, hterminal, hf, hd, hg, hsample, hr, ho, hp, hn, hlog, hall⟩

/-- The last opening of a successful compiled WHIR run has the terminal
ladder level's configured query count. -/
public theorem verifyWhir_lastOpening_length
    {logN rate : Nat} {basis : List E → E} {target : E}
    {before after : VerifierProgramState}
    (h : run (m := Id) F (verifyWhir logN rate target basis) before = some ((), after)) :
    ∃ (earlier : List Whir.Level) (level : Whir.Level),
      Whir.ladder logN rate = some (earlier ++ [level]) ∧
      after.read.openings.getLast?.map List.length = some level.queries := by
  rw [run_eq_withHash] at h
  obtain ⟨earlier, level, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlevels,
    _, _, _, _, _, _, _, _, hlength, hlog, _⟩ := verifyWhir_terminal_openings h
  exact ⟨earlier, level, hlevels, by simp [hlog, hlength]⟩

end LeanVM.Protocol.Verifier
