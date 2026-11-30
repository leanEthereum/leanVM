module

public import Snark.EndToEnd.Sound.Assemble
public import Pcs.Whir.Sound.Cut
public import Snark.EndToEnd.Sound.Extractor
public import Snark.FiatShamir.Compile.Rom.Replay
public import Snark.Verifier.Deferred
import Snark.Verifier.Cost
public import Snark.FiatShamir.Compile.Cost
import Snark.EndToEnd.Sound.Runs

-- LeanVM/Protocol/EndToEnd/Sound/CutRun.lean
section

/-!
# The verifier, cut at the final polynomial

`leanVmProgramCut` is `leanVmProgramG` with the opening cut at the final polynomial
(`Whir.Sound.verifyStackedOpeningCut`): the extractor replays the cut (`extractAS`), leanVM's cut
of the generic Fiat-Shamir theorem (`Snark/EndToEnd/Instance.lean`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound

@[expose] public section

/-- `veBodyG` cut at the final polynomial. -/
def veBodyCut (ev : List K → List E → E → VerifierProgram Unit) (publicInput : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) : VerifierProgram WhirTrace := do
  commitStack layout.stackLog ρ
  let ood ← readOod layout.stackLog
  let (claims, keccakPoint, keccakSlices) ← frontProg ev layout publicInput
  let (ringTarget, ringWeight) ← ringSwitch keccakPoint keccakSlices
  verifyStackedOpeningCut layout.stackLog ρ
    (ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout) ++ [ood])

/-- `verifyExecutionClaimsG` cut at the final polynomial. -/
def verifyExecutionClaimsCut (ev : List K → List E → E → VerifierProgram Unit) (bytecode : List K)
    (pd : Digest256) : VerifierProgram ((Verifier.Layout × ℕ) × WhirTrace) :=
  (readAnnouncedSizes bytecode).bind fun a ↦ (veBodyCut ev pd a.1 a.2).bind fun tr ↦
    VerifierProgram.ret (a, tr)

/-- **The leanVM verifier cut at the final polynomial**, returning the verdict and the data. -/
def leanVmProgramCut (bytecode : List K) (pd : Digest256) :
    VerifierProgram (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) :=
  (verifyExecutionClaimsCut computedBytecodeValue bytecode pd).bind fun d ↦
    VerifierProgram.ret (true, d)

end
end LeanVM.Protocol.EndToEnd.Sound

end

-- Snark/EndToEnd/Sound/CutXrun.lean
section

/-!
# Programs without commitments, and the final level's shape

* `NoCommitQ`: no commitment on any path; a history along such a program commits nothing
  (`NoCommitQ.commits_nil`), and the final level's rest is one (`noCommitQ_finRest`).
* `returns_of_after`, `post_of_returns`: a program returns along a history only a value it may
  return, which satisfies its cost's postcondition.
* `firstPositions`, `finalDepth`, `finalCount`: the positions a challenge names first, and the
  final level's query depth and count of a ladder (`Snark/PcsBridge/StackedWhirCut.lean`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Programs without commitments -/

/-- No commitment on any path (openings allowed). -/
def NoCommitQ {α : Type} : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoCommitQ (k x)
  | .sample k => ∀ c, NoCommitQ (k c)
  | .grind _ k => NoCommitQ k
  | .commit _ _ _ => False
  | .query _ _ k => ∀ rows, NoCommitQ (k rows)

theorem NoCommitQ.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : NoCommitQ p) (hf : ∀ a, NoCommitQ (f a)) : NoCommitQ (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit _ _ _ _ => exact hp.elim
  | query _ _ k ih => exact fun rows ↦ ih rows (hp rows)

/-- **A history along a program without commitments commits nothing.** -/
theorem NoCommitQ.commits_nil {α : Type} :
    ∀ {p : VerifierProgram α} {h : List Ev} {q : VerifierProgram α},
      NoCommitQ p → p.after h = some q → commits h = []
  | _, [], _, _, _ => rfl
  | .ret _, _ :: _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .fail, _ :: _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .read k, e :: es, _, hp, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    exact NoCommitQ.commits_nil (h := es) (hp _) ha
  | .sample k, e :: es, _, hp, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    exact NoCommitQ.commits_nil (h := es) (hp _) ha
  | .grind b k, e :: es, _, hp, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    split at ha
    · exact NoCommitQ.commits_nil (p := k) (h := es) hp ha
    · simp at ha
  | .commit _ _ _, _, _, hp, _ => hp.elim
  | .query _ _ k, e :: es, _, hp, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    exact NoCommitQ.commits_nil (h := es) (hp _) ha

theorem noCommitQ_readScalars : ∀ n, NoCommitQ (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => by
    unfold VerifierProgram.readScalars
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoCommitQ.bind (fun _ ↦ trivial) fun _ ↦
      NoCommitQ.bind (noCommitQ_readScalars n) fun _ ↦ trivial

theorem noCommitQ_grindProofOfWork (b : ℕ) : NoCommitQ (VerifierProgram.grindProofOfWork b) := by
  unfold VerifierProgram.grindProofOfWork
  split <;> trivial

theorem noCommitQ_require (c : Prop) [Decidable c] : NoCommitQ (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> trivial

theorem noCommitQ_sumcheck (claim : E) (count : ℕ) :
    ∀ eqs : List (Option E), NoCommitQ (sumcheck claim count eqs) := by
  intro eqs
  induction eqs generalizing claim with
  | nil => trivial
  | cons e eqs ih =>
    unfold sumcheck
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine NoCommitQ.bind ?_ fun _ ↦ NoCommitQ.bind (fun _ ↦ trivial) fun _ ↦
      NoCommitQ.bind (ih _) fun _ ↦ trivial
    cases e <;> unfold sumcheckRoundPoly <;> simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    · exact NoCommitQ.bind (fun _ ↦ trivial) fun _ ↦ NoCommitQ.bind (noCommitQ_readScalars _)
        fun _ ↦ NoCommitQ.bind (noCommitQ_grindProofOfWork _) fun _ ↦ trivial
    · exact NoCommitQ.bind (noCommitQ_readScalars _) fun _ ↦
        NoCommitQ.bind (noCommitQ_grindProofOfWork _) fun _ ↦ trivial

theorem noCommitQ_sampleQueriesAux (depth : ℕ) :
    ∀ (fuel remaining : ℕ), NoCommitQ (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    split
    · trivial
    · exact NoCommitQ.bind (fun _ ↦ trivial) fun _ ↦
        NoCommitQ.bind (noCommitQ_sampleQueriesAux depth fuel _) fun _ ↦ trivial

/-- **The rest of the final level commits nothing.** -/
theorem noCommitQ_finRest (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level)
    (s : WhirState) (rounds : List FoldRound) (tr : WhirTrace) :
    NoCommitQ ((finRest logN laneFolds eb index level s rounds tr).bind fun _ ↦
      VerifierProgram.ret tr) := by
  refine NoCommitQ.bind ?_ fun _ ↦ trivial
  cases tr with
  | mid => trivial
  | final _ folded =>
    simp only [finRest, finalTailRest, VerifierProgram.bind_eq]
    exact NoCommitQ.bind (noCommitQ_grindProofOfWork _) fun _ ↦ NoCommitQ.bind
      (NoCommitQ.bind (noCommitQ_sampleQueriesAux _ _ _) fun _ ↦
        NoCommitQ.bind (fun _ ↦ trivial) fun _ ↦ noCommitQ_require _) fun _ ↦
      NoCommitQ.bind (noCommitQ_sumcheck _ _ _) fun _ ↦ noCommitQ_require _

/-! ## Returned values -/

/-- A program returns along a history only a value it may return. -/
theorem returns_of_after {α : Type} {a : α} : ∀ {p : VerifierProgram α} {l : List Ev},
    p.after l = some (.ret a) → VerifierProgram.Returns p a
  | _, [], h => by
    simp only [VerifierProgram.after, Option.some.injEq] at h
    subst h
    exact .ret a
  | .ret _, _ :: _, h => by simp [VerifierProgram.after] at h
  | .fail, _ :: _, h => by simp [VerifierProgram.after] at h
  | .read k, e :: es, h => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    exact .read _ (returns_of_after h)
  | .sample k, e :: es, h => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    exact .sample _ (returns_of_after h)
  | .grind b k, e :: es, h => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    split at h
    · exact .grind _ (returns_of_after h)
    · simp at h
  | .commit ht w k, e :: es, h => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    split at h
    · exact .commit _ _ (returns_of_after h)
    · simp at h
  | .query i ps k, e :: es, h => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    exact .query _ _ _ (returns_of_after h)

/-- A cost's postcondition holds of every value the program may return. -/
theorem post_of_returns {α : Type} {height n : ℕ} {Q : α → Prop} {p : VerifierProgram α} {a : α}
    (hc : VerifierProgram.Costs height p n Q) (hr : VerifierProgram.Returns p a) : Q a := by
  induction hr generalizing n with
  | ret a => exact hc
  | read x _ ih => exact ih (hc.2 x)
  | sample x _ ih => exact ih (hc.2 x)
  | grind _ _ ih => exact ih hc.2
  | commit _ _ _ ih => exact ih hc.2.2
  | query _ _ rows _ ih => exact ih (hc.2 rows)

theorem returns_foldRounds {n : ℕ} {s : WhirState} {r : WhirState × List FoldRound}
    (h : VerifierProgram.Returns (foldRounds n s) r) : r.1.alphas.length = s.alphas.length + n :=
  post_of_returns (Q := fun r : WhirState × List FoldRound ↦ r.1.alphas.length = s.alphas.length + n)
    (costs_foldRounds (height := 0) n s) h

/-- A level's rest hands its continuation a state with the same `α`s. -/
theorem returns_midTailPre {logN index : ℕ} {level next : Whir.Level} {s : WhirState}
    {rounds : List FoldRound} {p : List E × WhirState}
    (h : VerifierProgram.Returns (midTailPre logN index level next s rounds) p) :
    p.2.alphas = s.alphas := by
  unfold midTailPre midTailC at h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  rw [VerifierProgram.returns_ret h]
  rfl

/-! ## The final proof of work -/

/-- The positions a challenge names first: `n` of `depth` bits (`sample_queries`'s first chunk). -/
def firstPositions (depth n : ℕ) (c : E) : List ℕ :=
  (List.range n).map fun i ↦ (eToNat c >>> (i * depth)) % 2 ^ depth

/-- The final level's query depth of a ladder whose levels start after `a` folds. -/
def finalDepth (logN a : ℕ) (levels : List Whir.Level) : ℕ :=
  logN - (a + (levels.map (·.fold)).sum) + (levels.getLast?.map (·.logInvRate)).getD 0

/-- The final level's query count of a ladder. -/
def finalCount (levels : List Whir.Level) : ℕ := (levels.getLast?.map (·.queries)).getD 0

theorem finalDepth_single (logN a : ℕ) (level : Whir.Level) :
    finalDepth logN a [level] = logN - (a + level.fold) + level.logInvRate := by
  simp [finalDepth]

theorem finalDepth_cons (logN a : ℕ) (level next : Whir.Level) (rest : List Whir.Level) :
    finalDepth logN a (level :: next :: rest) = finalDepth logN (a + level.fold) (next :: rest) := by
  simp only [finalDepth, List.map_cons, List.sum_cons, List.getLast?_cons_cons]
  rw [Nat.add_assoc]

theorem finalCount_cons (level next : Whir.Level) (rest : List Whir.Level) :
    finalCount (level :: next :: rest) = finalCount (next :: rest) := by
  simp only [finalCount, List.getLast?_cons_cons]

end
end LeanVM.Protocol.EndToEnd.Sound

end
