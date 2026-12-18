module

public import LeanVM.Pcs.Calls

/-!
# The schedule of the verifier's program

On every path, leanPCS's verifier program asks its commitments at the heights of the domains of
levels `1, 2, …` in order, and its openings of matrices `0, 1, …` in order, the `k`-th at no more
than the queries of level `k` (`verifyWhir_sched`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile

/-- **The schedule of a program**: on every path, its commitments have the heights `heights` in
order, and its openings are of the matrices `index`, `index + 1`, … in order, the `k`-th at no more
than the `k`-th of `counts` positions; the value and what is left of the three lists satisfy
`post`. -/
def Sched {α : Type} (post : α → List Nat → Nat → List Nat → Prop) :
    PcsProgram α → List Nat → Nat → List Nat → Prop
  | .ret a, heights, index, counts => post a heights index counts
  | .fail, _, _, _ => True
  | .read k, heights, index, counts => ∀ x, Sched post (k x) heights index counts
  | .sample k, heights, index, counts => ∀ x, Sched post (k x) heights index counts
  | .grind _ k, heights, index, counts => Sched post k heights index counts
  | .commit h _ _ k, height :: heights, index, counts =>
      h = height ∧ Sched post k heights index counts
  | .commit _ _ _ _, [], _, _ => False
  | .query i positions _ k, heights, index, count :: counts =>
      i = index ∧ positions.length ≤ count ∧
        ∀ leaves, Sched post (k leaves) heights (index + 1) counts
  | .query _ _ _ _, _, _, [] => False

namespace Sched

variable {α β : Type}

/-- **A program, then a continuation**: the continuation runs on what the program leaves. -/
theorem bind {Q : α → List Nat → Nat → List Nat → Prop}
    {post : β → List Nat → Nat → List Nat → Prop} {f : α → PcsProgram β} :
    ∀ (P : PcsProgram α) (heights : List Nat) (index : Nat) (counts : List Nat),
      Sched Q P heights index counts →
      (∀ x heights' index' counts', Q x heights' index' counts' →
        Sched post (f x) heights' index' counts') →
      Sched post (P >>= f) heights index counts
  | .ret x, _, _, _, h, hf => hf x _ _ _ h
  | .fail, _, _, _, _, _ => trivial
  | .read k, _, _, _, h, hf => fun x ↦ bind (k x) _ _ _ (h x) hf
  | .sample k, _, _, _, h, hf => fun x ↦ bind (k x) _ _ _ (h x) hf
  | .grind _ k, _, _, _, h, hf => bind k _ _ _ h hf
  | .commit _ _ _ _, [], _, _, h, _ => h.elim
  | .commit _ _ _ k, _ :: _, _, _, ⟨h1, h2⟩, hf => ⟨h1, bind k _ _ _ h2 hf⟩
  | .query _ _ _ _, _, _, [], h, _ => h.elim
  | .query _ _ _ k, _, _, _ :: _, ⟨h0, h1, h2⟩, hf =>
    ⟨h0, h1, fun x ↦ bind (k x) _ _ _ (h2 x) hf⟩

/-- The value and the lists unchanged: the post of a program with no commitment or opening. -/
def Keep (R : α → Prop) (heights : List Nat) (index : Nat) (counts : List Nat) :
    α → List Nat → Nat → List Nat → Prop :=
  fun a heights' index' counts' ↦ R a ∧ heights' = heights ∧ index' = index ∧ counts' = counts

/-- **A program that keeps the lists, then a continuation** that runs on the same lists. -/
theorem bind_keep {R : α → Prop} {post : β → List Nat → Nat → List Nat → Prop}
    {f : α → PcsProgram β} {P : PcsProgram α} {heights : List Nat} {index : Nat}
    {counts : List Nat} (h : Sched (Keep R heights index counts) P heights index counts)
    (hf : ∀ x, R x → Sched post (f x) heights index counts) :
    Sched post (P >>= f) heights index counts :=
  bind P heights index counts h fun x _ _ _ ⟨hr, e1, e2, e3⟩ ↦ by
    subst e1 e2 e3
    exact hf x hr

end Sched

open Sched

/-! ## The pieces -/

section Pieces

variable {heights : List Nat} {index : Nat} {counts : List Nat}

/-- A read keeps the lists. -/
theorem readScalar_sched :
    Sched (Keep (fun _ ↦ True) heights index counts) (PcsProgram.lift VerifierProgram.readScalar)
      heights index counts := fun _ ↦ ⟨trivial, rfl, rfl, rfl⟩

/-- A sample keeps the lists. -/
theorem sampleChallenge_sched :
    Sched (Keep (fun _ ↦ True) heights index counts)
      (PcsProgram.lift VerifierProgram.sampleChallenge) heights index counts :=
  fun _ ↦ ⟨trivial, rfl, rfl, rfl⟩

/-- `n` reads keep the lists. -/
theorem readScalars_sched : ∀ n,
    Sched (Keep (fun _ ↦ True) heights index counts)
      (PcsProgram.lift (VerifierProgram.readScalars n)) heights index counts
  | 0 => ⟨trivial, rfl, rfl, rfl⟩
  | n + 1 => by
    rw [VerifierProgram.readScalars, Calls.lift_bind]
    refine bind_keep readScalar_sched fun _ _ ↦ ?_
    rw [Calls.lift_bind]
    exact bind_keep (readScalars_sched n) fun _ _ ↦ ⟨trivial, rfl, rfl, rfl⟩

/-- `n` samples keep the lists. -/
theorem sampleChallenges_sched : ∀ n,
    Sched (Keep (fun _ ↦ True) heights index counts)
      (PcsProgram.lift (VerifierProgram.sampleChallenges n)) heights index counts
  | 0 => ⟨trivial, rfl, rfl, rfl⟩
  | n + 1 => by
    rw [VerifierProgram.sampleChallenges, Calls.lift_bind]
    refine bind_keep sampleChallenge_sched fun _ _ ↦ ?_
    rw [Calls.lift_bind]
    exact bind_keep (sampleChallenges_sched n) fun _ _ ↦ ⟨trivial, rfl, rfl, rfl⟩

/-- A grind keeps the lists. -/
theorem grindProofOfWork_sched (bits : Nat) :
    Sched (Keep (fun _ ↦ True) heights index counts)
      (PcsProgram.lift (VerifierProgram.grindProofOfWork bits)) heights index counts := by
  unfold VerifierProgram.grindProofOfWork
  split
  · exact ⟨trivial, rfl, rfl, rfl⟩
  · exact ⟨trivial, rfl, rfl, rfl⟩

/-- A check keeps the lists. -/
theorem require_sched (p : Prop) [Decidable p] :
    Sched (Keep (fun _ ↦ True) heights index counts)
      (PcsProgram.lift (VerifierProgram.require p)) heights index counts := by
  unfold VerifierProgram.require
  split
  · exact ⟨trivial, rfl, rfl, rfl⟩
  · trivial

/-- A sumcheck of `k` plain rounds keeps the lists. -/
theorem sumcheck_sched : ∀ (k : Nat) (claim : E),
    Sched (Keep (fun _ ↦ True) heights index counts)
      (PcsProgram.lift (sumcheck claim 3 (List.replicate k none))) heights index counts
  | 0, _ => ⟨trivial, rfl, rfl, rfl⟩
  | k + 1, claim => by
    rw [List.replicate_succ, sumcheck, Calls.lift_bind]
    refine bind_keep (R := fun _ ↦ True) ?_ fun _ _ ↦ ?_
    · rw [sumcheckRoundPoly, Calls.lift_bind]
      refine bind_keep readScalar_sched fun _ _ ↦ ?_
      rw [Calls.lift_bind]
      exact bind_keep (readScalars_sched 1) fun _ _ ↦ ⟨trivial, rfl, rfl, rfl⟩
    · rw [Calls.lift_bind]
      refine bind_keep sampleChallenge_sched fun _ _ ↦ ?_
      rw [Calls.lift_bind]
      exact bind_keep (sumcheck_sched k _) fun _ _ ↦ ⟨trivial, rfl, rfl, rfl⟩

/-- The loop of `sampleQueries` keeps the lists and returns at most `remaining` positions. -/
theorem sampleQueriesAux_sched (depth : Nat) : ∀ (fuel remaining : Nat),
    Sched (Keep (fun qs : List Nat ↦ qs.length ≤ remaining) heights index counts)
      (PcsProgram.lift (sampleQueriesAux depth fuel remaining)) heights index counts
  | 0, _ => ⟨Nat.zero_le _, rfl, rfl, rfl⟩
  | fuel + 1, remaining => by
    rw [sampleQueriesAux]
    split
    · exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩
    · rw [Calls.lift_bind]
      refine bind_keep sampleChallenge_sched fun x _ ↦ ?_
      dsimp only
      rw [Calls.lift_bind]
      refine bind_keep (sampleQueriesAux_sched depth fuel _) fun rest hrest ↦ ?_
      refine ⟨?_, rfl, rfl, rfl⟩
      show _ ≤ _
      simp only [List.length_append, List.length_map, List.length_range]
      omega

/-- The query positions: at most `count`, and the lists kept. -/
theorem sampleQueries_sched (depth count : Nat) :
    Sched (Keep (fun qs : List Nat ↦ qs.length ≤ count) heights index counts)
      (PcsProgram.lift (sampleQueries depth count)) heights index counts :=
  sampleQueriesAux_sched depth count count

end Pieces

/-! ## The program -/

section Program

/-- The rounds of a level keep the lists. -/
theorem sumcheckRounds_sched (heights : List Nat) (index : Nat) (counts : List Nat) (level : Level)
    (stateOf : E → WhirState) :
    Sched (Keep (fun _ ↦ True) heights index counts) (LeanPcs.sumcheckRounds level stateOf)
      heights index counts := by
  unfold LeanPcs.sumcheckRounds
  refine bind_keep readScalar_sched fun _ _ ↦ ?_
  refine bind_keep sampleChallenge_sched fun _ _ ↦ ?_
  exact bind_keep (sumcheck_sched _ _) fun ⟨_, _⟩ _ ↦ ⟨trivial, rfl, rfl, rfl⟩

/-- **The code switch** from `level` to `next` at matrix `index`: one commitment of the height of
the domain of `next`, one opening of matrix `index` at no more than the queries of `level`. -/
theorem codeSwitch_sched (heights : List Nat) (index : Nat) (counts : List Nat)
    (level next : Level) (eqs : List E) (s : WhirState) :
    Sched (fun _ heights' index' counts' ↦ heights' = heights ∧ index' = index + 1 ∧
        counts' = counts)
      (LeanPcs.codeSwitch index level next eqs s) (next.logDomain :: heights) index
      (level.queries :: counts) := by
  unfold LeanPcs.codeSwitch
  refine ⟨rfl, ?_⟩
  refine bind_keep (R := fun _ ↦ True) ⟨trivial, rfl, rfl, rfl⟩ fun _ _ ↦ ?_
  refine bind_keep (sampleChallenges_sched _) fun _ _ ↦ ?_
  refine bind_keep (sampleChallenges_sched _) fun _ _ ↦ ?_
  refine bind_keep readScalar_sched fun _ _ ↦ ?_
  refine bind_keep (grindProofOfWork_sched _) fun _ _ ↦ ?_
  refine bind_keep (sampleQueries_sched _ _) fun queries hq ↦ ?_
  refine bind_keep sampleChallenge_sched fun _ _ ↦ ?_
  exact ⟨rfl, hq, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- **The base case** at matrix `index`: one opening, at no more than the queries of `level`. -/
theorem baseCase_sched (heights : List Nat) (index : Nat) (counts : List Nat) (level : Level)
    (eqs : List E) (s : WhirState) :
    Sched (fun _ heights' index' counts' ↦ heights' = heights ∧ index' = index + 1 ∧
        counts' = counts)
      (LeanPcs.baseCase index level eqs s) heights index (level.queries :: counts) := by
  unfold LeanPcs.baseCase
  refine bind_keep readScalar_sched fun _ _ ↦ ?_
  refine bind_keep sampleChallenge_sched fun _ _ ↦ ?_
  refine bind_keep (readScalars_sched _) fun _ _ ↦ ?_
  refine bind_keep (grindProofOfWork_sched _) fun _ _ ↦ ?_
  refine bind_keep (sampleQueries_sched _ _) fun queries hq ↦ ?_
  refine bind_keep (sumcheck_sched _ _) fun ⟨_, _⟩ _ ↦ ?_
  refine bind_keep (require_sched _) fun _ _ ↦ ?_
  exact ⟨rfl, hq, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- **The levels of the program** from matrix `index` on: the commitments of the domains of every
level after the first, the openings of matrices `index, index + 1, …` at the queries of each
level. -/
theorem whirLevels_sched :
    ∀ (levels : List Level) (index : Nat) (stateOf : E → WhirState),
      Sched (fun _ _ _ _ ↦ True) (LeanPcs.whirLevels index levels stateOf)
        (levels.tail.map Level.logDomain) index (levels.map Level.queries)
  | [], _, _ => trivial
  | [level], index, stateOf => by
    unfold LeanPcs.whirLevels
    refine bind_keep (sumcheckRounds_sched _ _ _ level stateOf) fun ⟨eqs, s⟩ _ ↦ ?_
    exact Sched.bind _ _ _ _ (baseCase_sched [] index [] level eqs s) fun _ _ _ _ _ ↦ trivial
  | level :: next :: rest, index, stateOf => by
    unfold LeanPcs.whirLevels
    refine bind_keep (sumcheckRounds_sched _ _ _ level stateOf) fun ⟨eqs, s⟩ _ ↦ ?_
    refine Sched.bind _ _ _ _ (codeSwitch_sched (rest.map Level.logDomain) index
      ((next :: rest).map Level.queries) level next eqs s) fun ⟨s', betas⟩ hs' i' cs' h ↦ ?_
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Sched.bind _ _ _ _ (whirLevels_sched (next :: rest) (index + 1) (fun _ ↦ s'))
      fun _ _ _ _ _ ↦ trivial

end Program

/-- **The schedule of the verifier's program**: commitment `k` has the height of the domain of
level `k + 1`, and opening `k` is of matrix `k`, at no more than the queries of level `k`. -/
theorem verifyWhir_sched (levels : List Level) (claims : List (List E × E)) :
    Sched (fun _ _ _ _ ↦ True) (LeanPcs.verifyWhir levels claims)
      (levels.tail.map Level.logDomain) 0 (levels.map Level.queries) :=
  whirLevels_sched levels 0 _

end LeanPcs.Zk
