module

public import LeanVM.Protocol.EndToEnd.Sound.Moves
public import Spec.Schemes.LeanPcsVerifier

/-!
# The prover moves of leanPCS's verifier

leanVM's `Moves` on `verifyWhir`: every proof of work of the opening asks for at most `B` bits,
for `B` at least the query grind and every fold grind of the levels, and is followed at once by
a challenge: a fold grind by its fold challenge, a query grind by the first query sample of a
level that queries.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound

variable {B : ℕ}

/-- **The fold rounds**: each round's grind is followed by its fold challenge. -/
theorem moves_foldRounds {bits : ℕ} (hb : bits ≤ B) : ∀ (rounds : ℕ) (claim : E),
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (foldRounds bits rounds claim)
  | 0, _ => Moves.pure trivial
  | rounds + 1, claim =>
    Moves.seq' (Moves.liftTrue (moves_sumcheckRoundPoly 3 claim none)) fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ hb)
        (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
          Moves.seq' (moves_foldRounds hb rounds _) fun r _ ↦ by
            obtain ⟨point, final⟩ := r
            exact Moves.pure trivial)
        fun _ _ _ ↦ trivial

/-- **The levels**: each fold grind is followed by its fold challenge, each query grind by its
level's first query sample. -/
theorem moves_whirLevels (hB : Whir.queryGrindingBits ≤ B) (logN laneFolds : ℕ)
    (evaluateBasis : List E → E) :
    ∀ (index : ℕ) (levels : List Level),
      (∀ l ∈ levels, l.whir.queries ≠ 0 ∧ l.foldGrindingBits ≤ B) → ∀ (s : WhirState),
      Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
        (whirLevels logN laneFolds evaluateBasis index levels s)
  | _, [], _, _ => Moves.fail
  | index, ⟨level, bits⟩ :: rest, hq, s => by
    have hq0 : level.queries ≠ 0 := (hq _ List.mem_cons_self).1
    have hb : bits ≤ B := (hq _ List.mem_cons_self).2
    refine Moves.seq' (moves_foldRounds hb _ _) fun r _ ↦ ?_
    obtain ⟨alphas, claim⟩ := r
    cases rest with
    | nil =>
      exact Moves.seq' (Moves.readN _) fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ hB)
          (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux _ _ _)) fun _ _ ↦
            Moves.seq' (Moves.queryP _ _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
              Moves.seq' (Moves.liftTrue (moves_sumcheck _ _ _)) fun r _ ↦ by
                obtain ⟨tail, claim⟩ := r
                exact Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial)
          fun _ _ _ ↦ startsSample_sampleQueries hq0 _
    | cons next rest' =>
      obtain ⟨next, nextBits⟩ := next
      exact Moves.seq' (Moves.commitP trivial _ _ _) fun _ _ ↦
        Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
          Moves.seq (Moves.grindP fun _ ↦ hB)
            (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux _ _ _))
              fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
                Moves.seq' (Moves.queryP _ _) fun _ _ ↦
                  moves_whirLevels hB logN laneFolds evaluateBasis (index + 1)
                    (⟨next, nextBits⟩ :: rest') (fun l hl ↦ hq l (List.mem_cons_of_mem _ hl)) _)
            fun _ _ _ ↦ startsSample_sampleQueries hq0 _

/-- **The opening**: the moves of `verifyWhir` on levels that query, with grinds of at most `B`
bits. -/
theorem moves_verifyWhir (hB : Whir.queryGrindingBits ≤ B) (levels : List Level)
    (hq : ∀ l ∈ levels, l.whir.queries ≠ 0 ∧ l.foldGrindingBits ≤ B) (n : ℕ) (point : List E)
    (value : E) (oodPoint : List E) (oodValue : E) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (verifyWhir levels n point value oodPoint oodValue) :=
  Moves.seq' Moves.sampleE fun _ _ ↦ moves_whirLevels hB _ _ _ _ _ hq _

end LeanPcs.Complete

end
