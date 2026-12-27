/-
  LeanVM.Guest.B1.LeanPcs.RunW

  Runs of leanPCS's programs between any sponges: through a grind's ground challenge, a commitment
  and a phase of openings.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Run
public import LeanVM.Guest.B1.LeanPcs.Roles

/-!
# Runs between any sponges

A level's program passes through a grind, whose challenge waits in the sponge for the next sample
(`Fs.CarriesGround`), so its run is composed of runs between sponges under any two predicates:

* `RunsW P p xs os roots a Q roots'`: `RunsWith` with the sponges' predicates; `RunsW.bind`;
* `RunsW.of_b1`: a run of the sponge alone in leanVM's typed run is one here, at any roots, so
  `RunsTo.toW`, `RunsToG.toW`, `RunsFromG.toW` bring leanVM's run lemmas;
* `runsW_commit`: a commitment reads its root's two scalars, the last word of the second zero;
* `runsW_query`: a query consumes a phase the tree's check accepts.
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes VerifierProgram Sponge dsObserve)
open _root_.LeanPcs

/-- From any Spec sponge with `P`, the program `p` reads exactly the scalars `xs` and the phases
`os`, the commitments growing from `roots` to `roots'`, and returns `a`, leaving a sponge with
`Q`. -/
def RunsW {α : Type} (P : Sponge → Prop) (p : VerifierProgram α) (xs : List E)
    (os : List (List LeanPcs.Opening)) (roots : List (Digest320 × ℕ × ℕ × ℕ)) (a : α)
    (Q : Sponge → Prop) (roots' : List (Digest320 × ℕ × ℕ × ℕ)) : Prop :=
  ∀ sp, P sp → ∀ (rest : List E) (orest : List (List LeanPcs.Opening)),
    ∃ sp', Q sp' ∧ runLeanPcs p ⟨sp, xs ++ rest, os ++ orest, roots⟩ =
        some (a, ⟨sp', rest, orest, roots'⟩)

theorem RunsW.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {P Q T : Sponge → Prop} {xs ys : List E} {os1 os2 : List (List LeanPcs.Opening)}
    {r0 r1 r2 : List (Digest320 × ℕ × ℕ × ℕ)} {a : α} {b : β}
    (h1 : RunsW P p xs os1 r0 a Q r1) (h2 : RunsW Q (f a) ys os2 r1 b T r2) :
    RunsW P (p >>= f) (xs ++ ys) (os1 ++ os2) r0 b T r2 := by
  intro sp hs rest orest
  obtain ⟨sp1, hs1, e1⟩ := h1 sp hs (ys ++ rest) (os2 ++ orest)
  obtain ⟨sp2, hs2, e2⟩ := h2 sp1 hs1 rest orest
  refine ⟨sp2, hs2, ?_⟩
  simp only [runLeanPcs] at e1 e2 ⊢
  rw [prog_bind_eq, List.append_assoc, List.append_assoc, LeanPcs.runTyped_bind, e1]
  exact e2

theorem RunsW.of_eq {α : Type} {P Q : Sponge → Prop} {p : VerifierProgram α} {xs xs' : List E}
    {os os' : List (List LeanPcs.Opening)} {r r' q q' : List (Digest320 × ℕ × ℕ × ℕ)} {a a' : α}
    (h : RunsW P p xs os r a Q q) (hx : xs = xs') (ho : os = os') (hr : r = r') (ha : a = a')
    (hq : q = q') : RunsW P p xs' os' r' a' Q q' := by
  subst hx ho hr ha hq; exact h

theorem runsW_ret {α : Type} (a : α) (P : Sponge → Prop) (roots : List (Digest320 × ℕ × ℕ × ℕ)) :
    RunsW P (pure a : VerifierProgram α) [] [] roots a P roots :=
  fun sp h _ _ ↦ ⟨sp, h, rfl⟩

theorem RunsWith.toW {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E}
    {os : List (List LeanPcs.Opening)} {r r' : List (Digest320 × ℕ × ℕ × ℕ)} {a : α}
    (h : RunsWith p s xs os r a s' r') : RunsW s.Carries p xs os r a s'.Carries r' := h

theorem RunsW.toWith {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E}
    {os : List (List LeanPcs.Opening)} {r r' : List (Digest320 × ℕ × ℕ × ℕ)} {a : α}
    (h : RunsW s.Carries p xs os r a s'.Carries r') : RunsWith p s xs os r a s' r' := h

/-! ## Runs of the sponge alone -/

/-- **A run of the sponge alone in leanVM's typed run is one in leanPCS's**, between any sponges'
predicates, at any roots. -/
theorem RunsW.of_b1 {α : Type} {p : VerifierProgram α} (hp : SpongeOnly p) {P Q : Sponge → Prop}
    {xs : List E} {a : α}
    (h : ∀ sp, P sp → ∀ (rest : List E) (os : List (List Compile.Opening))
      (roots : List (Digest256 × ℕ × ℕ × ℕ)), ∃ sp', Q sp' ∧
        B1.runId p ⟨sp, xs ++ rest, os, roots⟩ = some (a, ⟨sp', rest, os, roots⟩))
    (roots : List (Digest320 × ℕ × ℕ × ℕ)) : RunsW P p xs [] roots a Q roots := by
  intro sp hs rest orest
  obtain ⟨sp', hs', hr⟩ := h sp hs rest [] []
  have hr' : B1.runTyped (m := Id) keccak256 keccakF1600 p ⟨sp, xs ++ rest, [], []⟩ =
      some (a, ⟨sp', rest, [], []⟩) := hr
  refine ⟨sp', hs', ?_⟩
  rw [List.nil_append, runLeanPcs, runTyped_spongeOnly keccak256 _ keccakF1600 hp sp (xs ++ rest) [] []
    orest roots, hr']
  rfl

theorem _root_.LeanVM.Guest.B1.RunsTo.toW {α : Type} {p : VerifierProgram α} (hp : SpongeOnly p)
    {s s' : Fs} {xs : List E} {a : α} (h : B1.RunsTo p s xs a s')
    (roots : List (Digest320 × ℕ × ℕ × ℕ)) : RunsW s.Carries p xs [] roots a s'.Carries roots :=
  RunsW.of_b1 hp h roots

theorem _root_.LeanVM.Guest.B1.RunsToG.toW {α : Type} {p : VerifierProgram α} (hp : SpongeOnly p)
    {s : Fs} {xs : List E} {a : α} {S : KeccakState} {c : E} (h : RunsToG p s xs a S c)
    (roots : List (Digest320 × ℕ × ℕ × ℕ)) :
    RunsW s.Carries p xs [] roots a (Fs.CarriesGround S c) roots :=
  RunsW.of_b1 hp h roots

theorem _root_.LeanVM.Guest.B1.RunsFromG.toW {α : Type} {p : VerifierProgram α} (hp : SpongeOnly p)
    {S : KeccakState} {c : E} {xs : List E} {a : α} {s' : Fs} (h : RunsFromG p S c xs a s')
    (roots : List (Digest320 × ℕ × ℕ × ℕ)) :
    RunsW (Fs.CarriesGround S c) p xs [] roots a s'.Carries roots :=
  RunsW.of_b1 hp h roots

theorem spongeOnly_sampleQueriesAux (depth : ℕ) :
    ∀ fuel remaining : ℕ, SpongeOnly (sampleQueriesAux depth fuel remaining)
  | 0, _ => .ret []
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · exact .ret []
    · refine spongeOnly_sampleChallenge.bind fun x ↦ ?_
      exact (spongeOnly_sampleQueriesAux depth fuel _).bind fun rest ↦ .ret _

/-- `sampleQueries` moves the sponge alone. -/
theorem spongeOnly_sampleQueries (depth count : ℕ) : SpongeOnly (sampleQueries depth count) :=
  spongeOnly_sampleQueriesAux depth count count

theorem spongeOnly_sampleChallenges : ∀ n, SpongeOnly (VerifierProgram.sampleChallenges n)
  | 0 => .ret []
  | n + 1 => spongeOnly_sampleChallenge.bind fun x ↦
      (spongeOnly_sampleChallenges n).bind fun xs ↦ .ret (x :: xs)

/-! ## A commitment and a query -/

/-- **A commitment** reads its root's two scalars, the last word of the second zero, absorbs them
and appends the root they encode with its shape. -/
theorem runsW_commit (s : Fs) (x0 x1 : E) (h1 : x1.c2 = 0) (height width row : ℕ)
    (roots : List (Digest320 × ℕ × ℕ × ℕ)) :
    RunsW s.Carries (VerifierProgram.readCommitment height width row) [x0, x1] [] roots ()
      ((s.absorb x0 dsObserve).absorb x1 dsObserve).Carries
      (roots ++ [(rootOfScalars (x0, x1), height, width, row)]) := by
  intro sp hs rest orest
  have hc1 := carries_absorb hs x0 dsObserve
  have hc2 := carries_absorb hc1 x1 dsObserve
  refine ⟨_, hc2, ?_⟩
  obtain ⟨st, p, g⟩ := sp
  have hg : g = none := hs.2.2
  subst hg
  simp only [runLeanPcs, VerifierProgram.readCommitment, LeanPcs.runTyped, List.cons_append,
    List.nil_append, h1, ↓reduceIte]
  rfl

/-- **A query** consumes one phase the tree's check accepts against commitment `i`, and returns its
rows. -/
theorem runsW_query (P : Sponge → Prop) (roots : List (Digest320 × ℕ × ℕ × ℕ)) {i : ℕ}
    {root : Digest320} {height width row : ℕ} (hi : roots[i]? = some (root, height, width, row))
    (ps : List ℕ) (phase : List LeanPcs.Opening) {rows : List (List K)}
    (hopen : LeanPcs.openPhaseWithHash (m := Id) treeHash root height width row ps phase =
      some rows) :
    RunsW P (VerifierProgram.queryOpenings i ps) [] [phase] roots rows P roots := by
  intro sp hs rest orest
  refine ⟨sp, hs, ?_⟩
  rw [runLeanPcs, VerifierProgram.queryOpenings, List.nil_append, List.singleton_append]
  exact (LeanPcs.runTyped_query_eq_some_iff _ _ i ps _ _ _).mpr
    ⟨root, height, width, row, phase, orest, rows, hi, rfl, hopen, rfl⟩

end LeanVM.Guest.B1.LeanPcs

end
