/-
  LeanVM.Guest.B1.Whir.LevelRun

  The Spec's run of a non-final level after its folds (`levelNext`), from the words, the grinds'
  passing nonces and the openings the guest's blocks name.
-/

module

public import LeanVM.Protocol.KeccakHash
public import LeanVM.Guest.B1.Whir.LevelSpec
import LeanVM.Guest.B1.Whir.Run
public import LeanVM.Guest.B1.Whir.Squeezes
public import LeanVM.Guest.B1.Whir.Commit
public import LeanVM.Guest.B1.Whir.Interface
import LeanVM.Guest.B1.Common.Run

/-!
# A non-final level's run (V: `whirLevels`, the `next :: _` arm)

`levelNext_run`: from a sponge, the next root's halves `x0, x1` read and absorbed (the
commitment appended), the OOD point squeezed (`oodPt`), its value and the query nonce read, the
query grind passing, the positions sampled from its challenge (`sampleQueries_runG`), `λ` the next
squeeze, and one phase of openings at the positions passing `openOneWithHash`: `levelNext` returns
the glued state.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Runs between any sponges -/

/-- From any Spec sponge with `P`, the program `p` reads exactly the words `xs` and the phases
`os`, the commitments growing from `roots` to `roots'`, and returns `a`, leaving a sponge with
`Q`: `RunsWith`, `RunsTo`, `RunsToG`, `RunsFromG` with their sponges' predicates. -/
def RunsW {α : Type} (P : Sponge → Prop) (p : VerifierProgram α) (xs : List E)
    (os : List (List Opening)) (roots : List (Digest256 × ℕ × ℕ × ℕ)) (a : α) (Q : Sponge → Prop)
    (roots' : List (Digest256 × ℕ × ℕ × ℕ)) : Prop :=
  ∀ sp, P sp → ∀ (rest : List E) (orest : List (List Opening)),
    ∃ sp', Q sp' ∧ runId p ⟨sp, xs ++ rest, os ++ orest, roots⟩ = some (a, ⟨sp', rest, orest, roots'⟩)

theorem RunsW.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {P Q T : Sponge → Prop} {xs ys : List E} {os1 os2 : List (List Opening)}
    {r0 r1 r2 : List (Digest256 × ℕ × ℕ × ℕ)} {a : α} {b : β}
    (h1 : RunsW P p xs os1 r0 a Q r1) (h2 : RunsW Q (f a) ys os2 r1 b T r2) :
    RunsW P (p >>= f) (xs ++ ys) (os1 ++ os2) r0 b T r2 := by
  intro sp hs rest orest
  obtain ⟨sp1, hs1, e1⟩ := h1 sp hs (ys ++ rest) (os2 ++ orest)
  obtain ⟨sp2, hs2, e2⟩ := h2 sp1 hs1 rest orest
  refine ⟨sp2, hs2, ?_⟩
  rw [prog_bind_eq, run_bind, List.append_assoc, List.append_assoc, e1]
  exact e2

theorem RunsW.of_eq {α : Type} {P Q : Sponge → Prop} {p : VerifierProgram α} {xs xs' : List E}
    {os os' : List (List Opening)} {r r' q q' : List (Digest256 × ℕ × ℕ × ℕ)} {a a' : α}
    (h : RunsW P p xs os r a Q q) (hx : xs = xs') (ho : os = os') (hr : r = r') (ha : a = a')
    (hq : q = q') : RunsW P p xs' os' r' a' Q q' := by
  subst hx ho hr ha hq; exact h

theorem RunsTo.toW {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E} {a : α}
    (h : RunsTo p s xs a s') (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    RunsW s.Carries p xs [] roots a s'.Carries roots :=
  fun sp hs rest orest ↦ h sp hs rest ([] ++ orest) roots

theorem RunsToG.toW {α : Type} {p : VerifierProgram α} {s : Fs} {xs : List E} {a : α}
    {S : KeccakState} {c : E} (h : RunsToG p s xs a S c) (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    RunsW s.Carries p xs [] roots a (Fs.CarriesGround S c) roots :=
  fun sp hs rest orest ↦ h sp hs rest ([] ++ orest) roots

theorem RunsFromG.toW {α : Type} {p : VerifierProgram α} {S : KeccakState} {c : E} {xs : List E}
    {a : α} {s' : Fs} (h : RunsFromG p S c xs a s') (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    RunsW (Fs.CarriesGround S c) p xs [] roots a s'.Carries roots :=
  fun sp hs rest orest ↦ h sp hs rest ([] ++ orest) roots

theorem RunsWith.toW {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E}
    {os : List (List Opening)} {r r' : List (Digest256 × ℕ × ℕ × ℕ)} {a : α}
    (h : RunsWith p s xs os r a s' r') : RunsW s.Carries p xs os r a s'.Carries r' := h

theorem RunsW.toWith {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E}
    {os : List (List Opening)} {r r' : List (Digest256 × ℕ × ℕ × ℕ)} {a : α}
    (h : RunsW s.Carries p xs os r a s'.Carries r') : RunsWith p s xs os r a s' r' := h

/-! ## The level -/

/-- **A non-final level after its folds runs** (`levelNext`): the words `x0, x1` (the next root's
halves), the OOD value `y0` and the query nonce `nn`; the OOD point the root's squeezes
(`oodPt`); the query grind passing; the positions sampled from its challenge and `λ` the next
squeeze; one phase of openings at the positions, each leading with the commitment's zeros and
passing `openOneWithHash` against commitment `index`'s root. It returns the glued state. -/
theorem levelNext_run (logN index : ℕ) (level next : Whir.Level) (s : WhirState) (alphas : List E)
    (F : Fs) (R : List (Digest256 × ℕ × ℕ × ℕ)) {root : Digest256}
    {height width row : ℕ} (hi : R[index]? = some (root, height, width, row)) (x0 x1 y0 nn : E)
    (hx0 : x0.limb 2 = 0) (hx1 : x1.limb 2 = 0)
    (hP : 1 ≤ 192 / (logN - s.alphas.length + level.logInvRate)) (hQ : 0 < level.queries)
    (hok : ((oodPt F x0 x1 (logN - s.alphas.length)).2.absorb y0 dsObserve).GrindOk
      Whir.queryGrindingBits nn)
    (qs : List ℕ) (hqs : qs = sqPositions (logN - s.alphas.length + level.logInvRate)
      (sqSample (challengeOf (oodQ F x0 x1 (logN - s.alphas.length) y0 nn))
        (oodQ F x0 x1 (logN - s.alphas.length) y0 nn)) level.queries)
    (F3 : Fs) (hF3 : F3 = ((⟨oodQ F x0 x1 (logN - s.alphas.length) y0 nn, []⟩ : Fs).squeezeN
        (sqCount (192 / (logN - s.alphas.length + level.logInvRate)) level.queries - 1)).2)
    (os : List Opening) (hl : os.length = qs.length) (hrow : row ≤ width)
    (hz : ∀ o ∈ os, o.leaf.take (width - row) = List.replicate (width - row) 0)
    (hopen : ∀ k (hk : k < qs.length) (ho : k < os.length),
      Id.run (Compile.openOneWithHash (m := Id) keccak256 root height width qs[k] os[k]) = true)
    (hidx : os.map Opening.leafIndex = qs) :
    RunsWith (levelNext logN index level next s alphas) F [x0, x1, y0, nn] [os] R
      (glueLevel s F3.squeeze.1 (logN - s.alphas.length) (oodPt F x0 x1 (logN - s.alphas.length)).1
        y0 qs (powers F3.squeeze.1 qs.length)
        (levelBatched index alphas (os.map (·.leaf)) F3.squeeze.1 qs.length))
      F3.squeeze.2
      (R ++ [(digestFromHalves (x0, x1),
        (levelHeight (logN - s.alphas.length) next, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold))]) := by
  set mu := logN - s.alphas.length with hmud
  set R' := R ++ [(digestFromHalves (x0, x1),
    (levelHeight mu next, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold))] with hR'
  have hi' : R'[index]? = some (root, height, width, row) := by
    rw [hR', List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi
  have h1 := RunsWith.toW (runsWith_commitP F x0 x1 hx0 hx1 (levelHeight mu next) (3 * 2 ^ next.fold)
    (3 * 2 ^ next.fold) R)
  have h2 := RunsTo.toW (runsTo_sampleN mu (F.absorbAll [x0, x1] dsObserve)) R'
  set G := (oodPt F x0 x1 mu).2 with hG
  have h3 := RunsTo.toW (runsTo_readE G y0) R'
  have hb1 : Whir.queryGrindingBits ≠ 0 := by native_decide
  have h4 := RunsToG.toW (runsToG_grind hb1 (G.absorb y0 dsObserve) nn hok) R'
  set S := oodQ F x0 x1 mu y0 nn with hS
  have hSe : (G.absorb y0 dsObserve).nonceState nn = S := rfl
  rw [hSe] at h4
  have h5 : RunsW (Fs.CarriesGround S (challengeOf S))
      (sampleQueries (mu + level.logInvRate) level.queries) [] [] R' qs F3.Carries R' := by
    rw [hqs, hF3]
    exact RunsFromG.toW (sampleQueries_runG (mu + level.logInvRate) level.queries hP hQ
      S (challengeOf S)) R'
  have h6 := RunsTo.toW (runsTo_sampleE F3) R'
  have h7 := RunsWith.toW (runsWith_queryP F3.squeeze.2 R' hi' hrow qs os hl hz hopen hidx)
  have h8 := RunsWith.toW (runsWith_ret (glueLevel s F3.squeeze.1 mu (oodPt F x0 x1 mu).1 y0 qs
    (powers F3.squeeze.1 qs.length)
    (levelBatched index alphas (os.map (·.leaf)) F3.squeeze.1 qs.length)) F3.squeeze.2 R')
  refine RunsW.toWith (RunsW.of_eq (h1.bind (h2.bind (h3.bind (h4.bind (h5.bind (h6.bind
    (h7.bind h8))))))) ?_ ?_ rfl rfl rfl)
  · simp
  · simp

end
end LeanVM.Guest.B1.Whir
