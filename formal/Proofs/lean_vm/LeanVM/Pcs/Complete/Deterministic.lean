module

public import LeanVM.Pcs.Complete.Levels
public import LeanVM.Pcs.Complete.Moves
public import LeanVM.Pcs.Complete.Coupling
import LeanVM.Prover.Ntt

/-!
# The honest opening is accepted, for every permutation

For every permutation `π` (in `Id`), on a valid shape:

* `commit_eq`: the commitment is made, the tree of the level-`0` word with the value of the
  words at the out-of-domain point of its root;
* `verifyFoldsWith_prove`: the verifier accepts every proof `prove` returns on that commitment,
  with every byte read (`follows_verifyWhir`, `moves_verifyWhir`, `run_runFrom`).

So `prove` fails only at a proof-of-work search that finds no nonce below the fuel.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
  LeanVM.Protocol.Compile LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete
  LeanVM.Protocol.EndToEnd LeanVM.Prover LeanVM.Prover.Enc

variable (π : KeccakState → Id KeccakState)

private theorem mapM_id' {α β : Type} (f : α → Id β) : ∀ l : List α, l.mapM f = l.map f
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, mapM_id' f l]; rfl

/-- The out-of-domain point has `n` coordinates. -/
theorem length_oodPointWith (shape : Shape) (root : Digest320) :
    List.length (oodPointWith (M := Id) π shape root) = shape.n := by
  unfold oodPointWith
  rw [mapM_id']
  simp

/-- The level-`0` word of the words. -/
abbrev word0 (shape : Shape) (words : Vector K (2 ^ shape.n)) : Word :=
  stackWordFast shape.n shape.logInvRate words.toArray

/-- The tree of level `0` over `π`. -/
abbrev tree0 (shape : Shape) (first : Level) (words : Vector K (2 ^ shape.n)) : Prover.Tree :=
  treeOf π (levelHeight shape.n first.whir) (word0 shape words)

/-- **The commitment on a shape with levels**: the tree of the level-`0` word, its root, and the
value of the words at the out-of-domain point of the root. -/
theorem commit_eq {shape : Shape} {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest))
    (words : Vector K (2 ^ shape.n)) :
    Prover.commit (M := Id) π shape words =
      some ⟨words, ⟨(tree0 π shape first words).root, multilinearEval (words.toList.map ofK)
        (oodPointWith (M := Id) π shape (tree0 π shape first words).root)⟩,
        tree0 π shape first words⟩ := by
  unfold Prover.commit
  simp only [hl]
  rfl

/-- The level-`0` word fits its commitment, every lane carried. -/
theorem rowShaped_word0 {shape : Shape} (hs : shape.Valid) (words : Vector K (2 ^ shape.n)) :
    RowShaped (2 ^ laneBits) (2 ^ laneBits) (word0 shape words) := by
  have hn64 : shape.n ≤ 64 := le_trans hs.2.1 (by decide)
  rw [word0, show stackWordFast shape.n shape.logInvRate words.toArray =
    stackWord shape.n shape.logInvRate (columnOf words) from
      stackWordFast_eq hn64 shape.logInvRate (columnOf words)]
  exact rowShaped_self.mpr (wellShaped_stackWord _ _ _)

/-- **The verifier accepts every proof the honest prover returns**: on a valid shape, for the
commitment `commit` makes over `π` and every point, a proof of `prove` over `π` is accepted by
`verifyFoldsWith` over `π`, every byte read. -/
theorem verifyFoldsWith_prove {shape : Shape} (hs : shape.Valid) (words : Vector K (2 ^ shape.n))
    {c : Prover.Committed shape} (hc : Prover.commit (M := Id) π shape words = some c)
    (point : Vector E shape.n) (fuel : ℕ) {proof : Proof}
    (hp : Prover.prove (M := Id) π c point fuel = some proof) :
    ∃ folds, verifyFoldsWith (M := Id) π shape c.commitment (c.claimAt point) proof =
      some folds := by
  obtain ⟨first, rest, hl, hf, hr, hok, hq⟩ := exists_ladder hs
  rw [commit_eq π hl words] at hc
  obtain rfl := Option.some.inj hc
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  dsimp only at hf hr
  subst hf hr
  set root := (tree0 π shape ⟨⟨laneBits, shape.logInvRate, queries⟩, bits⟩ words).root with hroot
  set ood : List E := oodPointWith (M := Id) π shape root with hood
  have hfollow := follows_verifyWhir hs hl words point.toList ood (by simp)
    (length_oodPointWith π shape root)
  have hmoves := moves_verifyWhir (B := Whir.queryGrindingBits) le_rfl _ hq shape.n point.toList
    (multilinearEval (words.toList.map ofK) point.toList) ood
    (multilinearEval (words.toList.map ofK) ood)
  have hrows : RowsOK [(shape.n - laneBits + shape.logInvRate, 2 ^ laneBits, word0 shape words)]
      [2 ^ laneBits] := List.Forall₂.cons (rowShaped_word0 hs words) List.Forall₂.nil
  unfold Prover.prove at hp
  simp only [hl] at hp
  obtain ⟨res, s', hrun, hs', -⟩ := run_runFrom π fuel _ _ _ _ _ proof hfollow hmoves hrows
    (.inl rfl) hp
  refine ⟨res, ?_⟩
  unfold verifyFoldsWith
  simp only [hl]
  have key : ∀ o : Option (List E × PcsState), o = some (res, s') →
      (match o with
        | some (folds, s) => if s.proof.isEmpty then some folds else none
        | none => none) = some res := by
    rintro _ rfl
    simp [hs']
  have h := key _ hrun
  exact h

end LeanPcs.Complete

end
