/-
  LeanPcs.WithHash

  leanPCS's verifier is the compiled reading of its program at leanPCS's hash kit.
-/

module

public import LeanVM.Pcs.Kit
public import LeanVM.Protocol.Compile.Rom.RunC

/-!
# leanPCS's run at its hash kit

The statement reads leanPCS's verifier program in the tree of SHAKE256-320 (`LeanPcs.openWith`,
`LeanPcs.run`). These are the compiled reading at leanPCS's hash kit (`LeanPcs.kit`) that the
random-oracle theorem of the compiled verifier is about, with the hash SHAKE256-320 over the
permutation and the stock completion:

* the tree: `pairUp_eq`, `climbLevels_eq`, the statement's level and climb are the tree's at five
  words (`Merkle.pairUp`, `Merkle.climbLevels`);
* `openWith_eq`: an opening is `openWithHashC`'s, its leaves kept;
* `run_eq`: a run is `runWithHashC`'s, on the state of a run at the kit (`PcsState.toRun`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom

/-! ## The tree -/

theorem digestBytes_eq (digest : Digest320) : digestBytes digest = Merkle.digestBytes digest := rfl

theorem takeDigestBack_eq (bytes : Bytes) :
    takeDigestBack bytes = Merkle.takeDigestBack bytes := rfl

theorem beside_eq (i : ℕ) (node sibling : Digest320) :
    beside i node sibling = Merkle.beside i node sibling := rfl

/-- The statement's level of an opening is the level of the tree at five words. -/
theorem pairUp_eq : ∀ (nodes : List (ℕ × Digest320)) (bytes : Bytes),
    pairUp nodes bytes = Merkle.pairUp nodes bytes
  | [], bytes => by rw [pairUp, Merkle.pairUp]
  | [(i, node)], bytes => by rw [pairUp, Merkle.pairUp, takeDigestBack_eq]; rfl
  | (i, node) :: (j, next) :: tl, bytes => by
    rw [pairUp, Merkle.pairUp]
    simp only [pairUp_eq tl, pairUp_eq ((j, next) :: tl), takeDigestBack_eq, beside_eq]
termination_by nodes => nodes.length

section Run

variable {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)

/-- The statement's climb of the levels is the climb of the tree at five words, the levels'
pairs dropped. -/
theorem climbLevels_eq : ∀ (height : ℕ) (nodes : List (ℕ × Digest320)) (bytes : Bytes),
    climbLevels π height nodes bytes =
      (Option.map fun r ↦ r.2) <$> Merkle.climbLevels (shake256_320With π) height nodes bytes
  | 0, nodes, bytes => by simp [climbLevels, Merkle.climbLevels]
  | height + 1, nodes, bytes => by
    simp only [climbLevels, Merkle.climbLevels, pairUp_eq]
    rcases Merkle.pairUp nodes bytes with _ | ⟨pairs, b⟩
    · simp
    · simp only [map_bind, climbLevels_eq height, hashPairWith, digestBytes_eq]
      refine bind_congr fun up ↦ ?_
      rw [map_eq_pure_bind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | ⟨levels, top, rest⟩ <;> simp

/-- **An opening of the statement is the opening at the kit's width with the identity
completion**, its leaves kept. -/
theorem openWith_eq (root : Digest320) (height width row : ℕ) (positions : List ℕ)
    (bytes : Bytes) :
    openWith π root height width row positions bytes =
      (Option.map fun r ↦ (r.1.map (·.leaf), r.2)) <$>
        openWithHashC (shake256_320With π) root height width row (fun _ leaf ↦ leaf) positions
          bytes := by
  rw [openWithHashC_eq]
  unfold openWith
  change (match readLeavesC width row (fun _ leaf ↦ leaf) (distinctPositions positions) [] bytes
    with
    | none => pure none
    | some (leaves, bytes) => _) = _
  rcases readLeavesC width row (fun _ leaf ↦ leaf) (distinctPositions positions) [] bytes with
    _ | ⟨leaves, b0⟩
  · simp
  · simp only [climbLevels_eq, map_bind, bind_map_left, hashLeafWith]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    rcases r with _ | ⟨levels, top, rest⟩
    · simp only [Option.map_none, map_pure]
    · simp only [Option.map_some]
      split
      · simp only [map_pure, Option.map_some, List.map_map]
        rfl
      · simp only [map_pure, Option.map_none]

/-- **A run of the statement is the compiled reading at leanPCS's hash kit**, with SHAKE256-320
over the permutation for the hash and the stock completion, whatever history it carries. -/
theorem run_eq {α : Type} (p : VerifierProgram α) :
    ∀ (s : PcsState) (h : List Ev),
      run π p s = (Option.map fun r ↦ (r.1, r.2.toPcs)) <$>
        runWithHashC kit Completion.stock (shake256_320With π) π p s.toRun h := by
  induction p with
  | ret a => intro s h; simp [run, runWithHashC]
  | fail => intro s h; simp [run, runWithHashC]
  | read k ih =>
    intro s h
    simp only [run, runWithHashC, PcsState.toRun]
    rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      exact bind_congr fun sp ↦ ih x ⟨sp, rest, s.roots⟩ _
    · simp
  | sample k ih =>
    intro s h
    simp only [run, runWithHashC, PcsState.toRun, map_bind]
    exact bind_congr fun r ↦ ih r.1 ⟨r.2, s.proof, s.roots⟩ _
  | grind bits k ih =>
    intro s h
    simp only [run, runWithHashC, PcsState.toRun]
    rcases takeScalar s.proof with _ | ⟨n, rest⟩ <;> rcases s.sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih ⟨r.2, rest, s.roots⟩ _
      · simp
    · simp
  | commit height width row k ih =>
    intro s h
    simp only [run, runWithHashC, PcsState.toRun, kit_takeRoot, kit_scalars]
    rcases ht : takeRoot s.proof with _ | ⟨root, low, high, rest⟩ <;>
      rcases s.sponge.ground with _ | g
    · simp
    · simp
    · obtain ⟨hs, -⟩ := takeRoot_eq_some ht
      simp only [Option.map_some, hs, map_bind]
      exact bind_congr fun sp0 ↦ bind_congr fun sp1 ↦
        ih ⟨sp1, rest, s.roots ++ [(root, height, width, row)]⟩ _
    · simp
  | query i ps k ih =>
    intro s h
    simp only [run, runWithHashC, PcsState.toRun]
    rcases s.roots[i]? with _ | ⟨root, height, width, row⟩
    · simp
    · simp only [openWith_eq, map_bind, bind_map_left,
        show Completion.stock h = (fun _ leaf ↦ leaf) from rfl]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ⟨openings, rest⟩
      · simp
      · exact ih _ ⟨s.sponge, rest, s.roots⟩ _

end Run

end LeanPcs

end
