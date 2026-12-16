module

public import Spec.Schemes.LeanPcsProver
public import LeanVM.Protocol.WithHashBridge
public import LeanVM.Protocol.OpenWithHash
public import Common.MonadMorphism

/-!
# The honest prover of leanPCS with a hash of its own

The statement's `Prover.commit` and `Prover.prove` hash with Keccak-256 over the permutation they are
given. Here the Merkle hashing (the leaves and the nodes of every tree the prover builds, and
the leaves and the nodes the verifier's run inside `prove` hashes) is a call `H` of its own, beside
the permutation `F`, which also computes the out-of-domain points and the claim's IV as Keccak-256
over `F`, runs the duplex and grinds. With `H = keccak256With F` they are the statement's
(`commit_eq_withHash`, `prove_eq_withHash`), and every form here commutes with a monad morphism
(`commitWithHash_natural`, `proveWithHash_natural`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)

/-! ## The verifier's run -/

section Run

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest256) (F : KeccakState → M KeccakState)

/-- `openWith` with the leaf and node digests `H`. -/
def pcsOpenWithHash (root : Digest256) (height width row : Nat) (complete : Nat → List K → List K)
    (positions : List Nat) (bytes : Bytes) : M (Option (List Opening × Bytes)) := do
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let leaves? := distinct.foldlM (m := Option) (init := (([] : List (Nat × List K)), bytes))
    fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, complete q (List.replicate (width - row) 0 ++ words))], bytes)
  match leaves? with
  | none => pure none
  | some (leaves, bytes) => do
    let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))
    match ← climbLevelsWithHash H height nodes bytes with
    | none => pure none
    | some (levels, top, bytes) =>
      if top.all (·.2 = root) then
        pure (some (positions.map (fun q ↦
          ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [],
            levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)⟩), bytes))
      else pure none

/-- `run` with the Merkle digests `H` and the duplex over `F`. -/
def pcsRunWithHash {A : Type} : PcsProgram A → VerifierProgramState →
    M (Option (A × VerifierProgramState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb F s.sponge x dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x] }
      pcsRunWithHash (k x) { s with sponge := sponge, proof := rest, read := read }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze F s.sponge
    pcsRunWithHash (k c) { s with sponge := sponge }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce F s.sponge n
      let read := { s.read with scalars := s.read.scalars ++ [n] }
      if powOk bits pow then
        pcsRunWithHash k { s with sponge := sponge, proof := rest, read := read }
      else pure none
    | _, _ => pure none
  | .commit height width row k, s => match takeDigest s.proof, s.sponge.ground with
    | some (root, rest), none => do
      let (x0, x1) := digestHalves root
      let sponge ← absorb F s.sponge x0 dsObserve
      let sponge ← absorb F sponge x1 dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x0, x1] }
      let roots := s.roots ++ [(root, height, width, row)]
      pcsRunWithHash k { s with sponge := sponge, proof := rest, roots := roots, read := read }
    | _, _ => pure none
  | .query i ps complete k, s => match s.roots[i]? with
    | some (root, height, width, row) => do
      match ← pcsOpenWithHash H root height width row complete ps s.proof with
      | some (openings, rest) =>
        let read := { s.read with openings := s.read.openings ++ [openings] }
        pcsRunWithHash (k (openings.map (·.leaf))) { s with proof := rest, read := read }
      | none => pure none
    | none => pure none

end Run

namespace Prover

section Run

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest256) (F : KeccakState → M KeccakState)

/-- `LeanPcs.Prover.runFrom` with the Merkle digests `H` and the duplex and the grinds over `F`. -/
def runFromWithHash (fuel : Nat) {A B : Type} :
    PcsProgram A → Option (Script B) → Sponge → List (Tree × Nat) → M (Option Bytes)
  | .ret _, _, _, _ => pure (some [])
  | .fail, _, _, _ => pure (some [])
  | .read k, S, sp, cs => do
    let sp' ← absorb F sp (Script.msgOf S) dsObserve
    let rest ← runFromWithHash fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (rest.map ((Script.msgOf S).toBytes ++ ·))
  | .sample k, S, sp, cs => do
    let (challenge, sponge) ← squeeze F sp
    runFromWithHash fuel (k challenge) (Script.afterSample challenge S) sponge cs
  | .grind bits k, S, sp, cs => do
    match ← findNonceM F bits sp fuel with
    | none => pure none
    | some n => do
      let (_, sponge) ← absorbNonce F sp n
      let rest ← runFromWithHash fuel k (Script.afterGrind S) sponge cs
      pure (rest.map (n.toBytes ++ ·))
  | .commit ht _ row k, S, sp, cs => do
    let tree ← LeanVM.Prover.buildTreeWithHash H ht (Script.wordOf S)
    let sp0 ← absorb F sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb F sp0 (digestHalves tree.root).2 dsObserve
    let rest ← runFromWithHash fuel k (Script.afterCommit S) sp1 (cs ++ [(tree, row)])
    pure (rest.map (digestBytes tree.root ++ ·))
  | .query i ps _ k, S, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some (tree, row) => do
      let rows := ps.map fun x ↦ tree.word (x % 2 ^ tree.height)
      let rest ← runFromWithHash fuel (k rows) (Script.afterQuery rows S) sp cs
      let rowTree := { tree with word := fun x ↦ (tree.word x).take row }
      pure (rest.map (· ++ rowTree.openingBytes row ps))

/-- `Prover.commit` with the tree's digests `H`; the out-of-domain points are Keccak-256 over `F`. -/
def commitWithHash (shape : Shape) (words : Vector K (2 ^ shape.n))
    (randomness : LaneRandomness K) : M (Option (Committed shape)) :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => do
    let lanes := levelLanes first words.toArray randomness
    let tree ← LeanVM.Prover.buildTreeWithHash H first.logDomain (encodeFirst first lanes)
    let oodPoints ← oodPointsWith F shape tree.root
    let wordTable := words.toList.map ofK
    let oodValues := (multilinearEval wordTable oodPoints.1, multilinearEval wordTable oodPoints.2)
    return some ⟨words, randomness, ⟨tree.root, oodValues⟩, tree⟩
  | _ => pure none

/-- `Prover.prove` with the Merkle digests `H`, of the prover's trees and of the verifier's run; the
out-of-domain points, the claim's seed, the duplex and the grinds are over `F`. -/
def proveWithHash {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : Nat) : M (Option Proof) :=
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let claim := committed.claimAt point
    let oodPoints ← oodPointsWith F shape committed.commitment.root
    let seed ← claimSeedWith F shape committed.commitment claim
    let claims := inputClaims committed.commitment claim oodPoints
    let verifier := verifyWhir levels claims
    let lanes := levelLanes first committed.words.toArray committed.randomness
    let prover := proveWhir levels lanes claims coins
    let trees := [(committed.tree, shape.lanes)]
    match ← runFromWithHash H F fuel verifier (some prover) ⟨seed, [], none⟩ trees with
    | none => pure none
    | some proof =>
      let roots := [(committed.commitment.root, first.logDomain, shape.lanes, shape.lanes)]
      match ← pcsRunWithHash H F verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
      | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
      | none => pure none
  | _ => pure none

end Run

end Prover

/-! ## The statement's forms are these at Keccak-256 -/

section Bridge

variable {M : Type → Type} [Monad M] (F : KeccakState → M KeccakState)

/-- The statement's opening of a commitment is `pcsOpenWithHash` at Keccak-256. -/
theorem openWith_eq_withHash (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) :
    openWith F root height width row complete ps bytes =
      pcsOpenWithHash (keccak256With F) root height width row complete ps bytes := by
  simp only [openWith, pcsOpenWithHash, climbLevels_eq_withHash]
  rfl

/-- The statement's run of the verifier is `pcsRunWithHash` at Keccak-256. -/
theorem run_eq_withHash {A : Type} (P : PcsProgram A) : ∀ s : VerifierProgramState,
    run F P s = pcsRunWithHash (keccak256With F) F P s := by
  induction P with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih => intro s; simp only [run, pcsRunWithHash, ih]; rfl
  | sample k ih => intro s; simp only [run, pcsRunWithHash, ih]
  | grind bits k ih => intro s; simp only [run, pcsRunWithHash, ih]; rfl
  | commit height width row k ih => intro s; simp only [run, pcsRunWithHash, ih]; rfl
  | query i ps c k ih => intro s; simp only [run, pcsRunWithHash, ih, openWith_eq_withHash]; rfl

namespace Prover

/-- The statement's run of the prover is `runFromWithHash` at Keccak-256. -/
theorem runFrom_eq_withHash (fuel : Nat) {A B : Type} (P : PcsProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × Nat)),
      runFrom F fuel P S sp cs = runFromWithHash (keccak256With F) F fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; rfl
  | fail => intro S sp cs; rfl
  | read k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]
  | sample k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]
  | grind bits k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]; rfl
  | commit ht w row k ih =>
    intro S sp cs
    simp only [runFrom, runFromWithHash, ih, LeanVM.Prover.buildTreeM_eq_withHash]
  | query i ps c k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]; rfl

/-- **The statement's commitment is the one with Keccak-256 for the hash.** -/
theorem commit_eq_withHash (shape : Shape) (words : Vector K (2 ^ shape.n))
    (randomness : LaneRandomness K) :
    commit F shape words randomness =
      commitWithHash (keccak256With F) F shape words randomness := by
  simp only [commit, commitWithHash, LeanVM.Prover.buildTreeM_eq_withHash]
  rfl

/-- **The statement's opening is the one with Keccak-256 for the hash.** -/
theorem prove_eq_withHash {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : Nat) :
    prove F committed point coins fuel =
      proveWithHash (keccak256With F) F committed point coins fuel := by
  simp only [prove, proveWithHash, runFrom_eq_withHash, run_eq_withHash]
  rfl

end Prover

end Bridge

/-! ## Through a monad morphism -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a duplexing. -/
theorem duplex_natural (sp : Sponge) :
    φ (duplex F sp) = duplex (fun x ↦ φ (F x)) sp := by
  simp only [duplex, hbind, hpure]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with an absorption. -/
theorem absorb_natural (sp : Sponge) (x : E) (t : Nat) :
    φ (absorb F sp x t) = absorb (fun x ↦ φ (F x)) sp x t := by
  unfold absorb
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a squeeze. -/
theorem squeeze_natural (sp : Sponge) :
    φ (squeeze F sp) = squeeze (fun x ↦ φ (F x)) sp := by
  unfold squeeze
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the absorption of a nonce. -/
theorem absorbNonce_natural (sp : Sponge) (x : E) :
    φ (absorbNonce F sp x) = absorbNonce (fun x ↦ φ (F x)) sp x := by
  simp only [absorbNonce, hbind, hpure, absorb_natural φ hpure hbind, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a nonce search. -/
theorem searchM_natural (bits : Nat) (sp : Sponge) : ∀ (start count : Nat),
    φ (LeanVM.Prover.searchM F bits sp start count) =
      LeanVM.Prover.searchM (fun x ↦ φ (F x)) bits sp start count
  | _, 0 => hpure _
  | start, count + 1 => by
    simp only [LeanVM.Prover.searchM, hbind, absorbNonce_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · exact searchM_natural bits sp (start + 1) count

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a proof-of-work search. -/
theorem findNonceM_natural (bits : Nat) (sp : Sponge) (fuel : Nat) :
    φ (findNonceM F bits sp fuel) = findNonceM (fun x ↦ φ (F x)) bits sp fuel :=
  searchM_natural φ hpure hbind F bits sp 0 fuel

/-- A monad morphism commutes with `Array.mapM`. -/
theorem arrayMapM_natural {α β : Type} (f : α → m β) (arr : Array α) :
    φ (arr.mapM f) = arr.mapM fun a ↦ φ (f a) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList,
    HashSig.OverPermutation.map_natural φ hpure hbind,
    HashSig.OverPermutation.mapM_natural φ hpure hbind]

/-- A monad morphism commutes with the levels of a tree. -/
theorem levelsWithHash_natural : ∀ (k : Nat) (level : Array Digest256),
    φ (LeanVM.Prover.levelsWithHash H k level) =
      LeanVM.Prover.levelsWithHash (fun x ↦ φ (H x)) k level
  | 0, level => hpure _
  | k + 1, level => by
    simp only [LeanVM.Prover.levelsWithHash, LeanVM.Prover.parentsWithHash, hbind, hpure,
      arrayMapM_natural φ hpure hbind, levelsWithHash_natural k]

/-- A monad morphism commutes with the building of a tree. -/
theorem buildTreeWithHash_natural (height : Nat) (word : Word) :
    φ (LeanVM.Prover.buildTreeWithHash H height word) =
      LeanVM.Prover.buildTreeWithHash (fun x ↦ φ (H x)) height word := by
  simp only [LeanVM.Prover.buildTreeWithHash, LeanVM.Prover.leafDigestsWithHash, hbind, hpure,
    arrayMapM_natural φ hpure hbind, levelsWithHash_natural φ hpure hbind]

/-- A monad morphism commutes with an opening. -/
theorem pcsOpenWithHash_natural (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) :
    φ (pcsOpenWithHash H root height width row complete ps bytes) =
      pcsOpenWithHash (fun x ↦ φ (H x)) root height width row complete ps bytes := by
  dsimp only [pcsOpenWithHash]
  split
  · exact hpure _
  · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
      climbLevelsWithHash_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

/-- A monad morphism commutes with the verifier's run. -/
theorem pcsRunWithHash_natural {A : Type} (P : PcsProgram A) : ∀ s : VerifierProgramState,
    φ (pcsRunWithHash H F P s) = pcsRunWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) P s := by
  induction P with
  | ret a => intro s; exact hpure _
  | fail => intro s; exact hpure _
  | read k ih =>
    intro s
    simp only [pcsRunWithHash]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | sample k ih =>
    intro s
    simp only [pcsRunWithHash, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro s
    simp only [pcsRunWithHash]
    split
    · simp only [hbind, absorbNonce_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _
      · exact hpure _
    · exact hpure _
  | commit height width row k ih =>
    intro s
    simp only [pcsRunWithHash]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | query i ps c k ih =>
    intro s
    simp only [pcsRunWithHash]
    split
    · simp only [hbind, pcsOpenWithHash_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _ _
      · exact hpure _
    · exact hpure _

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the claim's seed. -/
theorem claimSeedWith_natural (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    φ (claimSeedWith F shape commitment claim) =
      claimSeedWith (fun x ↦ φ (F x)) shape commitment claim := by
  simp only [claimSeedWith, claimIvWith, hbind, keccak256With_natural φ hpure hbind]

/-- A monad morphism commutes with the out-of-domain points. -/
theorem oodPointsWith_natural (shape : Shape) (root : Digest256) :
    φ (oodPointsWith F shape root) = oodPointsWith (fun x ↦ φ (F x)) shape root := by
  simp only [oodPointsWith, hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
    keccak256With_natural φ hpure hbind]

namespace Prover

/-- A monad morphism commutes with the prover's run. -/
theorem runFromWithHash_natural (fuel : Nat) {A B : Type} (P : PcsProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × Nat)),
      φ (runFromWithHash H F fuel P S sp cs) =
        runFromWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; exact hpure _
  | fail => intro S sp cs; exact hpure _
  | read k ih =>
    intro S sp cs
    simp only [runFromWithHash, hbind, hpure, absorb_natural φ hpure hbind, ih]
  | sample k ih =>
    intro S sp cs
    simp only [runFromWithHash, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [runFromWithHash, hbind, findNonceM_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, hpure, absorbNonce_natural φ hpure hbind, ih]
  | commit ht w row k ih =>
    intro S sp cs
    simp only [runFromWithHash, hbind, buildTreeWithHash_natural φ hpure hbind]
    refine bind_congr fun tree ↦ ?_
    simp only [hpure, absorb_natural φ hpure hbind, ih]
  | query i ps c k ih =>
    intro S sp cs
    simp only [runFromWithHash]
    split
    · exact hpure _
    · simp only [hbind, hpure, ih]

/-- **A monad morphism commutes with the commitment.** -/
theorem commitWithHash_natural (shape : Shape) (words : Vector K (2 ^ shape.n))
    (randomness : LaneRandomness K) :
    φ (commitWithHash H F shape words randomness) =
      commitWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) shape words randomness := by
  unfold commitWithHash
  split
  · simp only [hbind, hpure, buildTreeWithHash_natural φ hpure hbind,
      oodPointsWith_natural φ hpure hbind]
  · exact hpure _

/-- **A monad morphism commutes with the opening.** -/
theorem proveWithHash_natural {shape : Shape} (committed : Committed shape)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : Nat) :
    φ (proveWithHash H F committed point coins fuel) =
      proveWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) committed point coins fuel := by
  unfold proveWithHash
  split
  · simp only [hbind, oodPointsWith_natural φ hpure hbind, claimSeedWith_natural φ hpure hbind,
      runFromWithHash_natural φ hpure hbind]
    refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, pcsRunWithHash_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split <;> exact hpure _
  · exact hpure _

end Prover

end Natural

end LeanPcs

end
