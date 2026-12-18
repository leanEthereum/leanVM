module

public import Security.LeanPcsZeroKnowledge
public import Common.MonadMorphism

/-!
# The honest prover of leanPCS with a tree hash of its own

The statement's prover and verifier hash the leaves and the nodes of their Merkle trees with
SHAKE256-320 over the permutation they are given. Here that hash is a call `H` of its own, beside
the permutation `π`, which still computes the out-of-domain point (Keccak-256) and the claim's
seed (SHAKE256-320 of the claim's bytes, then one permutation), runs the duplex and grinds.

* `levelsH`, `buildTreeH`, `runFromH`: the prover's trees and its run.
* `climbLevelsH`, `openH`, `runH`, `verifyFoldsH`: the verifier's run.
* `commitH`, `proveH`, `Zk.commitH`, `Zk.proveH`: the commitment and the opening, plain and in the
  zero-knowledge layout.

With `H = shake256_320With π` they are the statement's (`Zk.commit_eq_commitH`,
`Zk.prove_eq_proveH`), and each commutes with a monad morphism (`Zk.commitH_natural`,
`Zk.proveH_natural`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## The definitions -/

section Defs

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest320) (π : KeccakState → M KeccakState)

/-- The hash of a leaf through `H`. -/
def hashLeafH (leaf : List K) : M Digest320 := H (leaf.flatMap K.toBytes)

/-- The hash of a node through `H`. -/
def hashPairH (left right : Digest320) : M Digest320 := H (digestBytes left ++ digestBytes right)

/-- `climbLevels` with the node digests `H`. -/
def climbLevelsH : Nat → List (Nat × Digest320) → Bytes →
    M (Option (List (Nat × Digest320) × Bytes))
  | 0, nodes, bytes => pure (some (nodes, bytes))
  | height + 1, nodes, bytes => match pairUp nodes bytes with
    | none => pure none
    | some (pairs, bytes) => do
      let parents ← pairs.mapM fun (i, left, right) ↦ do pure (i, ← hashPairH H left right)
      climbLevelsH height parents bytes

/-- `openWith` with the leaf and node digests `H`. -/
def openH (root : Digest320) (height width row : Nat) (positions : List Nat) (bytes : Bytes) :
    M (Option (List (List K) × Bytes)) := do
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let leaves? := distinct.foldlM (m := Option) (init := (([] : List (Nat × List K)), bytes))
    fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, List.replicate (width - row) 0 ++ words)], bytes)
  match leaves? with
  | none => pure none
  | some (leaves, bytes) => do
    let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← hashLeafH H leaf)
    match ← climbLevelsH H height nodes bytes with
    | none => pure none
    | some (top, bytes) =>
      if top.all (·.2 = root) then
        pure (some (positions.map (fun q ↦ ((leaves.find? (·.1 = q)).map (·.2)).getD []), bytes))
      else pure none

/-- `run` with the Merkle digests `H` and the duplex over `π`. -/
def runH {A : Type} : VerifierProgram A → PcsState → M (Option (A × PcsState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb π s.sponge x dsObserve
      runH (k x) { s with sponge := sponge, proof := rest }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze π s.sponge
    runH (k c) { s with sponge := sponge }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce π s.sponge n
      if powOk bits pow then runH k { s with sponge := sponge, proof := rest }
      else pure none
    | _, _ => pure none
  | .commit height width row k, s => match takeRoot s.proof, s.sponge.ground with
    | some (root, low, high, rest), none => do
      let sponge ← absorb π s.sponge low dsObserve
      let sponge ← absorb π sponge high dsObserve
      let roots := s.roots ++ [(root, height, width, row)]
      runH k { s with sponge := sponge, proof := rest, roots := roots }
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]? with
    | some (root, height, width, row) => do
      match ← openH H root height width row ps s.proof with
      | some (leaves, rest) => runH (k leaves) { s with proof := rest }
      | none => pure none
    | none => pure none

/-- `verifyFoldsWith` with the Merkle digests `H`. -/
def verifyFoldsH (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : M (Option (List E)) :=
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let oodPoint ← oodPointWith π shape commitment.root
    let seed ← claimSeedWith π shape commitment claim
    let program :=
      verifyWhir levels shape.n claim.point.toList claim.value oodPoint commitment.oodValue
    let roots := [(commitment.root, levelHeight shape.n first.whir, shape.lanes, shape.lanes)]
    match ← runH H π program ⟨⟨seed, [], none⟩, proof, roots⟩ with
    | some (folds, s) => pure (if s.proof.isEmpty then some folds else none)
    | none => pure none
  | _ => pure none

namespace Prover

/-- `levelsM` with the node digests `H`. -/
def levelsH : Nat → Array Digest320 → M (List (Array Digest320))
  | 0, level => pure [level]
  | k + 1, level => do
    let parents ← (Array.range (2 ^ k)).mapM fun j ↦
      hashPairH H (level.getD (2 * j) default) (level.getD (2 * j + 1) default)
    let rest ← levelsH k parents
    pure (level :: rest)

/-- `buildTreeM` with the leaf and node digests `H`. -/
def buildTreeH (height : Nat) (word : Word) : M Tree := do
  let leaves ← (Array.range (2 ^ height)).mapM fun x ↦ hashLeafH H (word x)
  let levels ← levelsH H height leaves
  pure ⟨height, word, levels.toArray⟩

/-- `runFrom` with the Merkle digests `H` and the duplex and the grinds over `π`. -/
def runFromH (fuel : Nat) {A B : Type} :
    VerifierProgram A → Option (Script B) → Sponge → List (Tree × Nat) → M (Option Bytes)
  | .ret _, _, _, _ => pure (some [])
  | .fail, _, _, _ => pure (some [])
  | .read k, S, sp, cs => do
    let sp' ← absorb π sp (Script.msgOf S) dsObserve
    let rest ← runFromH fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (rest.map ((Script.msgOf S).toBytes ++ ·))
  | .sample k, S, sp, cs => do
    let (challenge, sponge) ← squeeze π sp
    runFromH fuel (k challenge) (Script.afterSample challenge S) sponge cs
  | .grind bits k, S, sp, cs => do
    match ← findNonceM π bits sp fuel with
    | none => pure none
    | some n => do
      let (_, sponge) ← absorbNonce π sp n
      let rest ← runFromH fuel k (Script.afterGrind S) sponge cs
      pure (rest.map (n.toBytes ++ ·))
  | .commit ht _ row k, S, sp, cs => do
    let tree ← buildTreeH H ht (Script.wordOf S)
    let (low, high) := rootScalars tree.root
    let sp0 ← absorb π sp low dsObserve
    let sp1 ← absorb π sp0 high dsObserve
    let rest ← runFromH fuel k (Script.afterCommit S) sp1 (cs ++ [(tree, row)])
    pure (rest.map (low.toBytes ++ high.toBytes ++ ·))
  | .query i ps k, S, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some (tree, row) => do
      let rows := ps.map fun x ↦ tree.word (x % 2 ^ tree.height)
      let rest ← runFromH fuel (k rows) (Script.afterQuery rows S) sp cs
      pure (rest.map (· ++ tree.openingBytes row ps))

/-- `Prover.commit` with the tree's digests `H`. -/
def commitH (shape : Shape) (words : Vector K (2 ^ shape.n)) : M (Option (Committed shape)) := do
  let some (first :: _) := ladder shape.n shape.logInvRate | pure none
  let tree ← buildTreeH H (levelHeight shape.n first.whir)
    (stackWordFast shape.n shape.logInvRate words.toArray)
  let oodPoint ← oodPointWith π shape tree.root
  let oodValue := multilinearEval (words.toList.map ofK) oodPoint
  return some ⟨words, ⟨tree.root, oodValue⟩, tree⟩

/-- `Prover.prove` with the Merkle digests `H`. -/
def proveH {shape : Shape} (committed : Committed shape) (point : Vector E shape.n) (fuel : Nat) :
    M (Option Proof) := do
  let some levels := ladder shape.n shape.logInvRate | pure none
  let claim := committed.claimAt point
  let oodPoint ← oodPointWith π shape committed.commitment.root
  let seed ← claimSeedWith π shape committed.commitment claim
  let verifier :=
    verifyWhir levels shape.n point.toList claim.value oodPoint committed.commitment.oodValue
  let prover := proveWhir levels shape.n committed.words.toArray point.toList oodPoint
  runFromH H π fuel verifier (some prover) ⟨seed, [], none⟩ [(committed.tree, shape.lanes)]

/-- `Prover.Zk.commit` with the tree's digests `H`. -/
def Zk.commitH {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) :
    List (Vector K (2 ^ (n + 2))) → M (Option (Committed ⟨n + 2, logInvRate⟩))
  | [] => pure none
  | masks :: rest => do
    if n + 2 < LeanPcs.Zk.minVariables then return none
    let some committed ← Prover.commitH H π ⟨n + 2, logInvRate⟩ (LeanPcs.Zk.table data masks)
      | pure none
    let oodPoint ← oodPointWith π ⟨n + 2, logInvRate⟩ committed.commitment.root
    if oodPoint.all fun x ↦ !inK x then return some committed
    Zk.commitH logInvRate data rest

/-- `Prover.Zk.prove` with the Merkle digests `H`, of the prover's trees and of the verifier's
run. -/
def Zk.proveH {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n)
    (fuel : Nat) : M (Option Proof) := do
  if !LeanPcs.Zk.hides p then return none
  let point := LeanPcs.Zk.point p
  let some proof ← Prover.proveH H π committed point fuel | pure none
  let some folds ← verifyFoldsH H π ⟨n + 2, logInvRate⟩ committed.commitment
    (committed.claimAt point) proof | pure none
  return if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none

end Prover

end Defs

/-! ## The statement's forms are these at SHAKE256-320 -/

section Bridge

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- The statement's leaf hash is `hashLeafH` at SHAKE256-320 over `π`. -/
theorem hashLeafWith_eq_hashLeafH : hashLeafWith π = hashLeafH (shake256_320With π) := rfl

/-- The statement's node hash is `hashPairH` at SHAKE256-320 over `π`. -/
theorem hashPairWith_eq_hashPairH : hashPairWith π = hashPairH (shake256_320With π) := rfl

/-- The statement's `climbLevels` is `climbLevelsH` at SHAKE256-320 over `π`. -/
theorem climbLevels_eq_climbLevelsH (height : Nat) : ∀ (nodes : List (Nat × Digest320))
    (bytes : Bytes), climbLevels π height nodes bytes =
      climbLevelsH (shake256_320With π) height nodes bytes := by
  induction height with
  | zero => intro nodes bytes; rfl
  | succ height ih =>
    intro nodes bytes
    simp only [climbLevels, climbLevelsH, hashPairWith_eq_hashPairH, ih]
    rfl

/-- The statement's `openWith` is `openH` at SHAKE256-320 over `π`. -/
theorem openWith_eq_openH (root : Digest320) (height width row : Nat) (positions : List Nat)
    (bytes : Bytes) :
    openWith π root height width row positions bytes =
      openH (shake256_320With π) root height width row positions bytes := by
  simp only [openWith, openH, climbLevels_eq_climbLevelsH, hashLeafWith_eq_hashLeafH]
  rfl

/-- The statement's `run` is `runH` at SHAKE256-320 over `π`. -/
theorem run_eq_runH {A : Type} (P : VerifierProgram A) : ∀ s : PcsState,
    run π P s = runH (shake256_320With π) π P s := by
  induction P with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih => intro s; simp only [run, runH, ih]; rfl
  | sample k ih => intro s; simp only [run, runH, ih]
  | grind bits k ih => intro s; simp only [run, runH, ih]; rfl
  | commit height width row k ih => intro s; simp only [run, runH, ih]; rfl
  | query i ps k ih => intro s; simp only [run, runH, openWith_eq_openH, ih]; rfl

/-- The statement's `verifyFoldsWith` is `verifyFoldsH` at SHAKE256-320 over `π`. -/
theorem verifyFoldsWith_eq_verifyFoldsH (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    verifyFoldsWith π shape commitment claim proof =
      verifyFoldsH (shake256_320With π) π shape commitment claim proof := by
  simp only [verifyFoldsWith, verifyFoldsH, run_eq_runH]
  rfl

namespace Prover

/-- The statement's `levelsM` is `levelsH` at SHAKE256-320 over `π`. -/
theorem levelsM_eq_levelsH (k : Nat) : ∀ level : Array Digest320,
    levelsM π k level = levelsH (shake256_320With π) k level := by
  induction k with
  | zero => intro level; rfl
  | succ k ih =>
    intro level
    simp only [levelsM, levelsH, hashPairWith_eq_hashPairH, ih]

/-- The statement's `buildTreeM` is `buildTreeH` at SHAKE256-320 over `π`. -/
theorem buildTreeM_eq_buildTreeH (height : Nat) (word : Word) :
    buildTreeM π height word = buildTreeH (shake256_320With π) height word := by
  simp only [buildTreeM, buildTreeH, levelsM_eq_levelsH, hashLeafWith_eq_hashLeafH]

/-- The statement's `runFrom` is `runFromH` at SHAKE256-320 over `π`. -/
theorem runFrom_eq_runFromH (fuel : Nat) {A B : Type} (P : VerifierProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × Nat)),
      LeanPcs.Prover.runFrom π fuel P S sp cs =
        runFromH (shake256_320With π) π fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; rfl
  | fail => intro S sp cs; rfl
  | read k ih => intro S sp cs; simp only [LeanPcs.Prover.runFrom, runFromH, ih]
  | sample k ih => intro S sp cs; simp only [LeanPcs.Prover.runFrom, runFromH, ih]
  | grind bits k ih => intro S sp cs; simp only [LeanPcs.Prover.runFrom, runFromH, ih]; rfl
  | commit height width row k ih =>
    intro S sp cs
    simp only [LeanPcs.Prover.runFrom, runFromH, buildTreeM_eq_buildTreeH, ih]
  | query i ps k ih => intro S sp cs; simp only [LeanPcs.Prover.runFrom, runFromH, ih]; rfl

/-- The statement's `Prover.commit` is `commitH` at SHAKE256-320 over `π`. -/
theorem commit_eq_commitH (shape : Shape) (words : Vector K (2 ^ shape.n)) :
    LeanPcs.Prover.commit π shape words = commitH (shake256_320With π) π shape words := by
  simp only [LeanPcs.Prover.commit, commitH, buildTreeM_eq_buildTreeH]
  rfl

/-- The statement's `Prover.prove` is `proveH` at SHAKE256-320 over `π`. -/
theorem prove_eq_proveH {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (fuel : Nat) :
    LeanPcs.Prover.prove π committed point fuel =
      proveH (shake256_320With π) π committed point fuel := by
  simp only [LeanPcs.Prover.prove, proveH, runFrom_eq_runFromH]
  rfl

/-- **The statement's commitment in the layout** is `Zk.commitH` at SHAKE256-320 over `π`. -/
theorem Zk.commit_eq_commitH {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n))
    (masks : List (Vector K (2 ^ (n + 2)))) :
    Zk.commit π logInvRate data masks =
      Zk.commitH (shake256_320With π) π logInvRate data masks := by
  induction masks with
  | nil => rfl
  | cons masks rest ih =>
    simp only [Zk.commit, Zk.commitH, Prover.commit_eq_commitH, ih]
    rfl

/-- **The statement's opening in the layout** is `Zk.proveH` at SHAKE256-320 over `π`. -/
theorem Zk.prove_eq_proveH {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) (fuel : Nat) :
    Zk.prove π committed p fuel = Zk.proveH (shake256_320With π) π committed p fuel := by
  simp only [Zk.prove, Zk.proveH, Prover.prove_eq_proveH, verifyFoldsWith_eq_verifyFoldsH]
  rfl

end Prover

end Bridge

/-! ## Through a monad morphism -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest320) (π : KeccakState → m KeccakState)

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a duplexing. -/
theorem duplex_natural (sp : Sponge) :
    φ (duplex π sp) = duplex (fun x ↦ φ (π x)) sp := by
  simp only [duplex, hbind, hpure]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with an absorption. -/
theorem absorb_natural (sp : Sponge) (x : E) (t : Nat) :
    φ (absorb π sp x t) = absorb (fun x ↦ φ (π x)) sp x t := by
  unfold absorb
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a squeeze. -/
theorem squeeze_natural (sp : Sponge) :
    φ (squeeze π sp) = squeeze (fun x ↦ φ (π x)) sp := by
  unfold squeeze
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the absorption of a nonce. -/
theorem absorbNonce_natural (sp : Sponge) (x : E) :
    φ (absorbNonce π sp x) = absorbNonce (fun x ↦ φ (π x)) sp x := by
  simp only [absorbNonce, hbind, hpure, absorb_natural φ hpure hbind, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a nonce search. -/
theorem searchM_natural (bits : Nat) (sp : Sponge) : ∀ (start count : Nat),
    φ (LeanVM.Prover.searchM π bits sp start count) =
      LeanVM.Prover.searchM (fun x ↦ φ (π x)) bits sp start count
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
    φ (LeanVM.Prover.findNonceM π bits sp fuel) =
      LeanVM.Prover.findNonceM (fun x ↦ φ (π x)) bits sp fuel :=
  searchM_natural φ hpure hbind π bits sp 0 fuel

/-- A monad morphism commutes with `Array.mapM`. -/
theorem arrayMapM_natural {α β : Type} (f : α → m β) (arr : Array α) :
    φ (arr.mapM f) = arr.mapM fun a ↦ φ (f a) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList,
    HashSig.OverPermutation.map_natural φ hpure hbind,
    HashSig.OverPermutation.mapM_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] hpure in
/-- A monad morphism commutes with SHAKE256-320's absorption. -/
theorem shakeAbsorbWith_natural : ∀ (count : Nat) (state : KeccakState) (data : Bytes),
    φ (shakeAbsorbWith π count state data) = shakeAbsorbWith (fun x ↦ φ (π x)) count state data
  | 0, _, _ => rfl
  | count + 1, state, data => by
    simp only [shakeAbsorbWith, hbind]
    exact bind_congr fun s ↦ shakeAbsorbWith_natural count s _

omit [LawfulMonad m] [LawfulMonad n] in
/-- **SHAKE256-320 over `π` through a monad morphism `φ`** is SHAKE256-320 over `φ ∘ π`. -/
theorem shake256_320With_natural (data : Bytes) :
    φ (shake256_320With π data) = shake256_320With (fun x ↦ φ (π x)) data := by
  simp only [shake256_320With, hbind, hpure, shakeAbsorbWith_natural φ hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the claim's seed. -/
theorem claimSeedWith_natural (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    φ (claimSeedWith π shape commitment claim) =
      claimSeedWith (fun x ↦ φ (π x)) shape commitment claim := by
  simp only [claimSeedWith, hbind, shake256_320With_natural φ hpure hbind]

/-- A monad morphism commutes with the out-of-domain point. -/
theorem oodPointWith_natural (shape : Shape) (root : Digest320) :
    φ (oodPointWith π shape root) = oodPointWith (fun x ↦ φ (π x)) shape root := by
  simp only [oodPointWith, hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
    keccak256With_natural φ hpure hbind]

/-- A monad morphism commutes with the climb of the levels. -/
theorem climbLevelsH_natural : ∀ (height : Nat) (nodes : List (Nat × Digest320)) (bytes : Bytes),
    φ (climbLevelsH H height nodes bytes) = climbLevelsH (fun x ↦ φ (H x)) height nodes bytes
  | 0, nodes, bytes => hpure _
  | height + 1, nodes, bytes => by
    simp only [climbLevelsH]
    split
    · exact hpure _
    · simp only [hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
        hashPairH, climbLevelsH_natural height]

/-- A monad morphism commutes with an opening. -/
theorem openH_natural (root : Digest320) (height width row : Nat) (positions : List Nat)
    (bytes : Bytes) :
    φ (openH H root height width row positions bytes) =
      openH (fun x ↦ φ (H x)) root height width row positions bytes := by
  unfold openH
  dsimp only
  split
  · exact hpure _
  · simp only [hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
      hashLeafH, climbLevelsH_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

/-- A monad morphism commutes with the verifier's run. -/
theorem runH_natural {A : Type} (P : VerifierProgram A) : ∀ s : PcsState,
    φ (runH H π P s) = runH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) P s := by
  induction P with
  | ret a => intro s; exact hpure _
  | fail => intro s; exact hpure _
  | read k ih =>
    intro s
    simp only [runH]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | sample k ih =>
    intro s
    simp only [runH, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro s
    simp only [runH]
    split
    · simp only [hbind, absorbNonce_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _
      · exact hpure _
    · exact hpure _
  | commit height width row k ih =>
    intro s
    simp only [runH]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | query i ps k ih =>
    intro s
    simp only [runH]
    split
    · simp only [hbind, openH_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _ _
      · exact hpure _
    · exact hpure _

/-- A monad morphism commutes with the verifier's folds. -/
theorem verifyFoldsH_natural (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    φ (verifyFoldsH H π shape commitment claim proof) =
      verifyFoldsH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) shape commitment claim proof := by
  unfold verifyFoldsH
  split
  · simp only [hbind, oodPointWith_natural φ hpure hbind, claimSeedWith_natural φ hpure hbind,
      runH_natural φ hpure hbind]
    refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun r ↦ ?_
    split <;> exact hpure _
  · exact hpure _

namespace Prover

/-- A monad morphism commutes with the levels of a tree. -/
theorem levelsH_natural : ∀ (k : Nat) (level : Array Digest320),
    φ (levelsH H k level) = levelsH (fun x ↦ φ (H x)) k level
  | 0, level => hpure _
  | k + 1, level => by
    simp only [levelsH, hbind, hpure, arrayMapM_natural φ hpure hbind,
      hashPairH, levelsH_natural k]

/-- A monad morphism commutes with the building of a tree. -/
theorem buildTreeH_natural (height : Nat) (word : Word) :
    φ (buildTreeH H height word) = buildTreeH (fun x ↦ φ (H x)) height word := by
  simp only [buildTreeH, hbind, hpure, arrayMapM_natural φ hpure hbind,
    hashLeafH, levelsH_natural φ hpure hbind]

/-- A monad morphism commutes with the prover's run. -/
theorem runFromH_natural (fuel : Nat) {A B : Type} (P : VerifierProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × Nat)),
      φ (runFromH H π fuel P S sp cs) =
        runFromH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; exact hpure _
  | fail => intro S sp cs; exact hpure _
  | read k ih =>
    intro S sp cs
    simp only [runFromH, hbind, hpure, absorb_natural φ hpure hbind, ih]
  | sample k ih =>
    intro S sp cs
    simp only [runFromH, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [runFromH, hbind, findNonceM_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, hpure, absorbNonce_natural φ hpure hbind, ih]
  | commit ht w row k ih =>
    intro S sp cs
    simp only [runFromH, hbind, buildTreeH_natural φ hpure hbind]
    refine bind_congr fun tree ↦ ?_
    simp only [hpure, absorb_natural φ hpure hbind, ih]
  | query i ps k ih =>
    intro S sp cs
    simp only [runFromH]
    split
    · exact hpure _
    · simp only [hbind, hpure, ih]

/-- A monad morphism commutes with the commitment. -/
theorem commitH_natural (shape : Shape) (words : Vector K (2 ^ shape.n)) :
    φ (commitH H π shape words) = commitH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) shape words := by
  unfold commitH
  split
  · simp only [hbind, hpure, buildTreeH_natural φ hpure hbind, oodPointWith_natural φ hpure hbind]
  · exact hpure _

/-- A monad morphism commutes with the opening. -/
theorem proveH_natural {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (fuel : Nat) :
    φ (proveH H π committed point fuel) =
      proveH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) committed point fuel := by
  unfold proveH
  split
  · simp only [hbind, oodPointWith_natural φ hpure hbind, claimSeedWith_natural φ hpure hbind,
      runFromH_natural φ hpure hbind]
  · exact hpure _

/-- **A monad morphism commutes with the commitment in the layout.** -/
theorem Zk.commitH_natural {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) :
    ∀ masks : List (Vector K (2 ^ (n + 2))),
    φ (Zk.commitH H π logInvRate data masks) =
      Zk.commitH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) logInvRate data masks
  | [] => hpure _
  | masks :: rest => by
    simp only [Zk.commitH]
    split
    · exact hpure _
    · simp only [hbind, Prover.commitH_natural φ hpure hbind]
      refine bind_congr fun c ↦ ?_
      rcases c with _ | committed
      · exact hpure _
      · simp only [hbind, oodPointWith_natural φ hpure hbind]
        refine bind_congr fun z ↦ ?_
        split
        · exact hpure _
        · exact Zk.commitH_natural logInvRate data rest

/-- **A monad morphism commutes with the opening in the layout.** -/
theorem Zk.proveH_natural {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) (fuel : Nat) :
    φ (Zk.proveH H π committed p fuel) =
      Zk.proveH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) committed p fuel := by
  unfold Zk.proveH
  split
  · exact hpure _
  · simp only [hbind, Prover.proveH_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | proof
    · exact hpure _
    · simp only [hbind, verifyFoldsH_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | folds <;> exact hpure _

end Prover

end Natural

end LeanPcs

end
