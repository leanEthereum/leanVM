module

public import Spec.Schemes.LeanPcsProver
public import LeanVM.Protocol.WithHashBridge
public import LeanVM.Pcs.Zk.WithHash

/-!
# leanPCS with Keccak-256 a call of its own

The statement's leanPCS (`Spec/Schemes/LeanPcsVerifier.lean`, `LeanPcsProver.lean`) hashes with
Keccak-256 over the permutation `π` it is given. Here every Keccak-256 evaluation (the Merkle
leaves and nodes, the out-of-domain points, the claim's IV) is a call `H` of its own, beside the
permutation `F`, which runs the duplex and the grinds: the form in which the two calls are two
random oracles. With `H = keccak256With F` they are the statement's (`verifyWith_eq_withHash`,
`commit_eq_withHash`, `prove_eq_withHash`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM buildTreeWithHash)
open LeanPcs.Prover (LaneRandomness SwitchRandomness Committed levelLanes encodeFirst proveWhir)

section Run

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest256) (F : KeccakState → M KeccakState)

/-- `LeanPcs.openWith` with the leaf and node digests `H`. -/
def openWithHash (root : Digest256) (height width row : Nat) (complete : Nat → List K → List K)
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

/-- `LeanPcs.run` with the Merkle digests `H`. -/
def runWithHash {A : Type} : PcsProgram A → VerifierProgramState →
    M (Option (A × VerifierProgramState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb F s.sponge x dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x] }
      runWithHash (k x) { s with sponge := sponge, proof := rest, read := read }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze F s.sponge
    runWithHash (k c) { s with sponge := sponge }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce F s.sponge n
      let read := { s.read with scalars := s.read.scalars ++ [n] }
      if powOk bits pow then runWithHash k { s with sponge := sponge, proof := rest, read := read }
      else pure none
    | _, _ => pure none
  | .commit height width row k, s => match takeDigest s.proof, s.sponge.ground with
    | some (root, rest), none => do
      let (x0, x1) := digestHalves root
      let sponge ← absorb F s.sponge x0 dsObserve
      let sponge ← absorb F sponge x1 dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x0, x1] }
      let roots := s.roots ++ [(root, height, width, row)]
      runWithHash k { s with sponge := sponge, proof := rest, roots := roots, read := read }
    | _, _ => pure none
  | .query i ps complete k, s => match s.roots[i]? with
    | some (root, height, width, row) => do
      match ← openWithHash H root height width row complete ps s.proof with
      | some (openings, rest) =>
        let read := { s.read with openings := s.read.openings ++ [openings] }
        runWithHash (k (openings.map (·.leaf))) { s with proof := rest, read := read }
      | none => pure none
    | none => pure none

/-- `LeanPcs.oodPointsWith` with the hash `H`. -/
def oodPointsWithHash (shape : Shape) (root : Digest256) : M (List E × List E) := do
  let coordinate := fun index b : Nat ↦ do
    let digest ← H ("leanPCS-ood".toUTF8.toList ++
      [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [index.toUInt8, b.toUInt8])
    pure (elementOfBytes ((digestBytes digest).drop (32 - 24)))
  let first ← (List.range shape.n).mapM (coordinate 0)
  let second ← (List.range shape.n).mapM (coordinate 1)
  pure (first, second)

/-- `LeanPcs.claimSeedWith` with the hash `H`. -/
def claimSeedWithHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    M KeccakState := do
  let iv ← H (claimBytes shape commitment claim)
  F (seedInput iv (Vector.replicate 4 0))

/-- `LeanPcs.verifyWith` with the hash `H`. -/
def verifyWithHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : M Bool :=
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let oodPoints ← oodPointsWithHash H shape commitment.root
    let seed ← claimSeedWithHash H F shape commitment claim
    let program := verifyWhir levels (inputClaims commitment claim oodPoints)
    let roots := [(commitment.root, first.logDomain, shape.lanes, shape.lanes)]
    match ← runWithHash H F program ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
    | some (_, s) => pure s.proof.isEmpty
    | none => pure false
  | _ => pure false

/-- `LeanPcs.Prover.runFrom` with the Merkle digests `H`. -/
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
    let tree ← buildTreeWithHash H ht (Script.wordOf S)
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

/-- `LeanPcs.Prover.commit` with the hash `H`. -/
def commitWithHash (shape : Shape) (words : Vector K (2 ^ shape.n))
    (randomness : LaneRandomness K) : M (Option (Committed shape)) :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => do
    let lanes := levelLanes first words.toArray randomness
    let tree ← buildTreeWithHash H first.logDomain (encodeFirst first lanes)
    let oodPoints ← oodPointsWithHash H shape tree.root
    let wordTable := words.toList.map ofK
    let oodValues := (multilinearEval wordTable oodPoints.1, multilinearEval wordTable oodPoints.2)
    return some ⟨words, randomness, ⟨tree.root, oodValues⟩, tree⟩
  | _ => pure none

/-- `LeanPcs.Prover.prove` with the hash `H`. -/
def proveWithHash {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : Nat) : M (Option Proof) :=
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let claim := committed.claimAt point
    let oodPoints ← oodPointsWithHash H shape committed.commitment.root
    let seed ← claimSeedWithHash H F shape committed.commitment claim
    let claims := inputClaims committed.commitment claim oodPoints
    let verifier := verifyWhir levels claims
    let lanes := levelLanes first committed.words.toArray committed.randomness
    let prover := proveWhir levels lanes claims coins
    let trees := [(committed.tree, shape.lanes)]
    match ← runFromWithHash H F fuel verifier (some prover) ⟨seed, [], none⟩ trees with
    | none => pure none
    | some proof =>
      let roots := [(committed.commitment.root, first.logDomain, shape.lanes, shape.lanes)]
      match ← runWithHash H F verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
      | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
      | none => pure none
  | _ => pure none

end Run

/-! ## The statement's forms are these at Keccak-256 over `F` -/

section Bridge

variable {M : Type → Type} [Monad M] (F : KeccakState → M KeccakState)

theorem openWith_eq_withHash (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) :
    openWith F root height width row complete ps bytes =
      openWithHash (keccak256With F) root height width row complete ps bytes := by
  simp only [openWith, openWithHash, climbLevels_eq_withHash]
  rfl

theorem run_eq_withHash {A : Type} (P : PcsProgram A) : ∀ s : VerifierProgramState,
    run F P s = runWithHash (keccak256With F) F P s := by
  induction P with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih => intro s; simp only [run, runWithHash, ih]; rfl
  | sample k ih => intro s; simp only [run, runWithHash, ih]
  | grind bits k ih => intro s; simp only [run, runWithHash, ih]; rfl
  | commit height width row k ih => intro s; simp only [run, runWithHash, ih]; rfl
  | query i ps c k ih => intro s; simp only [run, runWithHash, ih, openWith_eq_withHash]; rfl

theorem oodPointsWith_eq_withHash (shape : Shape) (root : Digest256) :
    oodPointsWith F shape root = oodPointsWithHash (keccak256With F) shape root := rfl

theorem claimSeedWith_eq_withHash (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    claimSeedWith F shape commitment claim =
      claimSeedWithHash (keccak256With F) F shape commitment claim := rfl

/-- **The statement's verifier is the one with Keccak-256 for the hash.** -/
theorem verifyWith_eq_withHash (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    verifyWith F shape commitment claim proof =
      verifyWithHash (keccak256With F) F shape commitment claim proof := by
  simp only [verifyWith, verifyWithHash, run_eq_withHash]
  rfl

theorem runFrom_eq_withHash (fuel : Nat) {A B : Type} (P : PcsProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × Nat)),
      Prover.runFrom F fuel P S sp cs = runFromWithHash (keccak256With F) F fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; rfl
  | fail => intro S sp cs; rfl
  | read k ih => intro S sp cs; simp only [Prover.runFrom, runFromWithHash, ih]
  | sample k ih => intro S sp cs; simp only [Prover.runFrom, runFromWithHash, ih]
  | grind bits k ih => intro S sp cs; simp only [Prover.runFrom, runFromWithHash, ih]; rfl
  | commit ht w row k ih =>
    intro S sp cs
    simp only [Prover.runFrom, runFromWithHash, ih, LeanVM.Prover.buildTreeM_eq_withHash]
  | query i ps c k ih => intro S sp cs; simp only [Prover.runFrom, runFromWithHash, ih]; rfl

/-- **The statement's commitment is the one with Keccak-256 for the hash.** -/
theorem commit_eq_withHash (shape : Shape) (words : Vector K (2 ^ shape.n))
    (randomness : LaneRandomness K) :
    Prover.commit F shape words randomness =
      commitWithHash (keccak256With F) shape words randomness := by
  simp only [Prover.commit, commitWithHash, LeanVM.Prover.buildTreeM_eq_withHash]
  rfl

/-- **The statement's opening is the one with Keccak-256 for the hash.** -/
theorem prove_eq_withHash {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : Nat) :
    Prover.prove F committed point coins fuel =
      proveWithHash (keccak256With F) F committed point coins fuel := by
  simp only [Prover.prove, proveWithHash, runFrom_eq_withHash, run_eq_withHash]
  rfl

end Bridge

/-! ## The runs are the zero-knowledge proof's

The verifier's and the prover's runs here are `LeanVM.Pcs.Zk.WithHash`'s (`pcsRunWithHash`,
`Prover.runFromWithHash`), whose calls `LeanVM.Pcs.Calls` counts. The forms here differ from theirs
only in the out-of-domain points and the claim's IV, which here are calls of `H` too, as the
transfer to the random-oracle model needs. -/

section Zk

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest256) (F : KeccakState → M KeccakState)

theorem openWithHash_eq_zk (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) :
    openWithHash H root height width row complete ps bytes =
      pcsOpenWithHash H root height width row complete ps bytes := rfl

theorem runWithHash_eq_zk {A : Type} (P : PcsProgram A) : ∀ s : VerifierProgramState,
    runWithHash H F P s = pcsRunWithHash H F P s := by
  induction P with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih => intro s; simp only [runWithHash, pcsRunWithHash, ih]; rfl
  | sample k ih => intro s; simp only [runWithHash, pcsRunWithHash, ih]
  | grind bits k ih => intro s; simp only [runWithHash, pcsRunWithHash, ih]; rfl
  | commit height width row k ih => intro s; simp only [runWithHash, pcsRunWithHash, ih]; rfl
  | query i ps c k ih =>
    intro s; simp only [runWithHash, pcsRunWithHash, ih, openWithHash_eq_zk]; rfl

theorem runFromWithHash_eq_zk (fuel : Nat) {A B : Type} (P : PcsProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × Nat)),
      runFromWithHash H F fuel P S sp cs = Prover.runFromWithHash H F fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; rfl
  | fail => intro S sp cs; rfl
  | read k ih => intro S sp cs; simp only [runFromWithHash, Prover.runFromWithHash, ih]
  | sample k ih => intro S sp cs; simp only [runFromWithHash, Prover.runFromWithHash, ih]
  | grind bits k ih => intro S sp cs; simp only [runFromWithHash, Prover.runFromWithHash, ih]; rfl
  | commit ht w row k ih => intro S sp cs; simp only [runFromWithHash, Prover.runFromWithHash, ih]
  | query i ps c k ih => intro S sp cs; simp only [runFromWithHash, Prover.runFromWithHash, ih]; rfl

end Zk

end LeanPcs.Complete

end
