module

public import Spec.Schemes.LeanPcsVerifier
public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.WithHashBridge
public import LeanVM.Protocol.Compile.Rom.Bridge
import LeanVM.Protocol.OpenWithHash
import Common.MonadMorphism

/-!
# leanPCS's verifier with a hash of its own

The statement's verifier (`LeanPcs.verifyWith`) hashes with Keccak-256 over the permutation it is
given. The proofs' form takes the hash `H` beside the permutation `F`, as leanVM's
`LeanVM.Protocol.WithHash`: the opening with completed leaves (`openWithHash`), the run of a
`PcsProgram` (`runWithHash`), the out-of-domain points, the seed and the verifier
(`verifyWithHash`), and the verifier as a computation over the two calls `KeccakCalls`
(`pcsVerifierWithHash`).

* At `H = keccak256With F` they are the statement's (`run_eq_withHash`, `verifyWith_eq_withHash`).
* A stock program, each opening completed by the identity, runs as the engine's
  `Compile.runWithHash` (`runWithHash_lift`).
* A monad morphism commutes with them (`verifyWithHash_natural`), so a simulation of the two calls
  is the verifier over the simulated hash and permutation (`simulateQ_pcsVerifierWithHash`), and the
  statement's verifier over `π` read through a monad morphism is the verifier over the morphism's
  `π` (`verifyWith_natural`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

section Run

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- The leaves at the distinct positions, ascending, each `width - row` zeros then its row read
from the back of the bytes, then completed: the reading of `openWith`. -/
def readCompletedLeaves (width row : Nat) (complete : Nat → List K → List K)
    (positions : List Nat) (bytes : Bytes) : Option (List (Nat × List K) × Bytes) :=
  (positions.eraseDups.mergeSort (· ≤ ·)).foldlM (m := Option)
    (init := (([] : List (Nat × List K)), bytes)) fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, complete q (List.replicate (width - row) 0 ++ words))], bytes)

/-- **An opening with completed leaves**, with the hash `H` (the statement's `openWith`). -/
def openWithHash (root : Digest256) (height width row : Nat) (complete : Nat → List K → List K)
    (positions : List Nat) (bytes : Bytes) : m (Option (List Opening × Bytes)) :=
  match readCompletedLeaves width row complete positions bytes with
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

/-- **The run of a program with completed openings**, with the hash `H` (the statement's
`LeanPcs.run`). -/
def runWithHash {A : Type} : PcsProgram A → VerifierProgramState →
    m (Option (A × VerifierProgramState))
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

/-- The input of coordinate `b` of out-of-domain point `index` of a root: `leanPCS-ood`, the
version, `n`, the root, `index` and `b`. -/
def oodInput (shape : Shape) (root : Digest256) (index b : Nat) : Bytes :=
  "leanPCS-ood".toUTF8.toList ++ [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++
    [index.toUInt8, b.toUInt8]

/-- **The out-of-domain points** of a root, with the hash `H` (the statement's `oodPointsWith`). -/
def oodPointsWithHash (shape : Shape) (root : Digest256) : m (List E × List E) := do
  let coordinate := fun index b : Nat ↦ do
    let digest ← H (oodInput shape root index b)
    pure (elementOfBytes ((digestBytes digest).drop (32 - 24)))
  let first ← (List.range shape.n).mapM (coordinate 0)
  let second ← (List.range shape.n).mapM (coordinate 1)
  pure (first, second)

/-- **The sponge's seed of an opening**, with the hash `H` (the statement's `claimSeedWith`). -/
def claimSeedWithHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    m KeccakState := do
  let iv ← H (claimBytes shape commitment claim)
  F (seedInput iv (Vector.replicate 4 0))

/-- **The verifier of an opening**, with the hash `H` and the permutation `F` (the statement's
`verifyWith`). -/
def verifyWithHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : m Bool :=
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

end Run

/-- **The leanPCS verifier over the two calls** (`KeccakCalls`): Keccak-256 and Keccak-f[1600]
oracle calls, which the model answers. -/
def pcsVerifierWithHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : OracleComp KeccakCalls Bool :=
  verifyWithHash callKeccak256 callKeccakF1600 shape commitment claim proof

/-! ## The statement's verifier is the form with Keccak-256 over the permutation -/

section Bridge

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

theorem openWith_eq_withHash (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) :
    openWith F root height width row complete ps bytes =
      openWithHash (keccak256With F) root height width row complete ps bytes := by
  simp only [openWith, openWithHash, readCompletedLeaves, climbLevels_eq_withHash]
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

/-- **The statement's verifier is the verifier with the hash Keccak-256 over the permutation.** -/
theorem verifyWith_eq_withHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    verifyWith F shape commitment claim proof =
      verifyWithHash (keccak256With F) F shape commitment claim proof := by
  simp only [verifyWith, verifyWithHash, oodPointsWith_eq_withHash, claimSeedWith_eq_withHash,
    run_eq_withHash]
  rfl

end Bridge

/-! ## A stock program runs as the engine's run -/

section Lift

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

theorem openWithHash_id_complete (root : Digest256) (height width row : Nat) (ps : List Nat)
    (bytes : Bytes) :
    openWithHash H root height width row (fun _ leaf ↦ leaf) ps bytes =
      Compile.openWithHash H root height width row ps bytes := by
  simp only [openWithHash, readCompletedLeaves, Compile.openWithHash]
  rfl

/-- **A stock program, each opening completed by the identity, runs as the engine's
`Compile.runWithHash`.** -/
theorem runWithHash_lift {A : Type} (P : VerifierProgram A) : ∀ s : VerifierProgramState,
    runWithHash H F (PcsProgram.lift P) s = Compile.runWithHash H F P s := by
  induction P with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih => intro s; simp only [PcsProgram.lift, runWithHash, Compile.runWithHash, ih]; rfl
  | sample k ih => intro s; simp only [PcsProgram.lift, runWithHash, Compile.runWithHash, ih]
  | grind bits k ih =>
    intro s; simp only [PcsProgram.lift, runWithHash, Compile.runWithHash, ih]; rfl
  | commit height width row k ih =>
    intro s; simp only [PcsProgram.lift, runWithHash, Compile.runWithHash, ih]; rfl
  | query i ps k ih =>
    intro s
    simp only [PcsProgram.lift, runWithHash, Compile.runWithHash, ih, openWithHash_id_complete]; rfl

end Lift

/-! ## Through a monad morphism -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
theorem duplex_natural (sp : Sponge) :
    φ (Compile.duplex F sp) = Compile.duplex (fun x ↦ φ (F x)) sp := by
  simp only [Compile.duplex, hbind, hpure]

omit [LawfulMonad m] [LawfulMonad n] in
theorem absorb_natural (sp : Sponge) (x : E) (t : Nat) :
    φ (Compile.absorb F sp x t) = Compile.absorb (fun x ↦ φ (F x)) sp x t := by
  unfold Compile.absorb
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
theorem squeeze_natural (sp : Sponge) :
    φ (Compile.squeeze F sp) = Compile.squeeze (fun x ↦ φ (F x)) sp := by
  unfold Compile.squeeze
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

theorem openWithHash_natural (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) :
    φ (openWithHash H root height width row complete ps bytes) =
      openWithHash (fun x ↦ φ (H x)) root height width row complete ps bytes := by
  unfold openWithHash
  generalize readCompletedLeaves width row complete ps bytes = r
  rcases r with _ | ⟨leaves, b⟩
  · exact hpure _
  · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
      climbLevelsWithHash_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

theorem runWithHash_natural {A : Type} (P : PcsProgram A) : ∀ s : VerifierProgramState,
    φ (runWithHash H F P s) = runWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) P s := by
  induction P with
  | ret a => intro s; exact hpure _
  | fail => intro s; exact hpure _
  | read k ih =>
    intro s
    simp only [runWithHash]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | sample k ih =>
    intro s
    simp only [runWithHash, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro s
    simp only [runWithHash]
    split
    · simp only [hbind, absorbNonce, absorb_natural φ hpure hbind,
        duplex_natural φ hpure hbind, bind_assoc, pure_bind]
      refine bind_congr fun sp ↦ bind_congr fun sp' ↦ ?_
      split
      · exact ih _
      · exact hpure _
    · exact hpure _
  | commit height width row k ih =>
    intro s
    simp only [runWithHash]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | query i ps c k ih =>
    intro s
    simp only [runWithHash]
    split
    · simp only [hbind, openWithHash_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _ _
      · exact hpure _
    · exact hpure _

theorem oodPointsWithHash_natural (shape : Shape) (root : Digest256) :
    φ (oodPointsWithHash H shape root) = oodPointsWithHash (fun x ↦ φ (H x)) shape root := by
  simp only [oodPointsWithHash, hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure]

omit [LawfulMonad m] [LawfulMonad n] hpure in
theorem claimSeedWithHash_natural (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    φ (claimSeedWithHash H F shape commitment claim) =
      claimSeedWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) shape commitment claim := by
  simp only [claimSeedWithHash, hbind]

/-- **A monad morphism commutes with the verifier.** -/
theorem verifyWithHash_natural (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    φ (verifyWithHash H F shape commitment claim proof) =
      verifyWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) shape commitment claim proof := by
  unfold verifyWithHash
  split
  · simp only [hbind, oodPointsWithHash_natural φ hpure hbind,
      claimSeedWithHash_natural φ hbind, runWithHash_natural φ hpure hbind]
    refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun r ↦ ?_
    split <;> exact hpure _
  · exact hpure _

omit [LawfulMonad m] [LawfulMonad n] in
/-- **The statement's verifier over `F`, through a monad morphism, is the verifier over
`φ ∘ F`.** -/
theorem verifyWith_natural [LawfulMonad m] [LawfulMonad n] (shape : Shape)
    (commitment : Commitment) (claim : PcsClaim shape.n) (proof : Proof) :
    φ (verifyWith F shape commitment claim proof) =
      verifyWith (fun x ↦ φ (F x)) shape commitment claim proof := by
  rw [verifyWith_eq_withHash, verifyWith_eq_withHash, verifyWithHash_natural φ hpure hbind]
  congr 1
  funext x
  exact keccak256With_natural φ hpure hbind F x

end Natural

/-- **A simulation of the two calls is the verifier over the simulated hash and permutation.** -/
theorem simulateQ_pcsVerifierWithHash {r : Type → Type} [Monad r] [LawfulMonad r]
    (impl : QueryImpl KeccakCalls r) (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    simulateQ impl (pcsVerifierWithHash shape commitment claim proof) =
      verifyWithHash (Rom.implH impl) (Rom.implF impl) shape commitment claim proof := by
  rw [pcsVerifierWithHash, verifyWithHash_natural (fun {_} ↦ simulateQ impl)
    (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _)]
  congr 1
  · funext x; exact Rom.simulateQ_queryH impl x
  · funext s; exact Rom.simulateQ_queryF impl s

end LeanPcs

end
