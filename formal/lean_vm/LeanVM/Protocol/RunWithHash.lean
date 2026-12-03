/-
  LeanVM.Protocol.RunWithHash

  The compiled verifier with Keccak-256 a call of its own, beside the permutation: the run, the
  seed and the verifier with a hash `H` (`LeanVM.Protocol.WithHash` adds the honest prover and the
  experiments), with the facts the proofs read them by. Imported by the executables
  (`leanvm-verify`).
-/

module

public import Statement.Verifier.Lib

/-!
# The verifier with a hash of its own

The compiled verifier with a hash `H : Bytes → m Digest256` beside the permutation `F`, where the
statement hashes with `keccak256With F` (`runWithHash`, `openPhaseWithHash`, `verifyWithHash`,
`verifyDeferredWithHash`, `seedWithHash`), equal to the statement's at `H = keccak256With F`
(`LeanVM.Protocol.WithHashBridge`). Its forms of its own, which the proofs read:

* a program's acceptance as its result: the verifiers' programs returning `true`
  (`leanVmVerifierProgram`, `deferringVerifierProgram`), run by `runProofWithHash` and
  `runProofBool`, which is the statement's `runProof` of the program before the `true`
  (`runProof_eq_runProofBool`);
* a phase's climb check one opening at a time (`openOneWithHash`, `openAllWithHash`), which is
  `openPhaseWithHash` on a phase of the shape at the positions (`openPhaseWithHash_eq_openAll`).
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- The deployed verifier's program, returning `true` where it accepts: the proofs read a program's
acceptance as its result (`runProofWithHash`). -/
def leanVmVerifierProgram (bytecode : List K) (publicInput : Digest256) : VerifierProgram Bool := do
  verifyExecution computedBytecodeValue bytecode publicInput
  return true

/-- The deferring verifier's program, returning `true` where it accepts. -/
def deferringVerifierProgram (claim : BytecodeClaim) (bytecode : List K) (publicInput : Digest256) :
    VerifierProgram Bool := do
  verifyExecution (claimedBytecodeValue claim) bytecode publicInput
  return true

end LeanVM.Protocol.Verifier

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

section Run

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- Climb a Merkle path from `node` at position `q`: at each level the position's low bit says
whether `node` is the left child (`MerklePath::root`, `crates/verifier/src/merkle.rs`). -/
def climbWithHash : Digest256 → ℕ → List Digest256 → m Digest256
  | node, _, [] => pure node
  | node, q, s :: ss => do
    let parent ← if q % 2 = 0 then H (digestBytes node ++ digestBytes s)
      else H (digestBytes s ++ digestBytes node)
    climbWithHash parent (q / 2) ss

/-- Check one opening against a root of the given shape at position `q`
(`crates/verifier/src/transcript.rs`). -/
def openOneWithHash (root : Digest256) (height width q : ℕ) (o : Opening) : m Bool :=
  if o.leaf.length = width ∧ o.path.length = height then do
    let leafDigest ← H (o.leaf.flatMap K.toBytes)
    let top ← climbWithHash H leafDigest q o.path
    pure (decide (top.toList = root.toList))
  else pure false

/-- Open every position in order, consuming one opening each; the leaves, and the openings
left. -/
def openAllWithHash (root : Digest256) (height width : ℕ) :
    List ℕ → List Opening → m (Option (List (List K) × List Opening))
  | [], os => pure (some ([], os))
  | _ :: _, [] => pure none
  | q :: qs, o :: os => do
    if ← openOneWithHash H root height width q o then
      let rest ← openAllWithHash root height width qs os
      pure (rest.map fun r ↦ (o.leaf :: r.1, r.2))
    else pure none

/-- The root an opening's path climbs to from its leaf's digest, at its position. -/
def climbRootWithHash (o : Opening) : m Digest256 := do
  climbWithHash H (← H (o.leaf.flatMap K.toBytes)) o.leafIndex o.path

/-- Open one phase of a commitment of the given shape at `positions` (`Transcript::merkle`,
`crates/verifier/src/transcript.rs`): reject unless every leaf is `width` words and every
path `height` siblings, then unless the phase's positions are `positions`, in order, then unless
every path climbs to `root`, the first that does not ending the check. The leaves. -/
def openPhaseWithHash (root : Digest256) (height width : ℕ) (positions : List ℕ)
    (phase : List Opening) : m (Option (List (List K))) :=
  if (∀ opening ∈ phase, opening.leaf.length = width ∧ opening.path.length = height) ∧
      phase.map Opening.leafIndex = positions then do
    if ← phase.allM fun o ↦ return (← climbRootWithHash H o).toList = root.toList then
      pure (some (phase.map Opening.leaf))
    else pure none
  else pure none

/-- The compiled reading of a program: run it on the state, every challenge squeezed out of the
sponge and every opening authenticated; `none` on rejection. As the statement's `run`: what absorbs
rejects while a grind's challenge waits, and a proof of work absorbs its nonce and permutes
(`absorbNonce`). -/
def runWithHash {α : Type} : VerifierProgram α → VerifierProgramState → m (Option (α ×
    VerifierProgramState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match s.stream, s.sponge.ground with
    | x :: xs, none => do
      let sp ← absorb F s.sponge x dsObserve
      runWithHash (k x) { s with sponge := sp, stream := xs }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sp) ← squeeze F s.sponge
    runWithHash (k c) { s with sponge := sp }
  | .grind bits k, s => match s.stream, s.sponge.ground with
    | n :: xs, none => do
      let (pow, sp) ← absorbNonce F s.sponge n
      if powOk bits pow then runWithHash k { s with sponge := sp, stream := xs } else pure none
    | _, _ => pure none
  | .commit height width k, s => match s.stream, s.sponge.ground with
    | x0 :: x1 :: xs, none => do
      let sp ← absorb F s.sponge x0 dsObserve
      let sp ← absorb F sp x1 dsObserve
      let roots := s.roots ++ [(digestFromHalves (x0, x1), height, width)]
      runWithHash k { s with sponge := sp, stream := xs, roots := roots }
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest => do
      match ← openPhaseWithHash H root height width ps phase with
      | some rows => runWithHash (k rows) { s with openings := rest }
      | none => pure none
    | _, _ => pure none

/-- Run a program on a proof from a seed state, and accept when it returns `true` with the
stream and the openings fully consumed (`finish`, `transcript.rs`). The statement's `runProof` runs
a program returning nothing, which is this run of the program returning `true` after it
(`runProof_eq_runProofBool`, `runProofBool_eq_withHash`). -/
def runProofWithHash (P : VerifierProgram Bool) (seed : KeccakState) (π : Proof) : m Bool := do
  match ← runWithHash H F P ⟨⟨seed, [], none⟩, π.stream, π.openings, []⟩ with
  | some (true, s) => pure (s.stream.isEmpty && s.openings.isEmpty)
  | _ => pure false

/-- The climb check of an opening of the shape is `openOneWithHash` at its own position. -/
private theorem openOneWithHash_eq_climbRoot [LawfulMonad m] {root : Digest256} {height width : ℕ}
    {o : Opening} (hs : o.leaf.length = width ∧ o.path.length = height) :
    openOneWithHash H root height width o.leafIndex o =
      (do let r ← climbRootWithHash H o; return decide (r.toList = root.toList)) := by
  simp only [openOneWithHash, hs, and_self, ↓reduceIte, climbRootWithHash, bind_assoc]

/-- A check of each opening that is `openOneWithHash`'s, then the leaves, is `openAllWithHash`
at the openings' positions. -/
private theorem allM_openAll [LawfulMonad m] {root : Digest256} {height width : ℕ}
    (p : Opening → m Bool) :
    ∀ phase : List Opening,
      (∀ o ∈ phase, openOneWithHash H root height width o.leafIndex o = p o) →
      (phase.allM p >>= fun b ↦
          if b = true then pure (some (phase.map Opening.leaf)) else pure none) =
        Option.map Prod.fst <$>
          openAllWithHash H root height width (phase.map Opening.leafIndex) phase
  | [], _ => by simp [openAllWithHash]
  | o :: os, hp => by
    have ih := allM_openAll p os fun o' h' ↦ hp o' (List.mem_cons_of_mem _ h')
    simp only [List.allM_cons, List.map_cons, openAllWithHash, hp o List.mem_cons_self,
      bind_assoc, map_bind]
    refine bind_congr fun b ↦ ?_
    cases b
    · simp
    · have hK : (fun b : Bool ↦ if b = true then pure (some (o.leaf :: os.map Opening.leaf))
            else (pure none : m (Option (List (List K))))) =
          fun b ↦ Option.map (o.leaf :: ·) <$>
            (if b = true then pure (some (os.map Opening.leaf)) else pure none) := by
        funext b; cases b <;> simp
      simp only [↓reduceIte, map_bind, map_pure]
      rw [hK, ← map_bind, ih, ← comp_map, ← bind_pure_comp]
      refine bind_congr fun r ↦ ?_
      cases r <;> rfl

/-- **The phase's check one opening at a time**: `openPhaseWithHash` is `openAllWithHash` on a
phase of the shape at the positions, its leaves kept. -/
theorem openPhaseWithHash_eq_openAll [LawfulMonad m] (root : Digest256) (height width : ℕ)
    (ps : List ℕ) (phase : List Opening) :
    openPhaseWithHash H root height width ps phase =
      if (∀ opening ∈ phase, opening.leaf.length = width ∧ opening.path.length = height) ∧
          phase.map Opening.leafIndex = ps then
        Option.map Prod.fst <$> openAllWithHash H root height width ps phase
      else pure none := by
  unfold openPhaseWithHash
  split_ifs with hc
  · obtain ⟨hshape, rfl⟩ := hc
    exact allM_openAll H _ phase fun o ho ↦ openOneWithHash_eq_climbRoot H (hshape o ho)
  · rfl

end Run

section RunBool

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- A run of a program returning a verdict on a proof: accept when it returns `true` with the
stream and the openings fully consumed (the statement's `runProof`, for a `Bool` program). -/
def runProofBool (program : VerifierProgram Bool) (seed : KeccakState) (proof : Proof) :
    m Bool := do
  match ← run π program ⟨⟨seed, [], none⟩, proof.stream, proof.openings, []⟩ with
  | some (true, s) => pure (s.stream.isEmpty && s.openings.isEmpty)
  | _ => pure false

/-- A program followed by a result: its run is the program's, the result mapped. -/
theorem run_bind_ret [LawfulMonad m] {α β : Type} (P : VerifierProgram α) (f : α → β) :
    ∀ s, run π (P.bind fun a ↦ .ret (f a)) s = Option.map (fun r ↦ (f r.1, r.2)) <$> run π P s := by
  induction P with
  | ret a => intro s; simp [VerifierProgram.bind, run]
  | fail => intro s; simp [VerifierProgram.bind, run]
  | read k ih => intro s; simp only [VerifierProgram.bind, run]; split <;> simp [ih]
  | sample k ih => intro s; simp [VerifierProgram.bind, run, ih]
  | grind bits k ih =>
    intro s; simp only [VerifierProgram.bind, run]; split
    · simp only [map_bind]; congr 1; funext r; split <;> simp [ih]
    · simp
  | commit height width k ih => intro s; simp only [VerifierProgram.bind, run]; split <;> simp [ih]
  | query i ps k ih =>
    intro s; simp only [VerifierProgram.bind, run]; split
    · simp only [map_bind]; congr 1; funext r; split <;> simp [ih]
    · simp

/-- **The statement's run of a program returning nothing** is the run of the program returning
`true` after it. -/
theorem runProof_eq_runProofBool [LawfulMonad m] (P : VerifierProgram Unit) (seed : KeccakState)
    (proof : Proof) :
    runProof π P seed proof = runProofBool π (P.bind fun _ ↦ .ret true) seed proof := by
  simp only [runProof, runProofBool, run_bind_ret, bind_map_left]
  congr 1; funext r; rcases r with _ | ⟨_, s⟩ <;> rfl

end RunBool

/-! ### Runs in `Id` -/

section RunId

variable (H : Bytes → Id Digest256) (F : KeccakState → Id KeccakState)

/-- A sequence's run is the first part's, then the continuation's. -/
theorem runWithHash_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (st : VerifierProgramState) :
    runWithHash H F (p.bind f) st =
      (runWithHash H F p st).bind (fun r => runWithHash H F (f r.1) r.2) := by
  induction p generalizing st with
  | ret a => rfl
  | fail => rfl
  | read k ih =>
    simp only [VerifierProgram.bind, runWithHash]
    split
    · exact ih _ _
    · rfl
  | sample k ih => exact ih _ _
  | grind b k ih =>
    simp only [VerifierProgram.bind, runWithHash]
    split
    · simp only [bind, pure]
      split
      · exact ih _
      · rfl
    · rfl
  | commit h w k ih =>
    simp only [VerifierProgram.bind, runWithHash]
    split
    · exact ih _
    · rfl
  | query i ps k ih =>
    simp only [VerifierProgram.bind, runWithHash]
    split
    · simp only [bind]
      split
      · exact ih _ _
      · rfl
    · rfl

/-- **A `query` runs** exactly when its commitment is read, a phase of openings is left, the phase
is opened, and the continuation runs on the rest. -/
theorem runWithHash_query_eq_some_iff {α : Type} (i : ℕ) (ps : List ℕ)
    (k : List (List K) → VerifierProgram α) (s : VerifierProgramState)
    (r : α × VerifierProgramState) :
    runWithHash (m := Id) H F (.query i ps k) s = some r ↔
      ∃ root height width phase rest rows, s.roots[i]? = some (root, height, width) ∧
        s.openings = phase :: rest ∧
        openPhaseWithHash (m := Id) H root height width ps phase = some rows ∧
        runWithHash (m := Id) H F (k rows) { s with openings := rest } = some r := by
  simp only [runWithHash]
  rcases hr : s.roots[i]? with _ | ⟨root, height, width⟩ <;>
    rcases ho : s.openings with _ | ⟨phase, rest⟩
  · simp [pure]
  · simp [pure]
  · simp [pure]
  · constructor
    · intro h
      simp only [bind] at h
      split at h
      · next rows hp => exact ⟨root, height, width, phase, rest, rows, rfl, rfl, hp, h⟩
      · simp [pure] at h
    · rintro ⟨root', height', width', phase', rest', rows, h1, h2, hp, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h1 h2
      obtain ⟨rfl, rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      simp only [bind]
      rw [hp]
      exact h

end RunId

end LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

section Hash

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- The IV with the hash `H`: the hash of the tag, then the bytecode as its little-endian words
(`Bytecode::new`, `crates/verifier/src/bytecode.rs`). -/
def fiatShamirIvWithHash (bytecode : List K) : m Digest256 :=
  H (versionTag ++ bytecode.flatMap K.toBytes)

/-- The sponge's initial state with the hash `H` and the permutation `F`: `F` of the IV's and the
public input's words, the other lanes zero (`Sponge::new`, `transcript.rs`). -/
def seedWithHash (bytecode : List K) (publicInput : Digest256) : m KeccakState := do
  let fiatShamirIv ← fiatShamirIvWithHash H bytecode
  F (seedInput fiatShamirIv publicInput)

/-- The compiled verifier with the hash `H` and the permutation `F`: the program run on the proof
from the seed. -/
def verifyWithHash (bytecode : List K) (publicInput : Digest256) (π : Proof) : m Bool := do
  let seed ← seedWithHash H F bytecode publicInput
  runProofWithHash H F (leanVmVerifierProgram bytecode publicInput) seed π

/-- **The deferring verifier** with the hash `H` and the permutation `F`, as an aggregate runs it
on a child's proof (`verify_sub`): the IV is given rather than hashed from the bytecode, and the
fixed polynomial's point and value are held to `c`. Only the bytecode's length is read. -/
def verifyDeferredWithHash (bytecode : List K) (iv publicInput : Digest256) (c : BytecodeClaim)
    (π : Proof) : m Bool := do
  let seed ← F (seedInput iv publicInput)
  runProofWithHash H F (deferringVerifierProgram c bytecode publicInput) seed π

end Hash

end LeanVM.Protocol.Verifier

end
