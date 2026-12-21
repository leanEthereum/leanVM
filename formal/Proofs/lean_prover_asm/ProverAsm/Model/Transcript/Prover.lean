module

public import ProverAsm.Model.Transcript.Grind

/-!
# The prover's proof buffer, as the Rust writes it

`ProverState` (`crates/prover/fiat_shamir_prover/src/transcript.rs`): the Fiat-Shamir state, the
proof's bytes so far and the Merkle openings so far, in protocol order. A scalar is observed and
sent as its three words (`addScalar`), a root observed as its two halves and sent as its 32 bytes
(`addRoot`), a grind's nonce sent as a scalar (`grind`), an opening kept apart (`addMerkleOpening`),
and `intoProof` puts the openings after the rest, the last one first.

`proveFrom` drives a prover state along a verifier's program and a script as the specification's
run does (`runFrom`, `Spec/Prover/Run.lean`): each step one call of the state's methods.
`proveFrom_intoProof` proves the bytes it leaves the specification's, from any state that holds
the run's sponge, for a program whose grinds are of `1` to `63` bits (`GrindsOk`), and
`proveFrom_new` the whole proof from `new`.
-/

@[expose] public section

namespace ProverAsm.Model.Transcript

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.KeccakHash

/-- `ProverState`: the Fiat-Shamir state, the proof's bytes so far, and the openings so far. -/
structure ProverState where
  fs : FsState
  proof : List UInt8
  openings : List (List UInt8)

namespace ProverState

variable (π : KeccakState → KeccakState)

/-- `new`: the state seeded from the IV and the public input, nothing written. -/
def new (iv publicInput : Digest256) : ProverState := ⟨FsState.new π iv publicInput, [], []⟩

/-- `into_proof`: the bytes, then the openings, the last one first. -/
def intoProof (ps : ProverState) : List UInt8 := ps.proof ++ ps.openings.reverse.flatten

/-- `send`: a scalar's three words, little-endian. -/
def send (ps : ProverState) (x : E) : ProverState := { ps with proof := ps.proof ++ x.toBytes }

/-- `add_scalar`: observe, then send. -/
def addScalar (ps : ProverState) (x : E) : ProverState := send { ps with fs := ps.fs.observe π x } x

/-- `add_scalars`: each in turn. -/
def addScalars (ps : ProverState) (xs : List E) : ProverState := xs.foldl (addScalar π) ps

/-- `add_round_poly`: every coefficient but the one the claim fixes, `c_1` for a plain round and
`c_0` for a round whose `eq` weight was factored out. -/
def addRoundPoly (ps : ProverState) (coeffs : List E) (eq : Bool) : ProverState :=
  addScalars π ps (coeffs.eraseIdx (if eq then 0 else 1))

/-- `add_root`: observe its two halves, send its 32 bytes. -/
def addRoot (ps : ProverState) (root : Digest256) : ProverState :=
  { ps with
    fs := (ps.fs.observe π (digestHalves root).1).observe π (digestHalves root).2
    proof := ps.proof ++ digestBytes root }

/-- `sample`. -/
def sample (ps : ProverState) : E × ProverState :=
  let (c, fs) := ps.fs.sample π
  (c, { ps with fs := fs })

/-- `add_merkle_opening`: kept apart, not absorbed. -/
def addMerkleOpening (ps : ProverState) (opening : List UInt8) : ProverState :=
  { ps with openings := ps.openings ++ [opening] }

/-- `grind`: `none` for `GrindFailed`; a nonce found is sent as the scalar `[nonce, 0, 0]`. -/
def grind (ps : ProverState) (bits : Nat) : Option ProverState :=
  match ps.fs.grind π bits with
  | none => none
  | some (none, fs) => some { ps with fs := fs }
  | some (some n, fs) => some (send { ps with fs := fs } (E.ofLimbs (K.ofLane n.toUInt64) 0 0))

end ProverState

/-! ## The prover's run -/

/-- Every grind of the program is of `1` to `63` bits: the verifier's programs build none of zero
bits (`grindProofOfWork`), and the Rust asserts fewer than `64`. -/
def GrindsOk {α : Type} : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, GrindsOk (k x)
  | .sample k => ∀ x, GrindsOk (k x)
  | .grind bits k => 0 < bits ∧ bits < 64 ∧ GrindsOk k
  | .commit _ _ _ k => GrindsOk k
  | .query _ _ k => ∀ rows, GrindsOk (k rows)

variable (π : KeccakState → KeccakState)

/-- **The prover's state driven along a program and a script**, as `runFrom` runs them: a `read`
is `add_scalar` of the script's scalar, a `sample` is `sample`, a `grind` is `grind` (`none` if it
fails), a `commit` builds the matrix's tree and is `add_root` of its root, a `query` is
`add_merkle_opening` of the tree's opening. -/
def proveFrom {α β : Type} :
    VerifierProgram α → Option (Script β) → ProverState → List (Tree × Nat) → Option ProverState
  | .ret _, _, ps, _ => some ps
  | .fail, _, ps, _ => some ps
  | .read k, S, ps, cs => proveFrom (k (Script.msgOf S)) (Script.afterSend S)
      (ps.addScalar π (Script.msgOf S)) cs
  | .sample k, S, ps, cs =>
    let r := ps.sample π
    proveFrom (k r.1) (Script.afterSample r.1 S) r.2 cs
  | .grind bits k, S, ps, cs => match ps.grind π bits with
    | none => none
    | some ps => proveFrom k (Script.afterGrind S) ps cs
  | .commit ht _ row k, S, ps, cs =>
    let tree := Id.run (buildTreeM (m := Id) π ht (Script.wordOf S))
    proveFrom k (Script.afterCommit S) (ps.addRoot π tree.root) (cs ++ [(tree, row)])
  | .query i qs k, S, ps, cs => match cs[i]? with
    | none => some ps
    | some (tree, row) =>
      let rows := qs.map fun q ↦ tree.word (q % 2 ^ tree.height)
      proveFrom (k rows) (Script.afterQuery rows S) (ps.addMerkleOpening (tree.openingBytes row qs)) cs

/-! ## The run's steps in `Id` -/

section Steps

variable {α β : Type} (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × Nat))

theorem runFrom_read (k : E → VerifierProgram α) :
    Id.run (runFrom (m := Id) π (.read k) S sp cs) =
      (Id.run (runFrom (m := Id) π (k (Script.msgOf S)) (Script.afterSend S)
        (Id.run (absorb (m := Id) π sp (Script.msgOf S) dsObserve)) cs)).map
        ((Script.msgOf S).toBytes ++ ·) := rfl

theorem runFrom_sample (k : E → VerifierProgram α) :
    Id.run (runFrom (m := Id) π (.sample k) S sp cs) =
      Id.run (runFrom (m := Id) π (k (Id.run (squeeze (m := Id) π sp)).1)
        (Script.afterSample (Id.run (squeeze (m := Id) π sp)).1 S)
        (Id.run (squeeze (m := Id) π sp)).2 cs) := rfl

theorem runFrom_grind (bits : Nat) (k : VerifierProgram α) :
    Id.run (runFrom (m := Id) π (.grind bits k) S sp cs) =
      match Id.run (findNonceM (m := Id) π bits sp) with
      | none => none
      | some n => (Id.run (runFrom (m := Id) π k (Script.afterGrind S)
          (Id.run (absorbNonce (m := Id) π sp n)).2 cs)).map (n.toBytes ++ ·) := by
  simp only [runFrom]
  generalize findNonceM (m := Id) π bits sp = x
  cases x <;> rfl

theorem runFrom_commit (ht w row : Nat) (k : VerifierProgram α) :
    Id.run (runFrom (m := Id) π (.commit ht w row k) S sp cs) =
      let tree := Id.run (buildTreeM (m := Id) π ht (Script.wordOf S))
      (Id.run (runFrom (m := Id) π k (Script.afterCommit S)
        (Id.run (absorb (m := Id) π (Id.run (absorb (m := Id) π sp (digestHalves tree.root).1
          dsObserve)) (digestHalves tree.root).2 dsObserve))
        (cs ++ [(tree, row)]))).map (digestBytes tree.root ++ ·) := rfl

theorem runFrom_query (i : Nat) (qs : List Nat) (k : List (List K) → VerifierProgram α) :
    Id.run (runFrom (m := Id) π (.query i qs k) S sp cs) =
      match cs[i]? with
      | none => some []
      | some (tree, row) =>
        (Id.run (runFrom (m := Id) π (k (qs.map fun q ↦ tree.word (q % 2 ^ tree.height)))
          (Script.afterQuery (qs.map fun q ↦ tree.word (q % 2 ^ tree.height)) S) sp cs)).map
          (· ++ tree.openingBytes row qs) := by
  simp only [runFrom]
  cases cs[i]? with
  | none => rfl
  | some p => rfl

end Steps

/-! ## What each method leaves -/

section Fields

variable (ps : ProverState)

theorem addScalar_fs (x : E) : (ps.addScalar π x).fs = ps.fs.observe π x := by
  simp only [ProverState.addScalar, ProverState.send]
theorem addScalar_proof (x : E) : (ps.addScalar π x).proof = ps.proof ++ x.toBytes := by
  simp only [ProverState.addScalar, ProverState.send]
theorem addScalar_openings (x : E) : (ps.addScalar π x).openings = ps.openings := by
  simp only [ProverState.addScalar, ProverState.send]

theorem addRoot_fs (root : Digest256) :
    (ps.addRoot π root).fs = (ps.fs.observe π (digestHalves root).1).observe π (digestHalves root).2 := by
  simp only [ProverState.addRoot]
theorem addRoot_proof (root : Digest256) :
    (ps.addRoot π root).proof = ps.proof ++ digestBytes root := by
  simp only [ProverState.addRoot]
theorem addRoot_openings (root : Digest256) : (ps.addRoot π root).openings = ps.openings := by
  simp only [ProverState.addRoot]

theorem sample_fst : (ps.sample π).1 = (ps.fs.sample π).1 := by
  simp only [ProverState.sample]
theorem sample_fs : (ps.sample π).2.fs = (ps.fs.sample π).2 := by
  simp only [ProverState.sample]
theorem sample_proof : (ps.sample π).2.proof = ps.proof := by
  simp only [ProverState.sample]
theorem sample_openings : (ps.sample π).2.openings = ps.openings := by
  simp only [ProverState.sample]

theorem addMerkleOpening_fs (o : List UInt8) : (ps.addMerkleOpening o).fs = ps.fs := by
  simp only [ProverState.addMerkleOpening]
theorem addMerkleOpening_proof (o : List UInt8) : (ps.addMerkleOpening o).proof = ps.proof := by
  simp only [ProverState.addMerkleOpening]
theorem addMerkleOpening_openings (o : List UInt8) :
    (ps.addMerkleOpening o).openings = ps.openings ++ [o] := by
  simp only [ProverState.addMerkleOpening]

theorem nonceOf_eq (n : Nat) : nonceOf n = E.ofLimbs (K.ofLane n.toUInt64) 0 0 := rfl

/-- `grind` of a positive number of bits: the search's nonce, bound and sent. -/
theorem grind_of_pos' {bits : Nat} (hb0 : 0 < bits) :
    ps.grind π bits = (grindNonce π ps.fs bits).map fun n ↦
      ⟨ps.fs.absorbNonce π n.toUInt64, ps.proof ++ (nonceOf n).toBytes, ps.openings⟩ := by
  rw [ProverState.grind, grind_of_pos π _ hb0]
  cases grindNonce π ps.fs bits with
  | none => rfl
  | some n => simp only [Option.map_some, ProverState.send, nonceOf_eq]

end Fields

/-- **The prover's bytes are the specification's run.** From a state that holds the run's sponge,
along a program whose grinds are of `1` to `63` bits, the prover's run fails where the
specification's does, and otherwise its proof is the bytes written so far, the run's bytes, then
the openings so far, the last one first. -/
theorem proveFrom_intoProof {α β : Type} (P : VerifierProgram α) :
    ∀ (_ : GrindsOk P) (S : Option (Script β)) (ps : ProverState) (sp : Sponge)
      (cs : List (Tree × Nat)), Holds ps.fs sp →
      (proveFrom π P S ps cs).map ProverState.intoProof =
        (Id.run (runFrom (m := Id) π P S sp cs)).map
          fun r ↦ ps.proof ++ r ++ ps.openings.reverse.flatten := by
  induction P with
  | ret a =>
    intro _ S ps sp cs _
    simp only [proveFrom, runFrom, Option.map_some, ProverState.intoProof]
    rw [show (pure (some []) : Id (Option Bytes)).run = some [] from rfl, Option.map_some,
      List.append_nil]
  | fail =>
    intro _ S ps sp cs _
    simp only [proveFrom, runFrom, Option.map_some, ProverState.intoProof]
    rw [show (pure (some []) : Id (Option Bytes)).run = some [] from rfl, Option.map_some,
      List.append_nil]
  | read k ih =>
    intro hP S ps sp cs h
    have h' : Holds (ps.addScalar π (Script.msgOf S)).fs
        (Id.run (absorb (m := Id) π sp (Script.msgOf S) dsObserve)) := by
      rw [addScalar_fs]; exact holds_observe π h _
    rw [runFrom_read]
    simp only [proveFrom]
    rw [ih _ (hP _) _ (ps.addScalar π (Script.msgOf S)) _ _ h', addScalar_proof, addScalar_openings, Option.map_map]
    simp only [Function.comp_def, List.append_assoc]
  | sample k ih =>
    intro hP S ps sp cs h
    have hs := holds_sample π h
    have h' : Holds (ps.sample π).2.fs (Id.run (squeeze (m := Id) π sp)).2 := by
      rw [sample_fs]; exact hs.2
    have e : (ps.sample π).1 = (Id.run (squeeze (m := Id) π sp)).1 := by rw [sample_fst]; exact hs.1
    rw [runFrom_sample]
    simp only [proveFrom]
    rw [e, ih _ (hP _) _ (ps.sample π).2 _ _ h', sample_proof, sample_openings]
  | grind bits k ih =>
    intro hP S ps sp cs h
    obtain ⟨hb0, hb, hk⟩ := hP
    rw [runFrom_grind, ← grindNonce_eq π h hb]
    simp only [proveFrom]
    rw [grind_of_pos' π ps hb0]
    cases grindNonce π ps.fs bits with
    | none => rfl
    | some n =>
      simp only [Option.map_some]
      have h' : Holds (ps.fs.absorbNonce π n.toUInt64)
          (Id.run (absorbNonce (m := Id) π sp (nonceOf n))).2 := by
        rw [nonceOf_eq]; exact holds_absorbNonce π h n.toUInt64
      rw [ih hk _ ⟨ps.fs.absorbNonce π n.toUInt64, ps.proof ++ (nonceOf n).toBytes, ps.openings⟩ _ _ h',
        Option.map_map]
      simp only [Function.comp_def, List.append_assoc]
  | commit ht w row k ih =>
    intro hP S ps sp cs h
    rw [runFrom_commit]
    simp only [proveFrom]
    have h' : Holds (ps.addRoot π (Id.run (buildTreeM (m := Id) π ht (Script.wordOf S))).root).fs
        (Id.run (absorb (m := Id) π (Id.run (absorb (m := Id) π sp
          (digestHalves (Id.run (buildTreeM (m := Id) π ht (Script.wordOf S))).root).1 dsObserve))
          (digestHalves (Id.run (buildTreeM (m := Id) π ht (Script.wordOf S))).root).2
          dsObserve)) := by
      rw [addRoot_fs]; exact holds_observe π (holds_observe π h _) _
    rw [ih hP _ (ps.addRoot π (Id.run (buildTreeM (m := Id) π ht (Script.wordOf S))).root) _ _ h',
      addRoot_proof, addRoot_openings, Option.map_map]
    simp only [Function.comp_def, List.append_assoc]
  | query i qs k ih =>
    intro hP S ps sp cs h
    rw [runFrom_query]
    simp only [proveFrom]
    cases cs[i]? with
    | none => simp only [Option.map_some, ProverState.intoProof, List.append_nil]
    | some p =>
      obtain ⟨tree, row⟩ := p
      simp only
      rw [ih _ (hP _) _ (ps.addMerkleOpening (tree.openingBytes row qs)) _ _
        (by rw [addMerkleOpening_fs]; exact h), addMerkleOpening_proof,
        addMerkleOpening_openings, Option.map_map]
      simp only [Function.comp_def, List.reverse_append, List.reverse_singleton, List.append_assoc, List.singleton_append, List.flatten_cons]

/-- **The prover's proof from `new` is the specification's `runScript`** from the seed's sponge. -/
theorem proveFrom_new {β : Type} (P : VerifierProgram Unit) (hP : GrindsOk P) (S : Script β)
    (iv publicInput : Digest256) :
    (proveFrom π P (some S) (ProverState.new π iv publicInput) []).map ProverState.intoProof =
      Id.run (runScript (m := Id) π P S (π (seedInput iv publicInput))) := by
  have h : Holds (ProverState.new π iv publicInput).fs ⟨π (seedInput iv publicInput), [], none⟩ :=
    holds_new π iv publicInput
  rw [proveFrom_intoProof π P hP _ _ _ _ h, runScript]
  simp only [ProverState.new, List.nil_append, List.reverse_nil, List.flatten_nil, List.append_nil,
    Option.map_id']

end ProverAsm.Model.Transcript

end
