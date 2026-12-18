/-
  LeanVM.Protocol.Compile.Rom.Bridge

  The compiled verifier as an oracle computation, and the bridge from its runs against the
  logged random oracles to its deterministic run under the final log's answers.
-/

module

public import LeanVM.Protocol.Compile.Rom.History
public import LeanVM.Protocol.Compile.Rom.Potential
public import LeanVM.Protocol.ToVCVio.Rom.LoggedOracle
public import LeanVM.Protocol.WithHash

/-!
# The verifier against the random oracles

The hash of the compiled verifier is a random oracle `Bytes →ₒ Digest256` and its permutation a
random oracle `KState →ₒ KState` (`HashSpec`); the verifier is the generic `verify` of
`LeanVM.Protocol.Compile.Rom.History` at the queries `callKeccak256` and `callKeccakF1600` (`verifierComp`).

* `simulateQ_verify`: interpreting the queries of `verifierComp` by any implementation is
  running `verify` with that implementation as the hash and the permutation; the verifier
  commutes with simulation because each of its parts does (`simulateQ_open`, …,
  `simulateQ_run`).
* `simulateQ_look_of_mem_support`: every outcome of a computation run against the logged random
  oracles (`loggedRO`) is the computation's value when each query is answered by the final log,
  or any longer log: the run only appends, and an answered query keeps its answer.
* `verifyFam_of_mem_support_logExperiment`: so on every reachable outcome of the logged
  experiment in which the verifier accepts, `verify` accepts with the hash and the permutation
  answered by the final log. This is the hypothesis of the final inequality
  (`LeanVM.Protocol.Compile.Rom.Final`).
-/

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec

@[expose] public section

export LeanVM (KeccakCalls callKeccak256 callKeccakF1600 HashCalls callPermutation)

variable {dw : ℕ} {kit : HashKit dw}

/-- The seeded verifier as an oracle computation. -/
def verifierComp (σ : Seed 4) (P : VerifierProgram Bool) (π : Proof) : OracleComp KeccakCalls Bool :=
  verify callKeccak256 callKeccakF1600 σ P π

/-! ## Simulation commutes with the verifier -/

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl (HashCalls dw) r)

/-- The hash an implementation answers. -/
def implH : Bytes → r (Digest dw) := fun x ↦ impl (.inl x)

/-- The permutation an implementation answers. -/
def implF : KeccakState → r KeccakState := fun s ↦ impl (.inr s)

/-- The hash an implementation answers on messages, at a kit. -/
def _root_.LeanVM.Protocol.Compile.HashKit.implHash (kit : HashKit dw) : Bytes → r (Digest dw) :=
  fun x ↦ impl (.inl (x ++ kit.tag))

theorem simulateQ_callHash (kit : HashKit dw) (x : Bytes) :
    simulateQ impl (kit.callHash x) = kit.implHash impl x := by
  simp [HashKit.callHash, HashKit.implHash]

theorem simulateQ_callPermutation (s : KeccakState) :
    simulateQ impl (callPermutation s) = implF impl s := by
  simp [callPermutation, implF]

namespace Calls

theorem simulateQ_duplex (sp : Sponge) :
    simulateQ impl (duplex callPermutation sp) = duplex (implF impl) sp := by
  simp only [duplex, simulateQ_bind, simulateQ_callPermutation, simulateQ_pure]

theorem simulateQ_absorb (sp : Sponge) (x : E) (tag : ℕ) :
    simulateQ impl (Compile.absorb callPermutation sp x tag) =
      Compile.absorb (implF impl) sp x tag := by
  simp only [Compile.absorb]
  split
  · simp only [simulateQ_bind, simulateQ_duplex, simulateQ_pure]
  · simp

theorem simulateQ_squeeze (sp : Sponge) :
    simulateQ impl (squeeze callPermutation sp) = squeeze (implF impl) sp := by
  simp only [squeeze]
  split
  · simp
  · simp only [simulateQ_bind, simulateQ_duplex, simulateQ_pure]

theorem simulateQ_absorbNonce (sp : Sponge) (n : E) :
    simulateQ impl (absorbNonce callPermutation sp n) = absorbNonce (implF impl) sp n := by
  simp only [absorbNonce, simulateQ_bind, simulateQ_absorb, simulateQ_duplex, simulateQ_pure]

theorem simulateQ_hsRun (kit : HashKit dw) :
    ∀ (fs : List (List (Digest dw) → Bytes)) (ds : List (Digest dw)),
      simulateQ impl (Seed.hsRun kit.callHash fs ds) = Seed.hsRun (kit.implHash impl) fs ds
  | [], ds => by simp [Seed.hsRun]
  | f :: fs, ds => by
    simp only [Seed.hsRun, simulateQ_bind, simulateQ_callHash]
    congr 1; funext d; exact simulateQ_hsRun kit fs _

/-- **A seeding at a kit commutes with simulation.** -/
theorem simulateQ_seedRun (kit : HashKit dw) (σ : Seed dw) :
    simulateQ impl (σ.run kit.callHash callPermutation) =
      σ.run (kit.implHash impl) (implF impl) := by
  simp only [Seed.run, simulateQ_bind, simulateQ_hsRun, simulateQ_callPermutation]

end Calls

end Commute

section CommuteStock

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

theorem simulateQ_queryH (x : Bytes) : simulateQ impl (callKeccak256 x) = implH impl x := by
  simp [callKeccak256, implH]

/-- leanVM's kit has no suffix: its call to the hash is Keccak-256's. -/
@[simp] theorem callHash_keccak : HashKit.keccak.callHash = callKeccak256 :=
  funext fun x ↦ by
    unfold HashKit.callHash callKeccak256
    rw [HashKit.keccak_tag, List.append_nil]

omit [Monad r] [LawfulMonad r] in
/-- leanVM's kit has no suffix: the hash an implementation answers on its messages is the hash it
answers. -/
@[simp] theorem implHash_keccak : HashKit.keccak.implHash impl = implH impl :=
  funext fun x ↦ by
    unfold HashKit.implHash implH
    rw [HashKit.keccak_tag, List.append_nil]

theorem simulateQ_queryF (s : KeccakState) : simulateQ impl (callKeccakF1600 s) = implF impl s :=
  simulateQ_callPermutation impl s

/-- Simulation commutes with an opening: it is a monad morphism. -/
theorem simulateQ_open (root : Digest256) (ht w row : ℕ) (ps : List ℕ) (bytes : Bytes) :
    simulateQ impl (openWithHash callKeccak256 root ht w row ps bytes) =
      openWithHash (implH impl) root ht w row ps bytes := by
  rw [openWithHash_natural (fun {_} ↦ simulateQ impl) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  congr 1
  funext x
  exact simulateQ_queryH impl x

theorem simulateQ_duplex (sp : Sponge) :
    simulateQ impl (duplex callKeccakF1600 sp) = duplex (implF impl) sp :=
  Calls.simulateQ_duplex impl sp

theorem simulateQ_absorb (sp : Sponge) (x : E) (tag : ℕ) :
    simulateQ impl (Compile.absorb callKeccakF1600 sp x tag) =
      Compile.absorb (implF impl) sp x tag :=
  Calls.simulateQ_absorb impl sp x tag

theorem simulateQ_squeeze (sp : Sponge) :
    simulateQ impl (squeeze callKeccakF1600 sp) = squeeze (implF impl) sp :=
  Calls.simulateQ_squeeze impl sp

theorem simulateQ_absorbNonce (sp : Sponge) (n : E) :
    simulateQ impl (absorbNonce callKeccakF1600 sp n) = absorbNonce (implF impl) sp n :=
  Calls.simulateQ_absorbNonce impl sp n

theorem simulateQ_run :
    ∀ (p : VerifierProgram Bool) (s : VerifierProgramState),
      simulateQ impl (runWithHash callKeccak256 callKeccakF1600 p s) = runWithHash (implH impl) (implF impl) p s
  | .ret a, s => by simp [runWithHash]
  | .fail, s => by simp [runWithHash]
  | .read k, s => by
    simp only [runWithHash]
    split
    · simp only [simulateQ_bind, simulateQ_absorb]
      congr 1; funext sp; exact simulateQ_run _ _
    · simp
  | .sample k, s => by
    simp only [runWithHash, simulateQ_bind, simulateQ_squeeze]
    congr 1; funext r; exact simulateQ_run _ _
  | .grind bits k, s => by
    simp only [runWithHash]
    split
    · simp only [simulateQ_bind, simulateQ_absorbNonce]
      congr 1; funext r
      split
      · exact simulateQ_run _ _
      · simp
    · simp
  | .commit ht w row k, s => by
    simp only [runWithHash]
    split
    · simp only [simulateQ_bind, simulateQ_absorb]
      congr 1; funext sp0; congr 1; funext sp1
      exact simulateQ_run _ _
    · simp
  | .query i ps k, s => by
    simp only [runWithHash]
    split
    · simp only [simulateQ_bind, simulateQ_open]
      congr 1; funext o
      split
      · exact simulateQ_run _ _
      · simp
    · simp

theorem simulateQ_runProof (P : VerifierProgram Bool) (seed : KeccakState) (π : Proof) :
    simulateQ impl (runProofWithHash callKeccak256 callKeccakF1600 P seed π) =
      runProofWithHash (implH impl) (implF impl) P seed π := by
  simp only [runProofWithHash, simulateQ_bind, simulateQ_run]
  congr 1; funext o
  split <;> simp

theorem simulateQ_hsRun :
    ∀ (fs : List (List Digest256 → Bytes)) (ds : List Digest256),
      simulateQ impl (Seed.hsRun callKeccak256 fs ds) = Seed.hsRun (implH impl) fs ds
  | [], ds => by simp [Seed.hsRun]
  | f :: fs, ds => by
    simp only [Seed.hsRun, simulateQ_bind, simulateQ_queryH]
    congr 1; funext d; exact simulateQ_hsRun fs _

theorem simulateQ_seedRun (σ : Seed 4) :
    simulateQ impl (σ.run callKeccak256 callKeccakF1600) = σ.run (implH impl) (implF impl) := by
  simp only [Seed.run, simulateQ_bind, simulateQ_hsRun, simulateQ_queryF]

/-- **The verifier commutes with simulation.** -/
theorem simulateQ_verify (σ : Seed 4) (P : VerifierProgram Bool) (π : Proof) :
    simulateQ impl (verifierComp σ P π) = verify (implH impl) (implF impl) σ P π := by
  simp only [verifierComp, verify, simulateQ_bind, simulateQ_seedRun, simulateQ_runProof]

end CommuteStock

/-! ## Runs against the logged oracles -/

/-- The answers of a log, as an implementation of the oracles in `Option`. -/
def lookImpl (ℓ : Log dw) : QueryImpl (HashCalls dw) Option := logLookup ℓ

theorem logLookup_of_prefix {ℓ ℓ' : Log dw} (hp : ℓ <+: ℓ') {t : Bytes ⊕ KeccakState}
    {v : (HashCalls dw).Range t} (h : logLookup ℓ t = some v) : logLookup ℓ' t = some v := by
  rcases t with x | s
  · exact lookH_of_prefix hp h
  · exact lookF_of_prefix hp h

theorem logLookup_logRecord_self {ℓ : Log dw} {t : Bytes ⊕ KeccakState} (h : logLookup ℓ t = none)
    (u : (HashCalls dw).Range t) : logLookup (logRecord ℓ t u) t = some u := by
  rw [logLookup_logRecord ℓ t u h t]
  simp

theorem prefix_logRecord (ℓ : Log dw) (t : Bytes ⊕ KeccakState) (u : (HashCalls dw).Range t) :
    ℓ <+: logRecord ℓ t u := by
  rcases t with x | s <;> exact List.prefix_append _ _

/-- **Runs against the logged oracles.** Every outcome of a run against `loggedRO` from `ℓ` ends
with a log extending `ℓ`, and is the computation's value when every query is answered by any
log extending the final one. -/
theorem simulateQ_look_of_mem_support {β : Type} (oa : OracleComp (HashCalls dw) β) :
    ∀ (ℓ : Log dw) (z : β × Log dw), z ∈ support ((simulateQ loggedRO oa).run ℓ) →
      ℓ <+: z.2 ∧ ∀ ℓ', z.2 <+: ℓ' → simulateQ (lookImpl ℓ') oa = some z.1 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro ℓ z hz
    simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
        Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨List.prefix_refl _, fun _ _ ↦ rfl⟩
  | query_bind t mx ih =>
    intro ℓ z hz
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    simp only [OracleQuery.input_query, monadLift_self] at hz
    change z ∈ support ((loggedRO t).run ℓ >>= fun p ↦ (simulateQ loggedRO (mx p.1)).run p.2)
      at hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have hp' : ℓ <+: p.2 ∧ logLookup p.2 t = some p.1 := by
      rw [loggedRO_isLazySampler t ℓ] at hp
      beta_reduce at hp
      rcases hl : logLookup ℓ t with _ | u
      · rw [hl] at hp
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        obtain ⟨u, -, rfl⟩ := hp
        exact ⟨prefix_logRecord ℓ t u, logLookup_logRecord_self hl u⟩
      · rw [hl] at hp
        simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨List.prefix_refl _, hl⟩
    obtain ⟨h1, h2⟩ := ih p.1 p.2 z hz
    refine ⟨hp'.1.trans h1, fun ℓ' hℓ' ↦ ?_⟩
    rw [simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id]
    change (logLookup ℓ' t).bind (fun u ↦ simulateQ _ (mx u)) = _
    rw [logLookup_of_prefix (h1.trans hℓ') hp'.2]
    exact h2 ℓ' hℓ'

/-- **The verifier of a family of statements**: on a statement and a proof, the statement's
seeded verifier, run from its root node. -/
def verifierFam {X : Type} (σ : Seeds X) (P : VerifierProgram Bool) (z : X × Proof) :
    OracleComp KeccakCalls Bool :=
  verifierComp (σ.seed z.1) (nodeAt P (σ.root z.1)) z.2

/-- **The bridge, for a family.** On every reachable outcome of the logged experiment in which
the verifier accepts, the statement's seeded verifier accepts the adversary's proof with every
query answered by the final log. -/
theorem verifyFam_of_mem_support_logExperiment {X : Type} {σ : Seeds X} {P : VerifierProgram Bool}
    (A : OracleComp KeccakCalls (X × Proof)) {z : ((X × Proof) × Bool) × Log 4}
    (hz : z ∈ support (logExperiment A (verifierFam σ P))) (hacc : z.1.2 = true) :
    verify (lookH z.2) (lookF z.2) (σ.seed z.1.1.1) (nodeAt P (σ.root z.1.1.1)) z.1.1.2 =
      some true := by
  have h := (simulateQ_look_of_mem_support _ [] z hz).2 z.2 (List.prefix_refl _)
  rw [simulateQ_bind] at h
  obtain ⟨π, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_map] at h
  obtain ⟨b, hb, hπb⟩ := Option.map_eq_some_iff.mp h
  rw [← hπb] at hacc ⊢
  rw [verifierFam, simulateQ_verify] at hb
  simp only at hacc
  rw [← hacc]
  exact hb

end
end LeanVM.Protocol.Compile.Rom
