/-
  LeanVM.FvEntry.Phases

  The honest prover's run as the prover's transcript state threaded through its phases: the
  transcript bridge the x86 binary's phase contracts compose against.
-/

module

public import Statement.Prover.Prove

/-!
# The transcript bridge

`runScript F P S seed fuel` (`Statement/Prover/Run.lean`) runs a script against the verifier's
program from the sponge's seed. The binary (`ProverState`, `crates/fiat_shamir_prover`) instead
threads one transcript state through its phases. This file states the run that way.

* `PState`: the prover's transcript state, the sponge, the trees committed so far, the scalars
  sent so far and the openings so far; `PState.proof` is the proof it holds.
* The state's operations, each what the run does at one move: `observe` (`add_scalar`), `sample`
  (`sample`), `grind` (`grind`, `grind_sample`: the smallest valid nonce, `findNonce_eq_find?`),
  `commit` (the root's two halves observed), `openAt` (the openings of one phase).
  `runFromState_read`, `runFromState_sample`, `runFromState_grind`, `runFromState_commit` and
  `runFromState_query` say the run takes exactly these steps.
* `phaseRun F fuel P S σ`: one phase, the verifier's phase `P` beside the script's node `S`, from
  the state `σ`: `.done a S' σ'` when `P` returns `a` (the script's node then `S'`, `some (.ret b)`
  for a script that ends with its phase), `.stop σ'` when the proof ends inside the phase, and
  `.early b P' σ'` when the script returns `b` with `P'` of the phase left; `none` when a grind
  finds no nonce.
* `runFromState_bind`: the run of `P >>= k` beside the script `S >>= g` is the phase's run, then
  the rest (`seqPhase`), for every program, script and monad; no hypothesis.
* `runFromState_step`: a phase that ends together with its script hands the next phase the
  verifier's value `a`, the script's value `b` and the state `σ'`.
* `runScript_honest`: the honest script's proof is the last state's, when each of its nine phases
  (announcement, commitment, out-of-domain sample, bus, table, public input, Keccak, ring
  switching, opening) ends together with its script, from the seed's state; `prove_eq_runScript`
  gives `prove` over a permutation in `Id` as that run.
-/

@[expose] public section

namespace LeanVM.FvEntry.Phases

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## The prover's transcript state -/

/-- The prover's transcript state (`ProverState`, `crates/fiat_shamir_prover`): the sponge, the
trees committed so far, the scalars sent so far and the openings so far, one list per phase. -/
structure PState where
  /-- The Fiat-Shamir sponge. -/
  sponge : Sponge
  /-- The trees committed so far, in order. -/
  trees : List Tree
  /-- The scalars sent so far, in order. -/
  stream : List E
  /-- The openings so far, one list per opened phase. -/
  openings : List (List Opening)

/-- The state at the seed: nothing sent, committed or opened. -/
def PState.init (seed : KeccakState) : PState := ⟨⟨seed, [], none⟩, [], [], []⟩

/-- The proof a state holds. -/
def PState.proof (σ : PState) : Proof := ⟨σ.stream, σ.openings⟩

section Ops

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- Send a scalar (`add_scalar`): absorbed with tag `1`, appended to the stream. -/
def observe (σ : PState) (x : E) : m PState := do
  let sp ← absorb F σ.sponge x dsObserve
  pure { σ with sponge := sp, stream := σ.stream ++ [x] }

/-- Squeeze a challenge (`sample`). -/
def sample (σ : PState) : m (E × PState) := do
  let r ← squeeze F σ.sponge
  pure (r.1, { σ with sponge := r.2 })

/-- A proof of work of `bits` bits (`grind`; with `outsideK`, `grind_sample`'s grind): the smallest
valid nonce below `fuel`, absorbed and permuted, appended to the stream; `none` if none is. -/
def grind (bits : ℕ) (outsideK : Bool) (fuel : ℕ) (σ : PState) : m (Option (E × PState)) := do
  match ← findNonceM F bits outsideK σ.sponge fuel with
  | none => pure none
  | some n => do
    let r ← absorbNonce F σ.sponge n
    pure (some (n, { σ with sponge := r.2, stream := σ.stream ++ [n] }))

/-- Commit the `2^height` rows of a matrix: its Merkle tree kept, its root's two halves observed. -/
def commit (height : ℕ) (word : Word) (σ : PState) : m PState := do
  let tree ← buildTreeM F height word
  let sp0 ← absorb F σ.sponge (digestHalves tree.root).1 dsObserve
  let sp1 ← absorb F sp0 (digestHalves tree.root).2 dsObserve
  pure ⟨sp1, σ.trees ++ [tree],
    σ.stream ++ [(digestHalves tree.root).1, (digestHalves tree.root).2], σ.openings⟩

end Ops

/-- Open the `i`-th tree at the positions: the rows, and the state with the openings appended as
one phase; `none` without an `i`-th tree. -/
def openAt (i : ℕ) (ps : List ℕ) (σ : PState) : Option (List (List K) × PState) :=
  σ.trees[i]?.map fun tree ↦ (ps.map fun q ↦ tree.word (q % 2 ^ tree.height),
    { σ with openings := σ.openings ++ [ps.map tree.opening] })

/-! ## The run from a state -/

section Run

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- The run of a script's node against a program from a state: the proof the state holds, then
what the run sends and opens from there. -/
def runFromState (fuel : ℕ) {α β : Type} (P : VerifierProgram α) (S : Option (Script β))
    (σ : PState) : m (Option Proof) := do
  let r ← runFrom F fuel P S σ.sponge σ.trees
  pure (r.map fun t ↦ ⟨σ.stream ++ t.1, σ.openings ++ t.2⟩)

/-- The script's value where its node has returned. -/
def retOf {β : Type} : Option (Script β) → Option β
  | some (.ret b) => some b
  | _ => none

/-- How a phase ends. -/
inductive PhaseEnd (α β : Type) : Type where
  /-- The verifier's phase returned `a`, the script's node then `S`. -/
  | done (a : α) (S : Option (Script β)) (σ : PState)
  /-- The proof ended inside the phase (a rejection, or an opening of a missing tree). -/
  | stop (σ : PState)
  /-- The script returned `b` with `P` of the verifier's phase left. -/
  | early (b : β) (P : VerifierProgram α) (σ : PState)

/-- **One phase**: the verifier's phase `P` beside the script's node `S`, from the state `σ`, the
moves as `runFrom` makes them; `none` when a grind finds no nonce below `fuel`. -/
def phaseRun (fuel : ℕ) {α β : Type} :
    VerifierProgram α → Option (Script β) → PState → m (Option (PhaseEnd α β))
  | .ret a, S, σ => pure (some (.done a S σ))
  | .fail, _, σ => pure (some (.stop σ))
  | .read k, S, σ => match retOf S with
    | some b => pure (some (.early b (.read k) σ))
    | none => do
      let σ' ← observe F σ (Script.msgOf S)
      phaseRun fuel (k (Script.msgOf S)) (Script.afterSend S) σ'
  | .sample k, S, σ => match retOf S with
    | some b => pure (some (.early b (.sample k) σ))
    | none => do
      let r ← sample F σ
      phaseRun fuel (k r.1) (Script.afterSample r.1 S) r.2
  | .grind bits k, S, σ => match retOf S with
    | some b => pure (some (.early b (.grind bits k) σ))
    | none => do
      match ← grind F bits (Script.outsideKOf S) fuel σ with
      | none => pure none
      | some r => phaseRun fuel k (Script.afterGrind S) r.2
  | .commit ht w k, S, σ => match retOf S with
    | some b => pure (some (.early b (.commit ht w k) σ))
    | none => do
      let σ' ← commit F ht (Script.wordOf S) σ
      phaseRun fuel k (Script.afterCommit S) σ'
  | .query i ps k, S, σ => match retOf S with
    | some b => pure (some (.early b (.query i ps k) σ))
    | none => match openAt i ps σ with
      | none => pure (some (.stop σ))
      | some r => phaseRun fuel (k r.1) (Script.afterQuery r.1 S) r.2

/-- The run after a phase, the verifier continuing with `k` and the script with `g`. -/
def seqPhase (fuel : ℕ) {α β γ δ : Type} (k : α → VerifierProgram γ) (g : β → Script δ) :
    Option (PhaseEnd α β) → m (Option Proof)
  | none => pure none
  | some (.stop σ) => pure (some σ.proof)
  | some (.done a S σ) => runFromState F fuel (k a) (S.map (·.bind g)) σ
  | some (.early b P σ) => runFromState F fuel (P.bind k) (some (g b)) σ

end Run

/-! ## The run's steps are the state's operations -/

section Steps

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)
variable (fuel : ℕ) {α β : Type}

theorem runFromState_ret (a : α) (S : Option (Script β)) (σ : PState) :
    runFromState F fuel (.ret a) S σ = pure (some σ.proof) := by
  simp [runFromState, runFrom, PState.proof]

theorem runFromState_fail (S : Option (Script β)) (σ : PState) :
    runFromState F fuel (.fail : VerifierProgram α) S σ = pure (some σ.proof) := by
  simp [runFromState, runFrom, PState.proof]

/-- A read: the script's scalar observed. -/
theorem runFromState_read (k : E → VerifierProgram α) (S : Option (Script β)) (σ : PState) :
    runFromState F fuel (.read k) S σ = (do
      let σ' ← observe F σ (Script.msgOf S)
      runFromState F fuel (k (Script.msgOf S)) (Script.afterSend S) σ') := by
  simp [runFromState, runFrom, observe, Option.map_map, Function.comp_def]

/-- A sample: a challenge squeezed. -/
theorem runFromState_sample (k : E → VerifierProgram α) (S : Option (Script β)) (σ : PState) :
    runFromState F fuel (.sample k) S σ = (do
      let r ← sample F σ
      runFromState F fuel (k r.1) (Script.afterSample r.1 S) r.2) := by
  simp [runFromState, runFrom, sample]

/-- A proof of work: the smallest valid nonce, sent. -/
theorem runFromState_grind (bits : ℕ) (k : VerifierProgram α) (S : Option (Script β))
    (σ : PState) :
    runFromState F fuel (.grind bits k) S σ = (do
      match ← grind F bits (Script.outsideKOf S) fuel σ with
      | none => pure none
      | some r => runFromState F fuel k (Script.afterGrind S) r.2) := by
  simp only [runFromState, runFrom, grind, bind_assoc]
  congr 1; funext o
  rcases o with _ | n
  · simp
  · simp [Option.map_map, Function.comp_def]

/-- A commitment: the matrix's tree built, its root sent. -/
theorem runFromState_commit (ht w : ℕ) (k : VerifierProgram α) (S : Option (Script β))
    (σ : PState) :
    runFromState F fuel (.commit ht w k) S σ = (do
      let σ' ← commit F ht (Script.wordOf S) σ
      runFromState F fuel k (Script.afterCommit S) σ') := by
  simp [runFromState, runFrom, commit, Option.map_map, Function.comp_def]

/-- An opening: the rows read off the tree, the openings appended as one phase. -/
theorem runFromState_query (i : ℕ) (ps : List ℕ) (k : List (List K) → VerifierProgram α)
    (S : Option (Script β)) (σ : PState) :
    runFromState F fuel (.query i ps k) S σ = match openAt i ps σ with
      | none => pure (some σ.proof)
      | some r => runFromState F fuel (k r.1) (Script.afterQuery r.1 S) r.2 := by
  unfold runFromState openAt
  simp only [runFrom]
  rcases h : σ.trees[i]? with _ | tree
  · simp [PState.proof]
  · simp [Option.map_map, Function.comp_def]

/-- The proof from a seed is the run from the seed's state. -/
theorem runScript_eq_runFromState (P : VerifierProgram Bool) (S : Script β) (seed : KeccakState) :
    runScript F P S seed fuel = runFromState F fuel P (some S) (PState.init seed) := by
  simp [runScript, runFromState, PState.init]

end Steps

/-! ## The smallest valid nonce

Over a permutation in `Id`, as the binary computes: a proof of work's nonce is the first of
`0, 1, …, fuel - 1` that passes (`List.find?`), the smallest one. The pool's search (`find_first`
over windows) is to be shown to return this one. -/

section Nonce

variable (F : KeccakState → Id KeccakState) (bits : ℕ) (outsideK : Bool) (sp : Sponge)

/-- The nonce `n` passes: its permutation's proof-of-work lane has `bits` low zero bits and its
challenge is usable. -/
def nonceOk (n : ℕ) : Bool :=
  let r := Id.run (absorbNonce F sp (nonceOf n))
  powOk bits r.1 && nonceUsable outsideK (challengeOf r.2.state)

theorem searchM_eq_find? : ∀ (count n : ℕ),
    Id.run (searchM F bits outsideK sp n count) =
      ((List.range' n count).find? (nonceOk F bits outsideK sp)).map nonceOf
  | 0, _ => rfl
  | count + 1, n => by
    have ih := searchM_eq_find? count (n + 1)
    rw [List.range'_succ, List.find?_cons]
    simp only [searchM]
    change Id.run (if nonceOk F bits outsideK sp n then pure (some (nonceOf n))
      else searchM F bits outsideK sp (n + 1) count) = _
    cases nonceOk F bits outsideK sp n
    · simpa using ih
    · rfl

/-- **The proof of work's nonce** is the first passing one below `fuel`. -/
theorem findNonce_eq_find? (fuel : ℕ) :
    Id.run (findNonceM F bits outsideK sp fuel) =
      ((List.range fuel).find? (nonceOk F bits outsideK sp)).map nonceOf := by
  rw [List.range_eq_range']
  exact searchM_eq_find? F bits outsideK sp fuel 0

/-- **The smallest valid nonce**: the search returns `nonceOf n` for the `n < fuel` that passes
with no smaller one passing, and nothing when no `n < fuel` passes. -/
theorem findNonce_eq_some_iff (fuel : ℕ) (x : E) :
    Id.run (findNonceM F bits outsideK sp fuel) = some x ↔
      ∃ n < fuel, nonceOk F bits outsideK sp n = true ∧
        (∀ j < n, nonceOk F bits outsideK sp j = false) ∧ nonceOf n = x := by
  rw [findNonce_eq_find?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [List.find?_range_eq_some] at hn
    exact ⟨n, List.mem_range.1 hn.2.1, hn.1, fun j hj ↦ by simpa using hn.2.2 j hj, rfl⟩
  · rintro ⟨n, hlt, hok, hmin, rfl⟩
    refine ⟨n, List.find?_range_eq_some.2 ⟨hok, List.mem_range.2 hlt, fun j hj ↦ ?_⟩, rfl⟩
    simp [hmin j hj]

theorem findNonce_eq_none_iff (fuel : ℕ) :
    Id.run (findNonceM F bits outsideK sp fuel) = none ↔
      ∀ n < fuel, nonceOk F bits outsideK sp n = false := by
  rw [findNonce_eq_find?, Option.map_eq_none_iff, List.find?_range_eq_none]
  simp

end Nonce

/-! ## Phases -/

section Compose

variable {β δ : Type}

theorem retOf_eq_some {S : Option (Script β)} {b : β} (h : retOf S = some b) :
    S = some (.ret b) := by
  rcases S with _ | (_ | _ | _ | _ | _ | _) <;> simp_all [retOf]

theorem msgOf_map {S : Option (Script β)} (h : retOf S = none) (g : β → Script δ) :
    Script.msgOf (S.map (·.bind g)) = Script.msgOf S := by
  rcases S with _ | (_ | _ | _ | _ | _ | _) <;> first | rfl | simp [retOf] at h

theorem afterSend_map {S : Option (Script β)} (h : retOf S = none) (g : β → Script δ) :
    Script.afterSend (S.map (·.bind g)) = (Script.afterSend S).map (·.bind g) := by
  rcases S with _ | (_ | _ | _ | _ | _ | _) <;> first | rfl | simp [retOf] at h

theorem afterSample_map {S : Option (Script β)} (h : retOf S = none) (g : β → Script δ) (c : E) :
    Script.afterSample c (S.map (·.bind g)) = (Script.afterSample c S).map (·.bind g) := by
  rcases S with _ | (_ | _ | _ | _ | _ | _) <;> first | rfl | simp [retOf] at h

theorem outsideKOf_map {S : Option (Script β)} (h : retOf S = none) (g : β → Script δ) :
    Script.outsideKOf (S.map (·.bind g)) = Script.outsideKOf S := by
  rcases S with _ | (_ | _ | _ | _ | _ | _) <;> first | rfl | simp [retOf] at h

theorem afterGrind_map {S : Option (Script β)} (h : retOf S = none) (g : β → Script δ) :
    Script.afterGrind (S.map (·.bind g)) = (Script.afterGrind S).map (·.bind g) := by
  rcases S with _ | (_ | _ | _ | _ | _ | _) <;> first | rfl | simp [retOf] at h

theorem wordOf_map {S : Option (Script β)} (h : retOf S = none) (g : β → Script δ) :
    Script.wordOf (S.map (·.bind g)) = Script.wordOf S := by
  rcases S with _ | (_ | _ | _ | _ | _ | _) <;> first | rfl | simp [retOf] at h

theorem afterCommit_map {S : Option (Script β)} (h : retOf S = none) (g : β → Script δ) :
    Script.afterCommit (S.map (·.bind g)) = (Script.afterCommit S).map (·.bind g) := by
  rcases S with _ | (_ | _ | _ | _ | _ | _) <;> first | rfl | simp [retOf] at h

theorem afterQuery_map {S : Option (Script β)} (h : retOf S = none) (g : β → Script δ)
    (rows : List (List K)) :
    Script.afterQuery rows (S.map (·.bind g)) = (Script.afterQuery rows S).map (·.bind g) := by
  rcases S with _ | (_ | _ | _ | _ | _ | _) <;> first | rfl | simp [retOf] at h

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)
variable (fuel : ℕ) {α γ : Type}

/-- **The run of a bound program beside a bound script is its first phase's run, then the
rest**, for every program, script node, state and monad. -/
theorem runFromState_bind (k : α → VerifierProgram γ) (g : β → Script δ) :
    ∀ (P : VerifierProgram α) (S : Option (Script β)) (σ : PState),
      runFromState F fuel (P.bind k) (S.map (·.bind g)) σ =
        phaseRun F fuel P S σ >>= seqPhase F fuel k g := by
  intro P
  induction P with
  | ret a => intro S σ; simp [VerifierProgram.bind, phaseRun, seqPhase]
  | fail => intro S σ; simp [VerifierProgram.bind, phaseRun, seqPhase, runFromState_fail]
  | read k' ih =>
    intro S σ
    rcases hS : retOf S with _ | b
    · simp only [VerifierProgram.bind, phaseRun, hS, bind_assoc, runFromState_read,
        msgOf_map hS, afterSend_map hS]
      congr 1; funext σ'; exact ih _ _ _
    · obtain rfl := retOf_eq_some hS
      simp only [phaseRun, retOf, pure_bind, seqPhase]
      rfl
  | sample k' ih =>
    intro S σ
    rcases hS : retOf S with _ | b
    · simp only [VerifierProgram.bind, phaseRun, hS, bind_assoc, runFromState_sample,
        afterSample_map hS]
      congr 1; funext r; exact ih _ _ _
    · obtain rfl := retOf_eq_some hS
      simp only [phaseRun, retOf, pure_bind, seqPhase]
      rfl
  | grind bits k' ih =>
    intro S σ
    rcases hS : retOf S with _ | b
    · simp only [VerifierProgram.bind, phaseRun, hS, bind_assoc, runFromState_grind,
        outsideKOf_map hS, afterGrind_map hS]
      congr 1; funext o
      rcases o with _ | r
      · simp [seqPhase]
      · exact ih _ _
    · obtain rfl := retOf_eq_some hS
      simp only [phaseRun, retOf, pure_bind, seqPhase]
      rfl
  | commit ht w k' ih =>
    intro S σ
    rcases hS : retOf S with _ | b
    · simp only [VerifierProgram.bind, phaseRun, hS, bind_assoc, runFromState_commit,
        wordOf_map hS, afterCommit_map hS]
      congr 1; funext σ'; exact ih _ _
    · obtain rfl := retOf_eq_some hS
      simp only [phaseRun, retOf, pure_bind, seqPhase]
      rfl
  | query i ps k' ih =>
    intro S σ
    rcases hS : retOf S with _ | b
    · simp only [VerifierProgram.bind, phaseRun, hS, runFromState_query]
      rcases openAt i ps σ with _ | r
      · simp [seqPhase]
      · simp only [afterQuery_map hS]
        exact ih _ _ _
    · obtain rfl := retOf_eq_some hS
      simp only [phaseRun, retOf, pure_bind, seqPhase]
      rfl

/-- **A phase that ends with its script** hands the rest the verifier's value, the script's value
and its last state. -/
theorem runFromState_step {P : VerifierProgram α} {S : Script β} {σ σ' : PState} {a : α} {b : β}
    (h : phaseRun F fuel P (some S) σ = pure (some (.done a (some (.ret b)) σ')))
    (k : α → VerifierProgram γ) (g : β → Script δ) :
    runFromState F fuel (P.bind k) (some (S.bind g)) σ =
      runFromState F fuel (k a) (some (g b)) σ' := by
  have hb := runFromState_bind F fuel k g P (some S) σ
  rw [h, pure_bind] at hb
  exact hb

end Compose

/-! ## The honest script, phase by phase -/

section Honest

theorem vbind_assoc {α β γ : Type} (P : VerifierProgram α) (k : α → VerifierProgram β)
    (r : β → VerifierProgram γ) : (P.bind k).bind r = P.bind fun a ↦ (k a).bind r := by
  induction P with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [VerifierProgram.bind, ih]
  | sample k ih => simp only [VerifierProgram.bind, ih]
  | grind b k ih => simp only [VerifierProgram.bind, ih]
  | commit h w k ih => simp only [VerifierProgram.bind, ih]
  | query i ps k ih => simp only [VerifierProgram.bind, ih]

theorem sbind_ret {β : Type} (S : Script β) : S.bind Script.ret = S := by
  induction S with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind o k ih => simp only [Script.bind, ih]
  | commit w k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)
variable (fuel : ℕ) {α β γ δ ε : Type}

/-- A phase that ends with its script, inside a program that continues with `r` afterwards. -/
theorem runFromState_step' {P : VerifierProgram α} {S : Script β} {σ σ' : PState} {a : α} {b : β}
    (h : phaseRun F fuel P (some S) σ = pure (some (.done a (some (.ret b)) σ')))
    (k : α → VerifierProgram γ) (r : γ → VerifierProgram ε) (g : β → Script δ) :
    runFromState F fuel ((P >>= k) >>= r) (some (S.bind g)) σ =
      runFromState F fuel (k a >>= r) (some (g b)) σ' := by
  show runFromState F fuel ((P.bind k).bind r) _ σ = runFromState F fuel ((k a).bind r) _ σ'
  rw [vbind_assoc]
  exact runFromState_step F fuel h _ g

/-- The last phase, its script the rest of the honest script. -/
theorem runFromState_last {P : VerifierProgram α} {S : Script β} {σ σ' : PState} {a : α} {b : β}
    (h : phaseRun F fuel P (some S) σ = pure (some (.done a (some (.ret b)) σ')))
    (r : α → VerifierProgram γ) :
    runFromState F fuel (P >>= r) (some S) σ = runFromState F fuel (r a) (some (.ret b)) σ' := by
  have hs := runFromState_step F fuel h r Script.ret
  rw [sbind_ret] at hs
  exact hs

/-- The stacked opening's claims as the verifier forms them (`verifyExecution`): the ring-switched
claim, every column claim with a placement, then the commitment's out-of-domain claim. -/
def verifierOpeningClaims (layout : Layout) (bus : BusResult) (evaluations : List (List E × List E))
    (publicClaims outputs : List ColumnClaim) (ood : StackClaim) (ring : E × (List E → E)) :
    List StackClaim :=
  ringSwitchClaim layout ring.1 ring.2 ::
    (bus.claims ++ tableColumnClaims evaluations ++ publicClaims ++ outputs).filterMap
      (·.onStack layout) ++ [ood]

/-- The stacked opening's claims as the honest script forms them (`honestScript`). -/
def scriptOpeningClaims (layout : Layout) (bus : BusResult) (evaluations : List (List E × List E))
    (publicClaims : List ColumnClaim) (keccak : List ColumnClaim × List E × List E)
    (ood : List E × E) (r : RingOut) : List ClaimDesc :=
  r.claim layout ::
    ((bus.claims ++ tableColumnClaims evaluations ++ publicClaims).filter
      (fun c ↦ c.column ∉ keccakOutputColumns) ++ keccak.1).map (ClaimDesc.column layout) ++
    [.ood ood.1 ood.2]

/-- **The transcript bridge.** The honest prover's proof (`runScript` of `honestScript`) is the
last state's, when each of its nine phases, run beside its script (`phaseRun`), ends together
with it: from the seed's state, the announcement (the layout `L` and the rate `r` read), the stack's
commitment, its out-of-domain sample, the bus, the table sumcheck, the public input, the Keccak
phase, ring switching and the stacked opening, each the verifier's phase at the values the
verifier holds beside the script's phase at the values the script holds. -/
theorem runScript_honest {bytecode : List K} {publicInput : Digest} {W : Witness} {ρ : ℕ}
    {seed : KeccakState} {L : Layout} {r : ℕ} {ood : StackClaim} {oodS : List E × E}
    {bus bus' : BusResult} {ev ev' : List (List E × List E)} {pub pub' : List ColumnClaim}
    {kc : List ColumnClaim × List E × List E} {kOut : List ColumnClaim} {kPoint kSlices : List E}
    {ringV : E × (List E → E)} {ringS : RingOut}
    {σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ σ₇ σ₈ σ₉ : PState}
    (h₁ : phaseRun F fuel (readAnnouncedSizes bytecode) (some (Script.sendList (W.announce ρ)))
      (PState.init seed) = pure (some (.done (L, r) (some (.ret ())) σ₁)))
    (h₂ : phaseRun F fuel (commitStack L.stackLog r)
      (some (Script.commitS (stackWordFast W.layout.stackLog ρ W.stack))) σ₁ =
        pure (some (.done () (some (.ret ())) σ₂)))
    (h₃ : phaseRun F fuel (readOod L.stackLog) (some (oodFast W.layout.stackLog W.stack)) σ₂ =
      pure (some (.done ood (some (.ret oodS)) σ₃)))
    (h₄ : phaseRun F fuel (verifyBusBalance computedBytecodeValue L)
      (some (Script.alongside (verifyBusBalance computedBytecodeValue W.layout)
        (busFast W.layout W.cols))) σ₃ = pure (some (.done bus' (some (.ret bus)) σ₄)))
    (h₅ : phaseRun F fuel (tablePhase L bus')
      (some (Script.alongside (tablePhase W.layout bus)
        (tableFast W.cols W.layout.tableLogHeights bus))) σ₄ =
          pure (some (.done ev' (some (.ret ev)) σ₅)))
    (h₆ : phaseRun F fuel (publicInputPhase L publicInput)
      (some (Script.alongside (publicInputPhase W.layout publicInput) Script.sampleE)) σ₅ =
        pure (some (.done pub' (some (.ret pub)) σ₆)))
    (h₇ : phaseRun F fuel (keccakPhase L ev')
      (some (Script.alongside (keccakPhase W.layout ev) (KeccakGkr.keccakPhaseProve
        (W.layout.tableLogHeights.getD opKeccak 0) W.cols ev))) σ₆ =
          pure (some (.done (kOut, kPoint, kSlices) (some (.ret kc)) σ₇)))
    (h₈ : phaseRun F fuel (ringSwitch kPoint kSlices) (some (ringFast kc.2.1 kc.2.2)) σ₇ =
      pure (some (.done ringV (some (.ret ringS)) σ₈)))
    (h₉ : phaseRun F fuel
      (verifyStackedOpening L.stackLog r (verifierOpeningClaims L bus' ev' pub' kOut ood ringV))
      (some (openingFast W.layout.stackLog ρ W.stack
        (scriptOpeningClaims W.layout bus ev pub kc oodS ringS))) σ₈ =
          pure (some (.done () (some (.ret ())) σ₉))) :
    runScript F (leanVmVerifierProgram bytecode publicInput) (honestScript W ρ publicInput) seed
      fuel = pure (some σ₉.proof) := by
  rw [runScript_eq_runFromState]
  unfold leanVmVerifierProgram verifyExecution honestScript
  refine (runFromState_step' F fuel h₁ _ _ _).trans ?_
  refine (runFromState_step' F fuel h₂ _ _ _).trans ?_
  refine (runFromState_step' F fuel h₃ _ _ _).trans ?_
  refine (runFromState_step' F fuel h₄ _ _ _).trans ?_
  refine (runFromState_step' F fuel h₅ _ _ _).trans ?_
  refine (runFromState_step' F fuel h₆ _ _ _).trans ?_
  refine (runFromState_step' F fuel h₇ _ _ _).trans ?_
  refine (runFromState_step' F fuel h₈ _ _ _).trans ?_
  refine (runFromState_last F fuel h₉ _).trans ?_
  exact runFromState_ret F fuel _ _ _

/-- The honest prover over a permutation in `Id`, at a witness and a valid rate, is the honest
script's run from the seed. -/
theorem prove_eq_runScript (F : KeccakState → Id KeccakState) {prog : LeanIsaProgram}
    {input : PublicInput} {t : Execution prog} {ρ fuel : ℕ} {W : Witness}
    (hW : witness? prog input t = some W) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    Id.run (prove F prog input t ρ fuel) =
      Id.run (runScript F (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (honestScript W ρ (publicInputDigest input))
        (Id.run (spongeSeedWith F (bytecodeWords prog) (publicInputDigest input))) fuel) := by
  unfold prove
  rw [hW]
  simp only [hρ, and_self, ↓reduceIte]
  rfl

end Honest

end LeanVM.FvEntry.Phases

end
