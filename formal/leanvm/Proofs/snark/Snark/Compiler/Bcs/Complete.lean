/-
  Snark.Compiler.Bcs.Complete

  Completeness of the Fiat-Shamir transform (`BcsComplete`, `Theory/Snark/Compiler/Bcs.lean`):
  for every IOP whose verifier's first move is neither an acceptance nor a challenge, every script
  that always wins, compiled, is rejected with probability at most
  `fsCompletenessError height n bits fuel`; and its core, for every strategy that always wins.
-/

module

public import Snark.Rom.Honest
public import Snark.Compiler.Bcs.Calls
public import Snark.Rpm.Transfer
public import Snark.Sponge.ExperimentBridge
public import Snark.Sponge.WithHashBridge
public import Snark.Prover.Refine
public import Theory.Snark.Compiler.Bcs

/-!
# Completeness of the transform

Fix an argument `A`, a statement `x` whose program `P = A.program x` moves first neither by
`.ret true` nor by `.sample` and has the resources `(height, n, bits)` (`Resources`), and a script
`H` that always wins `P`'s interactive run (`VerifierProgram.AlwaysAccepts`). With
`σ = A.seeding.toSeed x` and `S` the replay of `H`
(`Strategy.ofScript`):

* **The two calls** (`Argument.completenessExperiment_eq`): over `π`, the seed is `σ`'s, the
  compiled script is the specification's honest prover of `S` (`runScript_eq_proveM`,
  `Argument.prover_queryPermutation`) and the verifier `verifierComp σ P`
  (`Argument.verifier_queryPermutation`), so the experiment is the one with Keccak-256 and
  Keccak-f[1600] two calls answered by the model.
* **No proof is a rejection** (`noProof_evalDistEq`): such a program rejects the empty proof once
  it has its seed (`verifierComp_empty`; its read, proof of work or commitment finds no word, its
  opening no commitment), so in distribution the experiment runs the verifier on the empty proof
  where the prover makes none, that is on `Rom.honestComp σ P S`'s proof (`honestComp_eq_getD`).
* **The random-oracle model** (`Rom.romComplete`): `S` wins every interactive run with well-shaped
  words (`wins_of_alwaysAccepts`), so the rejection probability with two random functions is at
  most `fsCompletenessCalls height n fuel · (1 - 2^-bits (1 - 2^-64))^fuel`.
* **The transfer** (`RpmVcv.rpm_le_of_rom`): the honest prover and the verifier follow the duplex
  discipline (`duplexVm_honestComp`, `duplexVm_verifierComp`: the seed's permutation input is zero
  past the IV and the digest) and make at most `fsCompletenessCalls height n fuel · 2^30`
  permutation calls (`isWeightBound_honestVerifier`): every query is a permutation or a hash of a
  preimage of at most `2^37 + 9` bytes (`Seeding.Valid`) or of a commitment's row of at most `128`
  words (`widthsLE_of_after`), at most `2^30` blocks.
-/

@[expose] public section

namespace Snark

open Common.Parameters Common Common.Transcript Iop Common.Parameters
open Common.KeccakHash
open Iop.Prover (wins_of_alwaysAccepts)
open Iop.Prover (Script)
open OracleComp OracleSpec
open Common (queryPermutation)
open scoped ENNReal

/-! ## The two calls -/

namespace Argument

variable (A : Argument)

/-- **The compiled script over `π`** is the specification's honest prover of its replay, with the
two calls answered over `π`. -/
theorem prover_queryPermutation (script : Script Unit) (x : A.Statement) (fuel : ℕ) :
    A.prover queryPermutation script x fuel =
      simulateQ Snark.keccakCallsOverQueryPermutation
        (Rom.honestComp? (A.seeding.toSeed x) (A.program x) (Strategy.ofScript script 0) fuel) := by
  simp only [Rom.honestComp?, simulateQ_bind, Rom.simulateQ_seedRun, simulateQ_proveM,
    Argument.prover, Seeding.seedWith_eq, Snark.Prover.runScript_eq_withHash,
    Snark.Prover.runScript_eq_proveM]
  rfl

/-- **The completeness experiment is the one with the two calls**: the specification's honest
prover of the script's replay, then the random-oracle theorem's verifier, both with Keccak-256
and Keccak-f[1600] answered by the model. -/
theorem completenessExperiment_eq (script : Script Unit) (x : A.Statement) (fuel : ℕ) :
    A.completenessExperimentVcv script x fuel =
      (simulateQ keccakCallsOverRandomPermutation (do
        match ← Rom.honestComp? (A.seeding.toSeed x) (A.program x) (Strategy.ofScript script 0)
            fuel with
        | none => pure false
        | some proof => Rom.verifierComp (A.seeding.toSeed x) (A.program x) proof)).run' [] := by
  simp only [Argument.completenessExperimentVcv, Common.runWithRandomPermutation,
    prover_queryPermutation, verifier_queryPermutation]
  rw [← Snark.simulateQ_lazy_keccakCallsOverQueryPermutation, simulateQ_bind, simulateQ_bind]
  simp only [simulateQ_bind]
  congr 2
  funext r
  cases r <;> simp only [simulateQ_pure]

end Argument

/-! ## No proof is a rejection -/

section Empty

variable {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest256)
  (F : KeccakState → m KeccakState)

/-- The empty proof holds no scalar. -/
theorem takeScalar_nil : takeScalar ([] : Bytes) = none := rfl

/-- **No program moving first by neither `.ret true` nor `.sample` accepts the empty proof**: it
rejects, with no call. -/
theorem runProof_empty {P : VerifierProgram Bool}
    (hP : P ≠ .ret true ∧ ∀ k, P ≠ .sample k) (sd : KeccakState) :
    runProofWithHash H F P sd [] = pure false := by
  cases P with
  | ret a =>
    cases a
    · simp only [runProofWithHash, runWithHash, pure_bind]
    · exact absurd rfl hP.1
  | fail => simp only [runProofWithHash, runWithHash, pure_bind]
  | read k => simp only [runProofWithHash, runWithHash, takeScalar_nil, pure_bind]
  | sample k => exact absurd rfl (hP.2 k)
  | grind b k => simp only [runProofWithHash, runWithHash, takeScalar_nil, pure_bind]
  | commit ht w r k => simp only [runProofWithHash, runWithHash, takeScalar_nil, pure_bind]
  | query i ps k => simp only [runProofWithHash, runWithHash, List.getElem?_nil, pure_bind]

end Empty

/-- **The verifier of a program moving first by neither `.ret true` nor `.sample` rejects the empty
proof**, once it has its seed. -/
theorem verifierComp_empty (σ : Rom.Seed) {P : VerifierProgram Bool}
    (hP : P ≠ .ret true ∧ ∀ k, P ≠ .sample k) :
    Rom.verifierComp σ P [] =
      σ.run callKeccak256 callKeccakF1600 >>= fun _ ↦ pure false := by
  simp only [Rom.verifierComp, Rom.verify, runProof_empty _ _ hP]

/-- **No proof is a rejection**: where the verifier `V` rejects the empty proof after some calls
`Y`, the experiment that fails when the prover `X` makes no proof is, in distribution, the one
that runs `V` on the empty proof instead, against any stateful implementation of the calls. -/
theorem noProof_evalDistEq {σ α : Type} (impl : QueryImpl KeccakCalls (StateT σ ProbComp))
    (X : OracleComp KeccakCalls (Option Proof)) (V : Proof → OracleComp KeccakCalls Bool)
    (Y : OracleComp KeccakCalls α) (hV : V [] = Y >>= fun _ ↦ pure false) (s : σ) :
    (simulateQ impl (do
      match ← X with
      | none => pure false
      | some proof => V proof)).run' s =ᵈ
      (simulateQ impl ((·.getD []) <$> X >>= V)).run' s := by
  rw [bind_map_left]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine EvalDistEq.bind_right _ fun ⟨r, s'⟩ ↦ ?_
  cases r with
  | none =>
    simp only [Option.getD_none, hV, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, map_bind, map_pure]
    refine EvalDistEq.of_evalDist_eq ?_
    rw [OracleComp.evalDist_bind_const]
  | some p => exact EvalDistEq.rfl

/-! ## The duplex discipline -/

/-- **The specification's honest prover of any strategy follows the duplex discipline.** -/
theorem duplexVm_honestComp {X : Type} (σ : Seeding X) (x : X) (P : VerifierProgram Bool)
    (S : Strategy) (fuel : ℕ) : RpmVcv.DuplexVm (Rom.honestComp (σ.toSeed x) P S fuel) [] := by
  rw [RpmVcv.duplexVm_iff_duplexP]
  simp only [Rom.honestComp, proveM]
  exact (duplexP_seedRun_toSeed σ x []).bind fun seed h' hs ↦
    (RpmVcv.duplexP_proveFromM _ _ _ _ _ _ _ hs).bind fun _ _ _ ↦ trivial

/-! ## The permutation calls -/

/-- **The specification's honest prover of a strategy committing well-shaped words, then the
verifier, make at most `fsCompletenessCalls height n fuel · 2^30` permutation calls**, for a
program of cost `n` whose commitments are at most `128` words wide. -/
theorem isWeightBound_honestVerifier {X : Type} {σ : Seeding X} (hσ : σ.Valid) (x : X)
    {P : VerifierProgram Bool}
    {height n : ℕ} (hP : P.CostLE height n) (hW : RpmVcv.WidthsLE RpmVcv.maxWidth P) (S : Strategy)
    (hs : ∀ chal, shapedI P S chal) (fuel : ℕ) :
    Common.QueryCostAtMost (Rom.honestComp (σ.toSeed x) P S fuel >>= Rom.verifierComp (σ.toSeed x) P)
      RpmVcv.hashBlocks (fsCompletenessCalls height n fuel * 2 ^ 30) := by
  have hN : IsTotalQueryBound (Rom.honestComp (σ.toSeed x) P S fuel >>=
      Rom.verifierComp (σ.toSeed x) P) (fsCompletenessCalls height n fuel) := by
    refine (isTotalQueryBound_bind (Rom.isTotalQueryBound_honestComp hP S fuel) fun proof ↦
      isTotalQueryBound_verifierComp hP _ proof).mono ?_
    simp only [Seeding.toSeed, List.length_cons, List.length_nil, fsCompletenessCalls,
      fsVerifierCalls, proverFactor]
    omega
  refine RpmVcv.isWeightBound_of_isTotalQueryBound RpmVcv.hashBlocks (2 ^ 30) hN
    ((allQueriesSatisfy_bind ?_ fun proof ↦ ?_).mono fun _ h ↦ RpmVcv.hashBlocks_le_of_short h)
  · unfold Rom.honestComp
    exact allQueriesSatisfy_bind (allQ_seedRun_toSeed hσ x) fun seed ↦
      allQueriesSatisfy_bind (RpmVcv.allQ_proveM _ _ seed fuel hW hs) fun _ ↦ RpmVcv.allQ_pure _
  · exact allQueriesSatisfy_bind (allQ_seedRun_toSeed hσ x) fun seed ↦
      RpmVcv.allQ_runProof _ seed proof hW hP

/-! ## The theorems -/

/-- **Completeness for a strategy that always wins**: for a valid seeding and a program of
resources `(height, n, bits)`, `bits ≤ 64`, the specification's honest prover of a strategy that
wins every interactive run with well-shaped words, then the verifier, at a fuel of at most `2^64`
nonces, rejects with probability at most `fsCompletenessError height n bits fuel`. -/
theorem complete_of_wins {X : Type} {σ : Seeding X} (hσ : σ.Valid) (x : X)
    {P : VerifierProgram Bool} {height n bits : ℕ} (hb : bits ≤ 64)
    (hres : Resources P height n bits) (S : Strategy)
    (hS : ∀ chal, runI P S chal = some true ∧ shapedI P S chal) {fuel : ℕ}
    (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let v ← (simulateQ keccakCallsOverRandomPermutation
        (Rom.honestComp (σ.toSeed x) P S fuel >>= Rom.verifierComp (σ.toSeed x) P)).run' []}[
        v = false] ≤
      fsCompletenessError height n bits fuel := by
  have hW : RpmVcv.WidthsLE RpmVcv.maxWidth P := widthsLE_of_after hres.widths
  have hQ : ((σ.toSeed x).hs.length + 1 + n * proverFactor height fuel +
      ((σ.toSeed x).hs.length + 1 + n / 4) : ℕ) = fsCompletenessCalls height n fuel := by
    simp only [Seeding.toSeed, List.length_cons, List.length_nil, fsCompletenessCalls,
      fsVerifierCalls, proverFactor]
  have hrom := Rom.romComplete P S (σ.toSeed x) hb hfuel hres.grindThenSample
    (fun h b k hg _ ↦ hres.grindBits h b k hg) (fun chal ↦ (hS chal).1) (fun chal ↦ (hS chal).2)
    hres.cost
  rw [hQ] at hrom
  exact RpmVcv.rpm_le_of_rom _ _ ((duplexVm_honestComp σ x P S fuel).bind fun proof ↦
    duplexVm_verifierComp σ x P proof)
    (isWeightBound_honestVerifier hσ x hres.cost hW S (fun chal ↦ (hS chal).2) fuel) hrom

/-- **The BCS transformation keeps completeness** (`BcsComplete`): the compiled script is the
specification's honest prover of its replay (`Argument.completenessExperiment_eq`), no proof is a
rejection (`noProof_evalDistEq`), and the replay wins every run (`wins_of_alwaysAccepts`,
`complete_of_wins`). -/
theorem bcsComplete_holds : BcsComplete := by
  intro X W I σ height n bits hb hσ x hfirst hres script hacc fuel hfuel
  rw [(I.argument σ).completenessExperiment_eq]
  refine le_of_eq_of_le ((noProof_evalDistEq keccakCallsOverRandomPermutation _ _ _
    (verifierComp_empty _ hfirst) []).prEvent_eq (· = false)) ?_
  rw [← Snark.Rom.honestComp_eq_getD]
  exact complete_of_wins hσ x hb hres _ (wins_of_alwaysAccepts hacc) hfuel

end Snark

end
