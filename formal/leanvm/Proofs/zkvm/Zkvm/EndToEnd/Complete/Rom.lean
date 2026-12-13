/-
  Zkvm.EndToEnd.Complete.Rom

  Completeness of the leanVM verifier in the random-oracle model: the honest prover of a valid
  execution within the budget, run against the random oracles, makes the verifier reject with
  probability at most `completenessError fuel`, below `2^-257` at a fuel of `2^35` nonces per
  proof of work.
-/

module

public import Snark.Rom.Honest
public import Zkvm.EndToEnd.Complete.Small
import Zkvm.EndToEnd.Complete.Theorem
public import Zkvm.EndToEnd.Errors
public import Zkvm.EndToEnd.Sound.Moves
public import Snark.Rom.Complete
public import Zkvm.Verifier.Cost
public import Zkvm.FiatShamir.WithHash
import Zkvm.Piop.LeanIsa.Complete

/-!
# Completeness against the random oracle

`honestComp prog input t ρ fuel` is the honest prover of `honestProofOf` as an oracle
computation: the same classically chosen witness of `t`, proved by `Rom.honestComp` with every
hash a query to the random oracle for Keccak-256 and every permutation one to the random oracle
for Keccak-f[1600]. The transform's completeness (`Snark.complete_of_wins`, the random-oracle
theorem `Rom.romComplete` its first step) bounds the rejection of its proof by

  `completenessError fuel = Q · (1 - 2^-27 (1 - 2^-64))^fuel`,

`Q = (1 + 1) + 55097 · (2^29 + 2·fuel + 2) + 13776` the queries of the prover and the verifier
together (`completenessQueries`): the seed's hash and permutation, `leanVmCost = 55097`
moves of the program each costing the prover at most `proverFactor costHeight fuel =
2^29 + 2·fuel + 2` queries, and the verifier's `leanVmQueryBound = 13776`
(`LeanVM.Prover.honestComp_complete`). Every proof of work the honest prover meets has at most `27` bits, the
bus's at the widest (`busGrindLE_twentySeven`), WHIR's at most `17`, and the Keccak GKR's before
`s` also asks its challenge to lie outside `K` (`grindSample`), which a nonce's does with probability
`1 - 2^-64`. At `fuel = 2^35`, the error is below `2^-257` (`completenessError_two_pow_35_le`):
`Q ≤ 2^52`, and such a proof of work fails with probability
`(1 - 2^-27 (1 - 2^-64))^(2^35) ≤ (1 - 2^-28)^(2^36) < 2^-320`.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open Common

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Arithmetization
  LeanVM.Protocol.Compile Iop Snark Common.Parameters
open Snark.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front Common.KeccakHash
open OracleComp OracleSpec
open Air.Flat (EnsembleWitness)
open scoped ENNReal

@[expose] public section

open Classical in
/-- **The honest prover against the random oracle**: the honest prover of `honestProofOf`, with
every hash a query to the random oracle; the empty proof when the execution has no witness at
admissible sizes or a proof-of-work search finds no nonce below `fuel`. -/
noncomputable def honestComp (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog)
    (ρ fuel : ℕ) : OracleComp KeccakCalls Proof :=
  if h : ∃ w s, HonestFor prog input t ρ w s then
    Rom.honestComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (leanVmProver prog h.choose_spec.choose ρ (stackOf prog h.choose_spec.choose h.choose)) fuel
  else pure []

/-- The queries of the honest prover and the verifier together, at a fuel of `fuel`: the seed's
hash and permutation, the program's moves at the prover's factor, and the verifier's bound. -/
def completenessQueries (fuel : ℕ) : ℕ :=
  1 + 1 + leanVmCost * proverFactor costHeight fuel + leanVmQueryBound

/-- **The completeness error** at a fuel of `fuel` nonces per proof of work: every query may
complete a proof of work of at most `27` bits whose nonces all failed. -/
noncomputable def completenessError (fuel : ℕ) : ℝ≥0∞ :=
  (completenessQueries fuel : ℝ≥0∞) * missK 27 ^ fuel

/-- **Every layout the verifier builds for the program's bytecode within the stack's cap has its
bus grind at most `27` bits**: the push tree is no deeper than the stack (`busDepth_le_leanIsaμ`),
which has at most `30` variables. -/
theorem busGrindLE_twentySeven {prog : LeanIsaProgram} {logMemory : ℕ} {rows : List ℕ}
    {layout : Verifier.Layout} (h : buildLayout (bytecodeWords prog) logMemory rows = some layout)
    (hmax : layout.stackLog ≤ Whir.maxLogStack) : Sound.BusGrindLE 27 layout := by
  intro _
  have hc : rows.length = 6 ∧ 1 ≤ logMemory := by
    unfold buildLayout minLogMem maxLogMem at h
    split at h
    · cases h
    · split_ifs at h with hc
      exact ⟨hc.2.2.2.2.2.trans rfl, hc.2.1⟩
  obtain ⟨s, hs1, hs2⟩ : ∃ s : Sizes, s.logMem = logMemory ∧ tableRows s = rows := by
    refine ⟨⟨logMemory, by omega, fun j ↦ rows.getD j 0⟩, rfl, ?_⟩
    apply List.ext_getElem (by simp [tableRows, hc.1])
    intro i h1 h2
    simp only [tableRows, List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2
  have hb := buildLayout_eq prog s
  rw [hs1, hs2, h] at hb
  split_ifs at hb
  · simp only [Option.some.injEq] at hb
    subst hb
    rw [busLayout_depth_verifier]
    rw [stackLog_verifierLayout] at hmax
    have hD := (busDepth_le_leanIsaμ prog s).trans hmax
    simp only [Whir.maxLogStack] at hD
    exact Pcs.Whir.Sound.grindingBits_le_of (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **Every proof of work of the leanVM verifier, on the program's bytecode, has at most `27`
bits.** -/
theorem moves_leanVm_twentySeven (prog : LeanIsaProgram) (publicInput : Digest256) :
    Pcs.Whir.Sound.Moves (· ≤ 27) True (fun _ ↦ True) (fun _ ↦ False)
      (leanVmVerifierProgram (bytecodeWords prog) publicInput) :=
  Sound.moves_leanVmProgram_le (by decide) _ _ fun _ _ _ ↦ busGrindLE_twentySeven

/-- **The specification's honest strategy at an honest witness wins** every interactive run of the
verifier program, committing well-shaped words (`runI_leanVmProgram`). -/
theorem wins_of_honestFor {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {ρ : ℕ} {w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize)} {s : Sizes}
    (hw : HonestFor prog input t ρ w s) (chal : List Ev → E) :
    runI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (leanVmProver prog s ρ (stackOf prog s w)) chal = some true ∧
      shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (leanVmProver prog s ρ (stackOf prog s w)) chal := by
  -- Destructuring `hw` or elaborating against the goal would unfold the strategy's run.
  unfold HonestFor at hw
  with_reducible
    exact runI_leanVmProgram (input := input) hw.2.2.2.1 hw.1
      (m3Honest_stackOf hw.2.1 hw.2.2.1) (zeroPastBlocks_stackOf w) chal

/-- `(1 - 2^-27 (1 - 2^-64))^(2^35) ≤ 2^-320`: `missK 27 ≤ (1 - 2^-28)^2` and
`(1 - 2^-28)^(2^36) ≤ 2^-320`. -/
theorem missK_pow_le : missK 27 ^ (2 ^ 35) ≤ (2 : ℝ≥0∞)⁻¹ ^ 320 := by
  have h := missProb_pow_four_le 28 64
  rw [show 2 ^ 28 * 4 * 64 = 2 * 2 ^ 35 by norm_num, pow_mul (missProb 28) 2 (2 ^ 35)] at h
  exact (pow_le_pow_left₀ bot_le missK_le_sq _).trans h

/-- **The numbers**: at a fuel of `2^35` nonces per proof of work, the completeness error is
below `2^-257`: at most `2^52` queries, each missing a proof of work of at most `27` bits with
probability `(1 - 2^-27 (1 - 2^-64))^(2^35) ≤ (1 - 2^-28)^(2^36) ≤ 2^-320` (`missK_le_sq`,
`missProb_pow_four_le`). -/
theorem completenessError_two_pow_35_le :
    LeanVM.completenessError (2 ^ 35) ≤ (2 : ℝ≥0∞)⁻¹ ^ 257 := by
  have hQ : LeanVM.completenessQueries (2 ^ 35) ≤ 2 ^ 52 := by
    norm_num [LeanVM.completenessQueries]
  have hmiss : (1 - (2 : ℝ≥0∞)⁻¹ ^ 27 * (1 - (2 : ℝ≥0∞)⁻¹ ^ 64)) ^ (2 ^ 35) ≤
      (2 : ℝ≥0∞)⁻¹ ^ (52 + 268) :=
    missK_pow_le
  unfold LeanVM.completenessError
  calc (LeanVM.completenessQueries (2 ^ 35) : ℝ≥0∞) *
        (1 - (2 : ℝ≥0∞)⁻¹ ^ 27 * (1 - (2 : ℝ≥0∞)⁻¹ ^ 64)) ^ 2 ^ 35
      ≤ (2 : ℝ≥0∞) ^ 52 * (2 : ℝ≥0∞)⁻¹ ^ (52 + 268) := by
        gcongr
        exact_mod_cast hQ
    _ = (2 : ℝ≥0∞)⁻¹ ^ 268 := by
        rw [pow_add, ← mul_assoc, ← mul_pow,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 257 :=
        pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (by norm_num)

end
end LeanVM.Protocol.EndToEnd.Complete
