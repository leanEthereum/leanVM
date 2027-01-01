/-
  LeanVM.Protocol.Errors

  The exact errors of leanVM's knowledge soundness and completeness, which the proofs establish
  and the end statements (`Security/LeanVmSoundness.lean`) bound in bits.
-/

module

public import Mathlib.Basic.ENNReal.Basic

/-!
# The errors the proofs establish

With Keccak-256 and Keccak-f[1600] two independent random functions, the proofs bound knowledge
soundness by `soundnessErrorAS Q` (`LeanVM.Protocol.LeanVMSoundAS`) and completeness by
`completenessError fuel`; building both functions from one random permutation costs `rpmError q`
more, `q` the experiment's permutation calls (at most `verifierPermCalls` for the verifier,
`completenessPermCalls fuel` for the honest prover and the verifier). The end statements bound the
sums: `LeanVM.soundnessRpmAS_le_statement` (`LeanVM.Protocol.LeanVMSoundAS`),
`LeanVM.RpmVcv.completenessErrors_le`.
-/

namespace LeanVM

open scoped ENNReal

@[expose] public section

/-- The cost of the verifier's program, at most, on every statement and proof, in quarters of a
query: `LeanVM.Protocol.Verifier.leanVmCost`, evaluated (`leanVmCost_eq`). -/
def verifierCost : ℕ := 55191

/-- The verifier's oracle queries, at most, on every statement and proof, to Keccak-256 and Keccak-f
together: the IV's hash, the seed's permutation, and the program's cost (the sponge's permutations,
one per challenge and one per four absorbed scalars, and every Merkle hash of the openings), the
bound the proof establishes over every admissible shape (`leanVmQueryBound_eq`). The bound is not
tight: it charges every WHIR opening at the largest commitment height, and bounds the bus depth, the
table heights and the Keccak reduction's point by the window of the announced sizes. -/
def verifierQueries : ℕ := 2 + verifierCost / 4

theorem verifierQueries_le : verifierQueries ≤ 2 ^ 14 - 3 := by decide

/-- The permutation calls of the verifier, at most, on every statement and proof: its
`verifierQueries` queries, each a permutation or a Keccak-256 hash of at most
`2^37 + 9` bytes (the IV's preimage: the `9`-byte version tag, then the bytecode, `16` words of `8`
bytes per instruction, at most `2^30` instructions), which is at most `⌊(2^37 + 9) / 136⌋ + 1 ≤
2^30` blocks, one permutation each. -/
def verifierPermCalls : ℕ := verifierQueries * 2 ^ 30

/-- The cost of building Keccak-256 and Keccak-f[1600] from one random permutation rather than
taking them independent random functions, for an experiment of `q` permutation calls:
`q² / 2^508` (`Common.keccak256_transfer2`). -/
noncomputable def rpmError (q : ℕ) : ℝ≥0∞ := (q ^ 2 : ℝ≥0∞) / 2 ^ 508

/-! ## Completeness -/

/-- The oracle queries of the honest prover and the verifier together, at most, at a fuel of `fuel`
nonces per proof of work: the seed's hash and permutation, then per quarter of the program's cost
(`verifierCost`) one tree of at most `2^31` hashes or one search of `fuel` nonces at two
queries each (`proverFactor`), and the verifier's `verifierQueries`. -/
def completenessQueries (fuel : ℕ) : ℕ :=
  2 + verifierQueries + verifierCost * (2 ^ 31 + 2 * fuel + 2)

/-- **The completeness error** at a fuel of `fuel` nonces per proof of work, with two independent
random functions: each of the queries of the honest prover and the verifier may complete a proof
of work whose nonces all failed, a nonce failing a proof of work of at most `17` bits (WHIR's
query grind, the only one) with probability at most `1 - 2^-17`. -/
noncomputable def completenessError (fuel : ℕ) : ℝ≥0∞ :=
  completenessQueries fuel * (1 - (2 : ℝ≥0∞)⁻¹ ^ 17) ^ fuel

/-- The permutation calls of the honest prover and the verifier together, at most: the
`completenessQueries fuel` queries of `completenessError`, each at most `2^30` blocks. -/
def completenessPermCalls (fuel : ℕ) : ℕ := completenessQueries fuel * 2 ^ 30

end

end LeanVM
