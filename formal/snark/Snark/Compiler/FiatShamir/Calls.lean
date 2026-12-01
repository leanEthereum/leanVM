/-
  Snark.Compiler.FiatShamir.Calls

  A Fiat-Shamir argument's seed and verifier with the two calls: the verifier over `π` is the
  random-oracle theorem's with the calls answered over `π`, it follows the duplex discipline, and
  its queries are short.
-/

module

public import Snark.Compiler.FiatShamir.Defs
public import Snark.FiatShamir.Rpm.Cost
public import Snark.FiatShamir.Rpm.Duplex
public import Snark.FiatShamir.ExperimentBridge
public import Snark.FiatShamir.WithHashBridge

/-!
# The seed and the verifier with the two calls

* `Seeding.toSeed_run`, `Seeding.seedWith_eq`: the random-oracle theorem's seeding of `x` hashes
  the IV's preimage, then calls the permutation on the IV and the public digest; over `π` it is the
  statement's seed.
* `Argument.verifier_queryPermutation`: the verifier over `π` is the random-oracle theorem's
  verifier with Keccak-256 and Keccak-f[1600] two calls answered over `π`.
* `duplexP_seedRun_toSeed`, `duplexVm_verifierComp`: the seed's permutation input is zero past the
  IV and the digest, so the seed and the verifier follow the duplex discipline.
* `widthsLE_of_after`, `allQ_seedRun_toSeed`: a program whose commitments are at most `W` wide
  after any history is so (`Rpm.WidthsLE`); a valid seeding's queries are short (`Seeding.Valid`).
-/

@[expose] public section

namespace Snark

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier LeanVM.Protocol
open LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open Common (queryPermutation)

/-! ## The seed -/

/-- The seed of the random-oracle theorem's seeding of `x`: the IV's hash, then the permutation of
the IV and the public digest. -/
theorem Seeding.toSeed_run {X : Type} (σ : Seeding X) (x : X) {m : Type → Type} [Monad m]
    [LawfulMonad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState) :
    (σ.toSeed x).run H F = (do
      let iv ← H (σ.ivPreimage x)
      F (seedInput iv (σ.publicDigest x))) := by
  simp [Rom.Seed.run, Rom.Seed.hsRun, Seeding.toSeed]

/-- The seed over a permutation `π` is the random-oracle theorem's, Keccak-256 the sponge over
`π`. -/
theorem Seeding.seedWith_eq {X : Type} (σ : Seeding X) {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (x : X) :
    σ.seedWith π x = (σ.toSeed x).run (keccak256With π) π := by
  rw [Seeding.toSeed_run]
  rfl

/-! ## The verifier over `π` -/

/-- **The verifier over `π`** is the random-oracle theorem's verifier with the two calls answered
over `π`. -/
theorem Argument.verifier_queryPermutation (A : Argument) (x : A.Statement) (proof : Proof) :
    A.verifier queryPermutation x proof =
      simulateQ Snark.keccakCallsOverQueryPermutation
        (Rom.verifierComp (A.seeding.toSeed x) (A.program x) proof) := by
  rw [Rom.simulateQ_verify]
  simp only [Argument.verifier, Rom.verify, Seeding.seedWith_eq, runProof_eq_withHash]
  rfl

/-! ## The duplex discipline -/

/-- The seed keeps the discipline: its permutation input is zero past the IV and the digest. -/
theorem duplexP_seedRun_toSeed {X : Type} (σ : Seeding X) (x : X) (h : List KeccakState) :
    Rpm.DuplexP ((σ.toSeed x).run callKeccak256 callKeccakF1600) h fun seed h' ↦ seed ∈ h' := by
  rw [Seeding.toSeed_run]
  refine ((Rpm.hOnly_queryH _).duplexP h).bind fun iv h' hh ↦ ?_
  subst hh
  exact (Rpm.duplexP_queryF_bind _ _ _ _).mpr
    ⟨Rpm.admissibleVm_seedInput _ _ _, fun y ↦ List.mem_cons_self⟩

/-- **The verifier follows the duplex discipline.** -/
theorem duplexVm_verifierComp {X : Type} (σ : Seeding X) (x : X) (P : VerifierProgram Bool)
    (proof : Proof) : Rpm.DuplexVm (Rom.verifierComp (σ.toSeed x) P proof) [] := by
  rw [Rpm.duplexVm_iff_duplexP]
  exact (duplexP_seedRun_toSeed σ x []).bind fun seed h' hs ↦ Rpm.duplexP_runProof _ hs _

/-! ## Short queries -/

/-- **Widths from the program's nodes**: a program each of whose commitments, after any history, is
at most `W` words wide. -/
theorem widthsLE_of_after {W : ℕ} {α : Type} {p : VerifierProgram α}
    (hp : ∀ h ht w k, p.after h = some (.commit ht w k) → w ≤ W) : Rpm.WidthsLE W p := by
  induction p with
  | ret a => trivial
  | fail => trivial
  | read k ih => exact fun x ↦ ih x fun h ht w k' hh ↦ hp (Ev.read x :: h) ht w k' hh
  | sample k ih => exact fun c ↦ ih c fun h ht w k' hh ↦ hp (Ev.sample c :: h) ht w k' hh
  | grind b k ih =>
    refine ih fun h ht w k' hh ↦ hp (Ev.grind b :: h) ht w k' ?_
    simp only [VerifierProgram.after, ↓reduceIte, hh]
  | commit ht w k ih =>
    refine ⟨hp [] ht w k rfl, ih fun h ht' w' k' hh ↦ hp (Ev.commit ht w default :: h) ht' w' k' ?_⟩
    simp only [VerifierProgram.after, and_self, ↓reduceIte, hh]
  | query i ps k ih => exact fun rows ↦ ih rows fun h ht w k' hh ↦ hp (Ev.query rows :: h) ht w k' hh

/-- A valid seeding's queries are short: the IV's preimage has at most `2^37 + 9` bytes. -/
theorem allQ_seedRun_toSeed {X : Type} {σ : Seeding X} (hσ : σ.Valid) (x : X) :
    AllQueriesSatisfy ((σ.toSeed x).run callKeccak256 callKeccakF1600) Rpm.Short :=
  allQueriesSatisfy_bind (Rpm.allQ_hsRun _ _ fun f hf _ ↦ by
    simp only [Seeding.toSeed, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    exact hσ.short x) fun _ ↦ Rpm.allQ_queryF _

end Snark

end
