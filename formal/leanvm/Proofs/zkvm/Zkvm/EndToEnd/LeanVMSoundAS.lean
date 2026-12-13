/-
  Zkvm.EndToEnd.LeanVMSoundAS

  Knowledge soundness of the leanVM verifier in the two-oracle random-oracle model, for the
  agreement-set extractor over any near-tuple decoder, and its error's fit in the end statement's
  bound.
-/

module

public import Zkvm.EndToEnd.Sound.AgreementExtractor
public import Zkvm.EndToEnd.Sound.NoBadProb
public import Zkvm.EndToEnd.Sound.SeedFreshProb
public import Zkvm.EndToEnd.Sound.Statements
public import Zkvm.EndToEnd.Errors
public import Zkvm.ExperimentVcv
public import Zkvm.EndToEnd.Argument
public import Snark.Compiler.Bcs.Rom
public import Snark.Compiler.Bcs.Defs
public import Pcs.Whir.Params.Slack
import Snark.Extraction.Extract
import Zkvm.EndToEnd.ErrorBounds
import Common.Linear

/-!
# leanVM, knowledge soundness for the agreement-set extractor

`knowledgeSoundnessRomAS`: in the two-oracle experiment of leanVM's argument
(`Snark.Argument.romExperiment`), for an adversary of at most `Q` queries, the verifier accepts
while the agreement-set extractor (`Sound.extractAS`, over any near-tuple decoder `D`, on the
adversary's answers) does not return a valid execution within leanVM's limits with probability at
most `soundnessErrorAS Q`:

* the random-oracle theorem's `(Q + V) · (2^-125 + 5 (Q + V) / 2^256)` (`Snark.Rom.romSound_logG`):
  an accepted proof whose extracted history is not a good run of `openingIfaceAS D` has an invalid
  boundary prefix (`Sound.invalidPrefixRun_of_verify`);
* a fresh challenge of a round the extractor lifts making the round bad, `Pcs.Whir.Sound.liftError`
  in all (`Sound.prEvent_logged2_noBadOK_le`);
* an accepted proof whose seed the adversary did not compute, `2^-122`
  (`Sound.prEvent_logged2_seedFresh_le`);
* a fresh hash answer of the verifier that is a root the replay reads, `rootCap · 2^-256` per
  verifier query (`Sound.prEvent_logged2_roots_le`).

Outside those the extractor returns a valid execution (`Sound.extractAS_valid`), `V` the
verifier's queries. `soundnessRpmAS_le_statement`: with the transfer to the random-permutation
model, the error fits the end statement's bound up to `2^128` queries.
-/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Snark Common Iop
open LeanVM.Protocol LeanVM.Protocol.Compile Snark.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd Pcs.Whir.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Pcs (εmsg)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The two-oracle experiment -/

/-- An extractor of the two-oracle model: from the oracles' answers to the adversary's queries and
the proof, an execution of the program. -/
abbrev ExtractorRom : Type :=
  (prog : LeanIsaProgram) → PublicInput → KeccakCalls.QueryCache → Proof → Option (Execution prog)

/-- **The adversary breaks soundness** in an outcome of the two-oracle experiment
(`Snark.Argument.romExperiment`: the statement and proof, the verdict, the final cache and the
adversary's): the verifier accepts, and the execution extracted from the adversary's answers is
not a valid execution of the program on the public input within leanVM's limits. -/
def BreaksRom (extract : ExtractorRom)
    (z : ((ProgramAndInput × Proof) × Bool) × KeccakCalls.QueryCache × KeccakCalls.QueryCache) :
    Prop :=
  z.1.2 = true ∧ ¬ ∃ t, extract z.1.1.1.1 z.1.1.1.2 z.2.2 z.1.1.2 = some t ∧
    ValidExecution z.1.1.1.1 z.1.1.1.2 t ∧ WithinLimits t

/-- **The agreement-set extractor of the two-oracle model**, over the near-tuple decoder `D`, on
the adversary's cached answers. -/
noncomputable def extractorAS (D : NearDecoder) : ExtractorRom := fun prog input answers π ↦
  Sound.extractAS D prog input (fun x ↦ answers (.inl x))
    (Snark.Extraction.supportKeys fun x ↦ answers (.inl x)) (fun t ↦ answers (.inr t)) π

/-- **The argument's verifier with the two calls is the random-oracle theorem's verifier of every
statement.** -/
theorem verifierCalls_leanVm :
    leanVmArgument.verifierCalls = Rom.verifierFam Sound.leanVmSeeds Sound.anyProgram := by
  funext z
  rw [Sound.verifierFam_leanVm z]
  rfl

/-- **The knowledge-soundness error for the agreement-set extractor**: the random-oracle theorem's,
a bad lifted round (`Pcs.Whir.Sound.liftError`), an unseen seed (`2^-122`), and a fresh hash answer
of the verifier that is a root the replay reads (`rootCap · 2^-256` per call). -/
noncomputable def soundnessErrorAS (Q : ℕ) : ℝ≥0∞ :=
  ((Q + verifierQueries : ℕ) : ℝ≥0∞) *
      ((2 : ℝ≥0∞)⁻¹ ^ 125 + ((5 * (Q + verifierQueries) : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    (Pcs.Whir.Sound.liftError + (2 : ℝ≥0∞)⁻¹ ^ 122) +
    (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹)

/-- **Knowledge soundness in the two-oracle random-oracle model, for the agreement-set
extractor.** For an adversary making at most `Q` queries, which chooses the program, the public
input and the proof, the verifier accepts while `extractorAS D` does not return a valid execution
of the program on the public input within leanVM's limits with probability at most
`soundnessErrorAS Q`. -/
theorem knowledgeSoundnessRomAS (D : NearDecoder)
    {B : OracleComp KeccakCalls (ProgramAndInput × Proof)} {Q : ℕ} (hB : IsTotalQueryBound B Q) :
    Pr{let z ← leanVmArgument.romExperiment B}[BreaksRom (extractorAS D) z] ≤
      soundnessErrorAS Q := by
  -- An invalid state or failure, read off the final log.
  have h1 := romSound_logG Sound.anyProgram (Sound.anyCert (openingIfaceAS D)) Sound.leanVmSeeds
    (fun x ↦ Sound.rootOk_stmtHistory x) Sound.rowsFit_anyProgram εmsg
    (Sound.anyCert_bound (openingIfaceAS D)) B Q hB leanVmQueryBound
    Sound.isTotalQueryBound_leanVmFam
    (fun z ℓ ↦ Fail Sound.leanVmSeeds ℓ ∨
      Rom.verify (lookH ℓ) (lookF ℓ)
        (leanVmSeed (bytecodeWords z.1.1) (publicInputDigest z.1.2))
        (leanVmVerifierProgram (bytecodeWords z.1.1) (publicInputDigest z.1.2)) z.2 ≠ some true ∨
      ¬ Sound.stmtG (openingIfaceAS D) z.1.1 z.1.2 (extractedHistory (lookH ℓ) (lookF ℓ)
        (leanVmSeed (bytecodeWords z.1.1) (publicInputDigest z.1.2))
        (leanVmVerifierProgram (bytecodeWords z.1.1) (publicInputDigest z.1.2)) z.2))
    (fun z ℓ hf hv hb ↦ by
      simp only [Sound.leanVmSeeds, Sound.nodeAt_stmtHistory] at hv
      rcases hb with hb | hb | hb
      · exact absurd hb hf
      · exact absurd hv hb
      · exact ⟨Sound.invalidPrefix_of_invalidPrefixRun (openingIfaceAS D) hv
          (Sound.invalidPrefixRun_of_verify (openingIfaceAS D) z.1.1 z.1.2 hv),
          Sound.not_anyG_of (c := cacheOf ℓ) (openingIfaceAS D) hv hb⟩)
  rw [logExperiment_eq_logged2, prEvent_map] at h1
  -- A bad lifted round, an unseen seed, and a fresh root.
  have h2 := Sound.prEvent_logged2_noBadOK_le B (Rom.verifierFam Sound.leanVmSeeds Sound.anyProgram)
    leanVmQueryBound Sound.isTotalQueryBound_leanVmFam D (fun z ↦ bytecodeWords z.1.1)
    (fun z ↦ publicInputDigest z.1.2) (fun z ↦ z.2)
  have h4 := Sound.prEvent_logged2_seedFresh_le B
    (Rom.verifierFam Sound.leanVmSeeds Sound.anyProgram) leanVmQueryBound
    Sound.isTotalQueryBound_leanVmFam (fun z ↦ bytecodeWords z.1.1)
    (fun z ↦ publicInputDigest z.1.2) (fun z ↦ z.2)
  have h3 := Sound.prEvent_logged2_roots_le B (Rom.verifierFam Sound.leanVmSeeds Sound.anyProgram)
    leanVmQueryBound Sound.isTotalQueryBound_leanVmFam (fun z ↦ bytecodeWords z.1.1)
    (fun z ↦ publicInputDigest z.1.2) (fun z ↦ z.2)
  rw [leanVmArgument.romExperiment_eq_logged2 B, verifierCalls_leanVm]
  -- The event's outcome type is `ProgramAndInput`'s, the map's `leanVmArgument.Statement`'s.
  erw [prEvent_map]
  rw [soundnessErrorAS]
  refine (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add (h1.trans (le_of_eq ?_))
      ((prEvent_or_le _ _ _).trans (add_le_add h2 h4))))
      (h3.trans (le_of_eq ?_))))
  · rintro w ⟨hacc, hno⟩
    dsimp only at hacc hno ⊢
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨⟨hn1, ⟨hn2, hn2'⟩, -, hn4'⟩, hn3, hn3'⟩ := hne
    have hf : ¬ Fail Sound.leanVmSeeds w.2.2 := fun h ↦ hn1 ⟨hacc, Or.inl h⟩
    have hv : Rom.verify (lookH w.2.2) (lookF w.2.2)
        (leanVmSeed (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
        (leanVmVerifierProgram (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
        w.1.1.2 = some true := by
      by_contra h
      exact hn1 ⟨hacc, Or.inr (Or.inl h)⟩
    have hG : Sound.stmtG (openingIfaceAS D) w.1.1.1.1 w.1.1.1.2
        (extractedHistory (lookH w.2.2) (lookF w.2.2)
          (leanVmSeed (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
          (leanVmVerifierProgram (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
          w.1.1.2) := by
      by_contra h
      exact hn1 ⟨hacc, Or.inr (Or.inr h)⟩
    have hpre : w.1.2 <+: w.2.2 := not_not.mp hn2
    have hs₀ : ((leanVmSeed (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2)).run
        (lookH w.1.2) (lookF w.1.2)).isSome := by
      by_contra h
      exact hn4' ⟨hf, hv, by simpa using h⟩
    have hnb : Sound.NoBadOK D (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2) w.1.1.2
        w.1.2 w.2.2 := by
      by_contra h
      exact hn2' ⟨hf, h⟩
    obtain ⟨t, ht, htv⟩ := Sound.extractAS_valid D hf hpre hv hG hs₀ hnb hn3'
      (Snark.Extraction.ExtractProofs.keysCover_supportKeys
        (Snark.Extraction.ExtractProofs.finite_of_keysCover (keysCover_lookH w.1.2)))
    exact hno ⟨t, ht, htv⟩
  · rw [leanVmQueryBound_eq, failBound]
    rfl
  · rw [leanVmQueryBound_eq]
    rfl

/-! ## The numbers -/

theorem rootCap_le : Sound.rootCap ≤ 2 ^ 16 := by decide +kernel

/-- **The agreement-set extractor's error fits the end statement's bound**: for `Q ≤ 2^128`
queries, with the transfer to the random-permutation model, at most
`knowledgeSoundnessBoundVcv Q`. The extraction's terms, the bad lifted rounds and the unseen seed,
are at most `88 · 2^-125`; the fresh roots `V · rootCap · 2^-256` and the transfer's at most
`2^-125` each; and `Q + V + 90 ≤ Q + 2^14`. -/
theorem soundnessRpmAS_le_statement {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    soundnessErrorAS Q + rpmError (Q + verifierPermCalls) ≤
      knowledgeSoundnessBoundVcv Q := by
  have hA3 : ((Q + verifierQueries : ℕ) : ℝ≥0∞) + 90 ≤ (Q + 2 ^ 14 : ℝ≥0∞) := by
    have h : Q + verifierQueries + 90 ≤ Q + 2 ^ 14 := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (by rw [verifierQueries_eq]; norm_num) Q
    exact_mod_cast h
  have hHit : Pcs.Whir.Sound.liftError + (2 : ℝ≥0∞)⁻¹ ^ 122 ≤ 88 * (2 : ℝ≥0∞)⁻¹ ^ 125 := by
    have e122 : (2 : ℝ≥0∞)⁻¹ ^ 122 = 2 ^ 3 * (2 : ℝ≥0∞)⁻¹ ^ 125 :=
      (Common.two_pow_mul_inv_pow 3 122).symm
    calc Pcs.Whir.Sound.liftError + (2 : ℝ≥0∞)⁻¹ ^ 122
        ≤ 80 * (2 : ℝ≥0∞)⁻¹ ^ 125 + 2 ^ 3 * (2 : ℝ≥0∞)⁻¹ ^ 125 :=
          add_le_add Pcs.Whir.Sound.liftError_le e122.le
      _ = 88 * (2 : ℝ≥0∞)⁻¹ ^ 125 := by ring
  have hRoots : (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 125 := by
    have hn : verifierQueries * Sound.rootCap ≤ 2 ^ 131 := by
      have := rootCap_le
      rw [verifierQueries_eq]
      calc 13776 * Sound.rootCap ≤ 13776 * 2 ^ 16 := Nat.mul_le_mul_left _ this
        _ ≤ 2 ^ 131 := by norm_num
    calc (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹)
        = ((verifierQueries * Sound.rootCap : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
          rw [Nat.cast_mul, mul_assoc, ENNReal.inv_pow]
      _ ≤ (2 : ℝ≥0∞) ^ 131 * (2 : ℝ≥0∞)⁻¹ ^ (131 + 125) := by
          gcongr
          exact_mod_cast hn
      _ = (2 : ℝ≥0∞)⁻¹ ^ 125 := Common.two_pow_mul_inv_pow 131 125
  have hq : Q + verifierPermCalls ≤ 2 ^ 129 :=
    calc Q + verifierPermCalls ≤ 2 ^ 128 + verifierPermCalls := Nat.add_le_add_right hQ _
      _ ≤ 2 ^ 129 := by rw [verifierPermCalls_eq]; norm_num
  have hR : rpmError (Q + verifierPermCalls) ≤ (2 : ℝ≥0∞)⁻¹ ^ 125 :=
    calc rpmError (Q + verifierPermCalls)
        ≤ ((Q + verifierPermCalls : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 379 :=
          Common.sq_div_le_mul_inv_pow (k := 129) 379 hq
      _ ≤ (2 : ℝ≥0∞) ^ 129 * (2 : ℝ≥0∞)⁻¹ ^ (129 + 250) := by
          gcongr
          exact_mod_cast hq
      _ = (2 : ℝ≥0∞)⁻¹ ^ 250 := Common.two_pow_mul_inv_pow 129 250
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 125 := Common.inv_two_pow_le_of_le (by norm_num)
  have h5 : ((5 * (Q + verifierQueries) : ℕ) : ℝ≥0∞) / 2 ^ 256 =
      5 * ((Q + verifierQueries : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
    rw [Nat.cast_mul, div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_ofNat]
  unfold soundnessErrorAS knowledgeSoundnessBoundVcv
  rw [h5]
  calc ((Q + verifierQueries : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + verifierQueries : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256) +
        (Pcs.Whir.Sound.liftError + (2 : ℝ≥0∞)⁻¹ ^ 122) +
        (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        rpmError (Q + verifierPermCalls)
      = ((Q + verifierQueries : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + verifierQueries : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 +
          ((Pcs.Whir.Sound.liftError + (2 : ℝ≥0∞)⁻¹ ^ 122) +
            (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹) +
            rpmError (Q + verifierPermCalls)) := by ring
    _ ≤ ((Q + verifierQueries : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + verifierQueries : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 +
          (88 * (2 : ℝ≥0∞)⁻¹ ^ 125 + (2 : ℝ≥0∞)⁻¹ ^ 125 + (2 : ℝ≥0∞)⁻¹ ^ 125) :=
        add_le_add le_rfl (add_le_add (add_le_add hHit hRoots) hR)
    _ = (((Q + verifierQueries : ℕ) : ℝ≥0∞) + 90) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + verifierQueries : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by ring
    _ ≤ (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        have hA : ((Q + verifierQueries : ℕ) : ℝ≥0∞) ≤ (Q + 2 ^ 14 : ℝ≥0∞) := le_self_add.trans hA3
        gcongr

end
end LeanVM
