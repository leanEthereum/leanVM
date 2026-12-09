module

public import XmssSecurity.Proof.IndependentDerivations
public import Common.AdvBudget
public import Common.SufCmaRpm

/-!
# Comparing the independent derivation game with a hash oracle

Conditioning on the table lets the sponge comparison use the same table in both experiments.
The adversary translation is independent of the table. Its ROM success can therefore be
averaged over the original hidden table distribution.
-/

public section
namespace LeanXmss.DerivationTable

open OracleComp OracleSpec HashSig.OverPermutation Verification
open scoped ENNReal

/-- Hash-oracle subtree whose leaves use the independent chain starts. -/
@[expose] def hashTree (v : Values) : Nat → Nat → OracleComp HashSpec Digest :=
  buildTreeWith nodePayload
    (fun j ↦ do
      let k : LeafIndex := ⟨j % lifetime, Nat.mod_lt _ (by decide)⟩
      let ends ← sequenceFin fun i ↦ chainWalkWithHash v.parameter k i 0 3 (v.chain k i)
      leafHashWithHash v.parameter k ends)
    (fun l j ↦ tweakableHashWithHash v.parameter (.node (l+1) j))

private def hashSign (v : Values) (r : SigningRequest) : OracleComp HashSpec (Option Signature) := do
  let k := r.leafIndex
  let some (rho, digits) ← KeyGenerationAndSigning.searchRandomizers (fun x ↦
    Codeword.decode <$> messageDigestWithHash v.parameter k r.message x)
    (v.randomizer k r.message) randomizerAttemptLimit 0 | return none
  let chains ← sequenceFin fun i ↦ chainWalkWithHash v.parameter k i 0 (digits i).val (v.chain k i)
  let path ← sequenceFin fun i : Fin logLifetime ↦ hashTree v i.val ((k.val / 2^i.val) ^^^ 1)
  return some (SignatureFields.toSignature ⟨k, rho, chains, path⟩)

/-- Hash-query experiment with a supplied derivation table and byte-level signing interface. -/
def hashScheme (v : Values) :
    Common.SufCma.SchemeWithHash Unit PublicKey Unit SigningRequest (Option Signature) Forgery where
  sample := pure ()
  keygen _ := do
    let root ← hashTree v logLifetime 0
    return (PublicKeyFields.toPublicKey ⟨root, v.parameter⟩, ())
  sign _ := hashSign v
  verify pk f := verifyWithHash pk.fields f.message f.signature.fields
  win log := RandomPermutationModel.sufCmaScheme.winningCondition (log.map Rpm.SufCma.logEntry)

/-- The supplied table contains all key-generation randomness. -/
theorem hashScheme_sample (v : Values) : (hashScheme v).sample = pure () := by
  unfold hashScheme
  rfl

/-- The table game uses the byte-level strong-forgery predicate on the same request log. -/
theorem hashScheme_win (v : Values) (log : OracleSpec.QueryLog (SigningRequest →ₒ Option Signature)) (f : Forgery) :
    (hashScheme v).win log f = RandomPermutationModel.sufCmaScheme.winningCondition (log.map Rpm.SufCma.logEntry) f := by
  unfold hashScheme
  rfl

/-- Key generation returns the root of the full table tree together with its public parameter. -/
theorem hashScheme_keygen_apply (v : Values) :
    (hashScheme v).keygen () = (do
      let root ← hashTree v logLifetime 0
      return (PublicKeyFields.toPublicKey ⟨root,v.parameter⟩, ())) := by
  unfold hashScheme
  rfl

/-- The signing oracle searches for a codeword, opens each chain to its digit and reads the
authentication siblings from the same table tree. -/
theorem hashScheme_sign_apply (v : Values) (r : SigningRequest) :
    (hashScheme v).sign () r = (do
      let k := r.leafIndex
      let some (rho, digits) ← KeyGenerationAndSigning.searchRandomizers (fun x ↦
        Codeword.decode <$> messageDigestWithHash v.parameter k r.message x)
        (v.randomizer k r.message) randomizerAttemptLimit 0 | return none
      let chains ← sequenceFin fun i ↦ chainWalkWithHash v.parameter k i 0 (digits i).val (v.chain k i)
      let path ← sequenceFin fun i : Fin logLifetime ↦ hashTree v i.val ((k.val / 2^i.val) ^^^ 1)
      return some (SignatureFields.toSignature ⟨k, rho, chains, path⟩)) := by
  unfold hashScheme hashSign
  rfl

/-- Verification uses only the submitted bytes and the public key. -/
theorem hashScheme_verify (v : Values) (pk : PublicKey) (f : Forgery) :
    (hashScheme v).verify pk f = verifyWithHash pk.fields f.message f.signature.fields := by
  unfold hashScheme
  rfl

/-- Key generation reads the parameter and chain starts and leaves the randomizer table unused. -/
theorem hashScheme_keygen_eq {v v' : Values} (p : v.parameter = v'.parameter)
    (chains : v.chain = v'.chain) : (hashScheme v).keygen () = (hashScheme v').keygen () := by
  cases v; cases v'
  simp_all [hashScheme, hashTree]

/-- Signing uses the randomizer table only at the requested leaf and message. -/
theorem hashScheme_sign_eq {v v' : Values} (r : SigningRequest) (p : v.parameter = v'.parameter)
    (chains : v.chain = v'.chain) (base : v.randomizer r.leafIndex r.message = v'.randomizer r.leafIndex r.message) :
    (hashScheme v).sign () r = (hashScheme v').sign () r := by
  cases v; cases v'
  simp_all [hashScheme, hashSign, hashTree]

private abbrev coreScheme (v : Values) :=
  MasterSeed.schemeOf (publicKey Rpm.queryPermutation v) (signature Rpm.queryPermutation v)

attribute [local irreducible] publicKey tree signature hashSign hashTree
  Codeword.decode RandomPermutationModel.sufCmaScheme Verification.verify

private theorem simTree (v : Values) (h j : Nat) :
    simulateQ Common.SufCma.schemeHashOverPermutation (hashTree v h j) =
      tree Common.queryPermutation v h j := by
  simp only [hashTree, tree, simulateQ_buildTree, simulateQ_bind, simulateQ_sequenceFin,
    simulateQ_chainWalkWithHash, simulateQ_leafHashWithHash, simulateQ_tweakableHashWithHash]
  rfl

private theorem simSign (v : Values) (r : SigningRequest) :
    simulateQ Common.SufCma.schemeHashOverPermutation (hashSign v r) = signature Common.queryPermutation v r := by
  simp only [hashSign, signature, simulateQ_bind, KeyGenerationAndSigning.simulateQ_searchRandomizers,
    simulateQ_map, simulateQ_messageDigestWithHash]
  congr 1; funext o
  rcases o with _ | ⟨rho, w⟩ <;> simp only [simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin,
    simulateQ_chainWalkWithHash, simTree]

private theorem program_toOracleComp (v : Values) (a : MasterSeed.Adversary) :
    Rpm.toOracleComp (program v a) = Common.SufCma.forgeryGame (hashScheme v).overPermutation
      (fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk)) := by
  rw [program, MasterSeed.play_eq_forgeryGame]
  have seed : (coreScheme v).sampleSeed.toProbComp = (hashScheme v).overPermutation.sampleSeed := rfl
  refine (Rpm.SufCma.toOracleComp_forgeryGame (coreScheme v) (hashScheme v).overPermutation
    ?_ ?_ ?_ ?_ a).trans ?_
  · intro seed
    simp only [coreScheme, MasterSeed.schemeOf, publicKey, Rpm.toOracleComp_bind, Rpm.toOracleComp_pure,
      tree_natural (fun c ↦ Rpm.toOracleComp c) Rpm.toOracleComp_pure Rpm.toOracleComp_bind,
      Rpm.toOracleComp_queryPermutation, hashScheme, Common.SufCma.SchemeWithHash.overPermutation,
      simulateQ_bind, simTree, simulateQ_pure, map_bind, map_pure]
  · intro sk r
    simp only [coreScheme, MasterSeed.schemeOf, hashScheme, Common.SufCma.SchemeWithHash.overPermutation]
    exact (signature_natural (fun c ↦ Rpm.toOracleComp c) Rpm.toOracleComp_pure Rpm.toOracleComp_bind
      Rpm.queryPermutation v r).trans (by simpa only [Rpm.toOracleComp_queryPermutation] using (simSign v r).symm)
  · intro pk f
    simp only [coreScheme, MasterSeed.schemeOf, RandomPermutationModel.sufCmaScheme, hashScheme, Common.SufCma.SchemeWithHash.overPermutation]
    exact (verify_natural (fun c ↦ Rpm.toOracleComp c) Rpm.toOracleComp_pure Rpm.toOracleComp_bind
      Rpm.queryPermutation pk f.message f.signature).trans (by
        simpa only [Rpm.toOracleComp_queryPermutation, verify] using
          (simulateQ_verifyWithHash pk.fields f.message f.signature.fields).symm)
  · intro log f
    rfl
  · rw [seed]

/-- A ROM adversary receives the public key and shares the hash and signing oracles. -/
abbrev HashAdversary := PublicKey →
  OracleComp (Common.SufCma.World + (SigningRequest →ₒ Option Signature)) Forgery

/-- ROM adversary simulating the forward and inverse queries of the byte-level adversary. -/
noncomputable def hashAdversary (a : MasterSeed.Adversary) :=
  Common.SufCma.romAdvOf Common.SufCma.digestBytesEquivBitVec
    (fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk))

/-- The simulator preserves the direct-query and signing-request budgets of the RPM adversary. -/
theorem hashAdversary_cost (a : MasterSeed.Adversary) (q R : Nat)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost R) (pk : PublicKey) :
    Common.QueryCostAtMost (hashAdversary a pk) Common.SufCma.advHashCalls q ∧
      Common.QueryCostAtMost (hashAdversary a pk) Common.SufCma.requestCalls R := by
  constructor
  · apply Common.SufCma.romAdvOf_advHashCalls
    rw [← Rpm.SufCma.queryCostAtMost_adversary_iff, ← Rpm.SufCma.adversaryPermutationCost_eq]
    exact hd pk
  · apply Common.SufCma.romAdvOf_requestCalls
    rw [← Rpm.SufCma.queryCostAtMost_adversary_iff, ← Rpm.SufCma.signingRequestCost_eq]
    exact hr pk

/-- Strong forgery probability with one supplied derivation table and a shared random oracle. -/
noncomputable def romWin (v : Values) (a : HashAdversary) : ℝ≥0∞ :=
  Pr{let r ← Common.SufCma.romExperiment (hashScheme v) a}[r.1 = true]

/-- Dropping the cost counter preserves the success probability of the table game. -/
theorem romWin_eq_game (v : Values) (a : HashAdversary) :
    romWin v a = Pr{let b ← (simulateQ HashSpec.romImpl
      (Common.SufCma.romGame (hashScheme v) a)).run' ∅}[b = true] :=
  Common.SufCma.prob_romExperiment _ _

/-- Success of the translated permutation adversary against one supplied table. -/
noncomputable def hashWin (v : Values) (a : MasterSeed.Adversary) : ℝ≥0∞ :=
  romWin v (hashAdversary a)

/-- Sponge transfer for each supplied table. The simulated adversary receives only the public
key and oracle answers, including answers to signing requests. -/
theorem tableWin_le_rom (v : Values) (a : MasterSeed.Adversary) (q R : Nat)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost R) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run (program v a)) (· = true)) ≤
      hashWin v a +
      ((235*2^32-1 + (q + R*(236*2^32) + 120) : Nat) : ℝ≥0∞)^2 / 2^509 := by
  rw [Rpm.Pr_run, program_toOracleComp]
  apply Common.SufCma.forgeryGame_le_romExperiment
  rw [← program_toOracleComp, ← Rpm.queryCostAtMost_permutationCallCost_iff]
  exact program_cost v a q R hd hr

/-- The supplied tables have their original uniform distribution when the forgery game is
run against the lazy permutation. -/
theorem independentWin_eq_mean_run (a : MasterSeed.Adversary) :
    independentWin a = Rpm.PermutationCompletion.mean (fun d : Row → Digest ↦
      Rpm.Pr (Rpm.run (program (fromRows d) a)) (· = true)) := by
  unfold independentWin
  rw [Rpm.PermutationCompletion.mean_comm]
  apply congrArg _
  funext d
  simp only [Rpm.PermutationCompletion.pr_run_eq_uniform, program_interp, Rpm.PermutationCompletion.mean]

/-- ROM success averaged over the private uniform table, for an arbitrary hash adversary. -/
@[expose] noncomputable def averageRomWin (a : HashAdversary) : ℝ :=
  (∑ d : Row → Digest, (romWin (fromRows d) a).toReal) / Fintype.card (Row → Digest)

/-- Average success of the table-independent ROM simulator for a permutation adversary. -/
@[expose] noncomputable def meanHashWin (a : MasterSeed.Adversary) : ℝ :=
  averageRomWin (hashAdversary a)

/-- The full independent-table permutation game reduces to an average ROM game with the
same private table distribution. All primitive calls contribute to the sponge error. -/
theorem independentWin_le_meanHashWin (a : MasterSeed.Adversary) (q R : Nat)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost R) :
    (independentWin a : ℝ) ≤ meanHashWin a +
      ((235*2^32-1 + (q + R*(236*2^32) + 120) : Nat) : ℝ)^2 / 2^509 := by
  classical
  let Q := 235*2^32-1 + (q + R*(236*2^32) + 120)
  have point (d : Row → Digest) :
      (Rpm.Pr (Rpm.run (program (fromRows d) a)) (· = true) : ℝ) ≤
        (hashWin (fromRows d) a).toReal + (Q : ℝ)^2 / 2^509 := by
    have fin : hashWin (fromRows d) a ≠ ⊤ := (prEvent_le_one _).trans_lt ENNReal.one_lt_top |>.ne
    have err : (Q : ℝ≥0∞)^2 / 2^509 ≠ ⊤ := by finiteness
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin, err⟩)
      (tableWin_le_rom (fromRows d) a q R hd hr)
    change (ENNReal.ofReal _).toReal ≤ (hashWin _ _ + (Q : ℝ≥0∞)^2 / 2^509).toReal at h
    simpa only [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (Rpm.Pr_nonneg _ _)),
      ENNReal.toReal_add fin err, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat] using h
  rw [independentWin_eq_mean_run, Rpm.PermutationCompletion.mean, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  unfold meanHashWin averageRomWin
  have pos : 0 < (Fintype.card (Row → Digest) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ ↦ point d) pos.le).trans_eq
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div]
  congr 1
  exact mul_div_cancel_left₀ _ pos.ne'

end LeanXmss.DerivationTable
