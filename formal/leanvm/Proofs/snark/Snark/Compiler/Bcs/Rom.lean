/-
  Snark.Compiler.Bcs.Rom

  Knowledge soundness of the Fiat-Shamir transform of an argument whose program is a cut then a
  final query, from an invalid-state certificate of the program, in the two-oracle random-oracle
  model, for the extractor of the cut on the adversary's answers.
-/

module

public import Snark.Extraction.Committed
public import Snark.Compiler.Bcs.Runs.Hit
public import Snark.Rom.Sound
import Snark.Extraction.Extract
public import Snark.Rom.SpecRules.Cert
public import Snark.Rom.Cost

/-!
# Knowledge soundness in the two-oracle model, from a certificate

`Argument.romKnowledgeSound`: for an argument `A` with a cut contract `K` (`CutContract`: the program is the cut then the program it returns, an invalid-state certificate of the program invalid at the empty history, and the cut's extractor returning a witness on good runs) whose programs cost at most `n`, grind at most `64` bits and whose rows fit their leaves (`Resources`), an adversary of at most `Q` queries makes the verifier accept while the cut replays on its answers (`cutReplaysOn`) and the extractor of the cut on them (`cutExtractRom`) returns no witness of the relation with probability at most `fsRomError ε 0 n Q`, the sum of

* the random-oracle theorem's `(Q + V) · (ε + 5 (Q + V) / 2^256)`, `V = fsVerifierCalls n`, for one program of all statements (`Seeding.anyProgram`) with the statements' certificates (`Seeding.anyCert`): an accepted proof whose extracted history is not a good run passes through an invalid state at the empty history;
* a fresh hash answer of the verifier that is a root the replay reads, at most `n / 2` roots (`commits_length_le_of_costs`), so `V · (n / 2) / 2^256` (`prEvent_logged2_roots_le`).

Outside those, the cut's replay on the adversary's answers is the extracted run's, the words it inverts are the extracted history's, and on a good run the contract's extractor returns a witness (`CutContract.cutExtract_valid`).
-/

namespace Snark

open Common.Parameters Common Common.Transcript Iop Snark.Rom
open Common.KeccakHash
open Snark.Rom (cacheOf map_run_simulateQ_loggedRO_nil map_run_simulateQ_loggedRO)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-- **The contract of a cut**, for the argument `A`, the relation `Relation` and a round-by-round
error `ε`: the program is the cut, then the program it returns, then acceptance; an invalid-state certificate of the program, invalid at the empty history, every
escape bound within `ε` after its grind, accepting in an invalid state only on good runs; and on a
good run whose prefix `l₁` the cut returns `r` along, `extract` on `r`'s data and the words
committed in `l₁` returns a witness. -/
structure CutContract (A : Argument) {W : A.Statement → Type}
    (Relation : (x : A.Statement) → W x → Prop) (ε : ℝ≥0∞) where
  /-- The cut's data. -/
  Data : Type
  /-- The cut. -/
  cut : A.Statement → VerifierProgram (Data × VerifierProgram Unit)
  /-- The extractor on the cut's data and the committed words. -/
  extract : (x : A.Statement) → Data → List (ℕ × ℕ × Word) → Option (W x)
  /-- The program is the cut, then the program it returns, then acceptance. -/
  program_eq : ∀ x, A.program x = (cut x).bind fun r ↦ r.2.bind fun _ ↦ .ret true
  /-- The good runs. -/
  Good : A.Statement → List Ev → Prop
  /-- The program's certificate. -/
  cert : ∀ x, CertG (A.program x) (Good x)
  /-- The invalid state at the empty history. -/
  cert_nil : ∀ x, (cert x).Invalid []
  /-- Every escape bound, discounted by its grind, is within `ε`. -/
  cert_bound : ∀ x h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (cert x).ε h ≤ ε
  /-- On a good run the extractor returns a witness. -/
  extract_good : ∀ {x : A.Statement} {l₁ l₂ : List Ev} {r : Data × VerifierProgram Unit},
    (cut x).after l₁ = some (.ret r) → (r.2.bind fun _ ↦ .ret true).after l₂ = some (.ret true) →
    Good x (l₁ ++ l₂) → ∃ w, extract x r.1 (commits l₁) = some w ∧ Relation x w

variable {A : Argument} {W : A.Statement → Type} {Relation : (x : A.Statement) → W x → Prop}
  {ε : ℝ≥0∞}

/-- **The extractor returns a witness**: without failure, on an accepted proof of a program of
cost `n` whose rows fit and whose extracted history is a good run, when the adversary's log `ℓ₀`
gives the seed and the cut replays on its answers, and no hash entry past it answers a root the
replay reads. -/
theorem CutContract.cutExtract_valid (K : CutContract A Relation ε) {Y : Type} {σs : Seeds Y}
    {ℓ ℓ₀ : Log} {x : A.Statement} {π : Proof} {height n : ℕ}
    (hcost : (A.program x).CostLE height n) (hfit : RowsFit (A.program x)) (hf : ¬ Fail σs ℓ)
    (hpre : ℓ₀ <+: ℓ)
    (hv : Rom.verify (lookH ℓ) (lookF ℓ) (A.seeding.toSeed x) (A.program x) π = some true)
    (hG : K.Good x (extractedHistory (lookH ℓ) (lookF ℓ) (A.seeding.toSeed x) (A.program x) π))
    (hav : ∀ seed, (A.seeding.toSeed x).run (lookH ℓ) (lookF ℓ) = some seed →
      (A.seeding.toSeed x).run (lookH ℓ₀) (lookF ℓ₀) = some seed ∧
        (replayU (lookF ℓ₀) (K.cut x) (startState π seed)).isSome)
    (hroots : ¬ RootsAnswered A.seeding K.cut (n / 2) x π ℓ₀ ℓ)
    {keys : List Bytes} (hkeys : Extraction.MerkleProofs.KeysCover (lookH ℓ₀) keys) :
    ∃ w, cutExtractOn A.seeding K.cut K.extract x (lookH ℓ₀) keys (lookF ℓ₀) π = some w ∧
      Relation x w := by
  have hℓ₀ : ℓ₀ = ℓ.take ℓ₀.length := List.prefix_iff_eq_take.mp hpre
  have hinj : AnswersInj (lookH ℓ₀) := by
    rw [hℓ₀]
    exact answersInj_lookH (not_fail_take hf _)
  have hlen := commits_length_le_of_costs hcost (after_extractedHistory _ _ hv).1
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify hv
  generalize extractedHistory (lookH ℓ) (lookF ℓ) (A.seeding.toSeed x) (A.program x) π = E
    at hx hG hlen
  obtain ⟨hseedk, hrep₀⟩ := hav seed hseed
  have hfitc : RowsFit (K.cut x) := fun h ht w r k ha ↦
    hfit h ht w r _ (by rw [K.program_eq]; exact VerifierProgram.after_bind_of_after _ _ _ ha)
  rw [K.program_eq, xrun_bind] at hx
  obtain ⟨⟨r, s₁, h₁⟩, hc, hx2⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨l₁, hl₁, hafter₁, -⟩ := xrun_after _ _ _ _ _ hc
  rw [List.nil_append] at hl₁
  subst hl₁
  dsimp only at hx2
  obtain ⟨l₂, hl₂, hafter₂, -⟩ := xrun_after _ _ _ _ _ hx2
  have hR : RootsInv (lookH ℓ) s₁.roots h₁ :=
    xrun_rootsInv _ _ _ _ _ hfitc
      (show RootsInv (lookH ℓ) (startState π seed).roots [] from ⟨rfl, fun _ h ↦ by simp at h⟩) hc
  have hrep : replayU (lookF ℓ₀) (K.cut x) (startState π seed) =
      some (r, { s₁ with read := (startState π seed).read }) := by
    obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp hrep₀
    have h1 : replayU (lookF ℓ) (K.cut x) (startState π seed) = some r₀ := by
      obtain ⟨ℓ', rfl⟩ := hpre
      exact replayU_mono hr₀ fun y v hy ↦ lookF_append_of_some hy ℓ'
    rw [hr₀]
    exact h1.symm.trans (replayU_of_xrun _ _ _ _ _ hc)
  have hlen' : s₁.roots.length ≤ n / 2 := by
    rw [hl₂, commits_append, hR.commits_eq, List.length_append, List.length_map] at hlen
    omega
  have hRR : replayRoots A.seeding K.cut (n / 2) x π ℓ₀ = s₁.roots.map (·.1) := by
    simp only [replayRoots, hseedk, Option.bind_some, hrep, Option.map_some, Option.getD_some]
    exact List.take_of_length_le (by rw [List.length_map]; exact hlen')
  have hcs : commits h₁ = s₁.roots.map fun c ↦
      (c.2.1, c.2.2.1, Extraction.committedWordC (lookH ℓ₀) keys c.1 c.2.1 c.2.2.1) := by
    rw [hR.commits_eq]
    refine List.map_congr_left fun c hc ↦ ?_
    have hr : ∀ y, Sum.inl (y, c.1) ∉ ℓ.drop ℓ₀.length := fun y hy ↦
      hroots ⟨c.1, by rw [hRR]; exact List.mem_map_of_mem hc, y, hy⟩
    rw [Extraction.MerkleProofs.committedWordC_eq hinj hkeys, hℓ₀,
      committedWord_eq hf hr c.2.1 c.2.2.1]
  obtain ⟨w, hw, hrel⟩ := K.extract_good hafter₁ hafter₂ (by rw [← hl₂]; exact hG)
  refine ⟨w, ?_, hrel⟩
  rw [hcs] at hw
  simp only [cutExtractOn, Seeding.seedOn_eq, hseedk, Option.bind_some, hrep]
  exact hw

/-- **The two-oracle experiment over the ordered log**: the adversary's run from the empty log,
then the verifier's from the log it left (`logged2`), each log read as a cache. -/
theorem Argument.romExperiment_eq_logged2 (A : Argument)
    (B : OracleComp KeccakCalls (A.Statement × Proof)) :
    A.romExperiment B = (fun w ↦ ((w.1.1, w.2.1), cacheOf w.2.2, cacheOf w.1.2)) <$>
      logged2 B A.verifierCalls := by
  simp only [Argument.romExperiment, logged2, ← map_run_simulateQ_loggedRO_nil, bind_map_left,
    map_bind, Functor.map_map]
  refine bind_congr fun p ↦ ?_
  rw [← map_run_simulateQ_loggedRO, bind_map_left]
  simp [map_eq_bind_pure_comp]

/-- The verifier of every statement is the argument's verifier, for a valid seeding. -/
theorem Argument.verifierFam_eq (A : Argument) (hσ : A.seeding.Valid) :
    verifierFam (A.seeding.toSeeds hσ) (A.seeding.anyProgram A.program) = A.verifierCalls := by
  funext z
  rw [Seeding.verifierFam_anyProgram _ _ hσ]
  rfl

/-- **Knowledge soundness in the two-oracle model**, for an argument with a valid seeding and a
cut contract: an adversary of at most `Q` queries makes the verifier accept while the cut replays
on its answers and the extractor of the cut on them returns no witness of the relation with
probability at most `fsRomError ε 0 n Q`. -/
theorem Argument.romKnowledgeSound (A : Argument) (hσ : A.seeding.Valid)
    {W : A.Statement → Type} {Relation : (x : A.Statement) → W x → Prop} {ε : ℝ≥0∞}
    (K : CutContract A Relation ε) {height n : ℕ}
    (hres : ∀ x, Resources (A.program x) height n 64)
    (B : OracleComp KeccakCalls (A.Statement × Proof)) (Q : ℕ) (hB : IsTotalQueryBound B Q) :
    Pr{let z ← A.romExperiment B}[z.1.2 = true ∧
      cutReplaysOn A.seeding K.cut z.1.1.1 (fun b ↦ z.2.2 (.inl b)) (fun t ↦ z.2.2 (.inr t))
        z.1.1.2 = true ∧
      ¬ ∃ w, cutExtractRom A.seeding K.cut K.extract z.1.1.1 z.2.2 z.1.1.2 = some w ∧
        Relation z.1.1.1 w] ≤ fsRomError ε 0 n Q := by
  set σ := A.seeding
  have hVA : ∀ z, IsTotalQueryBound (A.verifierCalls z) (fsVerifierCalls n) := fun z ↦
    isTotalQueryBound_verifierComp (hres z.1).cost (σ.toSeed z.1) z.2
  have hF : verifierFam (σ.toSeeds hσ) (σ.anyProgram A.program) = A.verifierCalls :=
    A.verifierFam_eq hσ
  have hV : ∀ z, IsTotalQueryBound (verifierFam (σ.toSeeds hσ) (σ.anyProgram A.program) z)
      (fsVerifierCalls n) := by
    rw [hF]
    exact hVA
  -- An invalid state or failure, read off the final log.
  have h1 := romSound_logG (σ.anyProgram A.program) (σ.anyCert A.program K.cert hσ) (σ.toSeeds hσ)
    (fun x ↦ σ.rootOk_stmtHistory A.program hσ x) (σ.rowsFit_anyProgram A.program fun x ↦ (hres x).rows)
    ε (σ.anyCert_bound A.program K.cert hσ K.cert_bound)
    B Q hB (fsVerifierCalls n) hV
    (fun z ℓ ↦ Fail (σ.toSeeds hσ) ℓ ∨
      Rom.verify (lookH ℓ) (lookF ℓ) (σ.toSeed z.1) (A.program z.1) z.2 ≠ some true ∨
      ¬ K.Good z.1 (extractedHistory (lookH ℓ) (lookF ℓ) (σ.toSeed z.1) (A.program z.1) z.2))
    (fun z ℓ hf hv hb ↦ by
      simp only [Seeding.toSeeds, σ.nodeAt_stmtHistory A.program hσ] at hv
      rcases hb with hb | hb | hb
      · exact absurd hb hf
      · exact absurd hv hb
      · exact ⟨σ.invalidPrefix_of A.program K.cert hσ (c := cacheOf ℓ) hv (List.nil_prefix) trivial
          (K.cert_nil z.1), σ.not_anyG_of A.program hσ (c := cacheOf ℓ) hv hb⟩)
  rw [logExperiment_eq_logged2, prEvent_map, hF] at h1
  -- A fresh root.
  have h3 := prEvent_logged2_roots_le A.seeding K.cut (n / 2) B A.verifierCalls
    (fsVerifierCalls n) hVA
  rw [A.romExperiment_eq_logged2, prEvent_map, fsRomError, add_zero]
  refine (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add (h1.trans (le_of_eq ?_)) h3))
  · rintro w ⟨hacc, hrp, hno⟩
    dsimp only at hacc hrp hno ⊢
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨hn1, hn3, hn3'⟩ := hne
    have hf : ¬ Fail (A.seeding.toSeeds hσ) w.2.2 := fun h ↦ hn1 ⟨hacc, Or.inl h⟩
    have hv : Rom.verify (lookH w.2.2) (lookF w.2.2) (A.seeding.toSeed w.1.1.1)
        (A.program w.1.1.1) w.1.1.2 = some true := by
      by_contra h
      exact hn1 ⟨hacc, Or.inr (Or.inl h)⟩
    have hG : K.Good w.1.1.1 (extractedHistory (lookH w.2.2) (lookF w.2.2)
        (A.seeding.toSeed w.1.1.1) (A.program w.1.1.1) w.1.1.2) := by
      by_contra h
      exact hn1 ⟨hacc, Or.inr (Or.inr h)⟩
    have hpre : w.1.2 <+: w.2.2 := not_not.mp hn3
    obtain ⟨t, ht, hrel⟩ := K.cutExtract_valid (hres _).cost (hres _).rows hf hpre hv hG
      (fun seed hseed ↦ by
        have hrp : (((A.seeding.toSeed w.1.1.1).run (lookH w.1.2) (lookF w.1.2)).bind fun seed ↦
            replayU (lookF w.1.2) (K.cut w.1.1.1) (startState w.1.1.2 seed)).isSome = true := by
          rw [← Seeding.seedOn_eq]
          exact hrp
        rcases hs₀ : (A.seeding.toSeed w.1.1.1).run (lookH w.1.2) (lookF w.1.2) with _ | seed₀
        · rw [hs₀] at hrp
          simp at hrp
        · obtain ⟨ℓ', hℓ'⟩ := hpre
          have h := A.seeding.seed_run_append hs₀ ℓ'
          rw [hℓ', hseed] at h
          cases h
          rw [hs₀] at hrp
          exact ⟨rfl, by simpa only [Option.bind_some] using hrp⟩) hn3'
      (Extraction.ExtractProofs.keysCover_supportKeys
        (Extraction.ExtractProofs.finite_of_keysCover (keysCover_lookH w.1.2)))
    exact hno ⟨t, ht, hrel⟩
  · rw [failBound]
    rfl

end
end Snark
