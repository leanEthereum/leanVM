/-
  Zkvm.PcsBridge.StackedWhirPaper

  Stacked WHIR as a polynomial commitment scheme in WHIR's sense
  (`Compiler.PolyCommitment.PaperSound`): its candidates list decoded, its opening round-by-round
  sound for the proximity claim, by pcs's contract.
-/

module

public import Snark.Compiler.Paper.Sound
public import Zkvm.PcsBridge.StackedWhir
import Zkvm.EndToEnd.Sound.Moves
import Pcs.Verifier.Phases
public import Pcs.Whir.Sound.Weights

/-!
# Stacked WHIR in WHIR's sense

* `stackedDecoder thr`: the list decoder, the candidates at the threshold
  (`Candidates μ R (thr μ R)`) listed (finitely many at admissible sizes, pcs's
  `candidates_finite`).
* `stackedWhir_paperSound`: where pcs's contract holds (`StackedOpeningSoundWith thr listMax ext`),
  stacked WHIR is a scheme in WHIR's sense with that decoder: the list bound is the contract's
  `card_candidates_le`; the opening's round-by-round soundness is its contract for every candidate
  bad (`PolyCommitment.paperSound_of_sound`), with errors `(J − 1)·L/|E|` on the batching
  challenge (`eBatchOf`, drawn in the compiled verifier's round before the opening) and
  `εmsg = 2^-125` on every other round after its proof of work; the opening draws the batching
  challenge before anything else (`verifyStackedOpening_samples`) and grinds at most `64` bits
  (`moves_verifyStackedOpening_le`).
* `stackedWhir_batch_le`: the batching challenge's error, under the grind it shares with the
  round before the opening (`Whir.batchGrindingBits`), is within `εmsg` (pcs's `lambda_row`).
-/

namespace LeanVM.Protocol.Pcs

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Sound (eBatchOf discount_le moves_verifyStackedOpening_le
  after_bind_ret)
open scoped ENNReal

@[expose] public section

open Classical in
/-- **Stacked WHIR's list decoder** at the threshold `thr`: the candidates of the word, listed. -/
noncomputable def stackedDecoder (thr : ℕ → ℕ → ℕ) : Compiler.ListDecoder := fun μ R W ↦
  if h : (Candidates μ R (thr μ R) W).Finite then h.toFinset.toList else []

variable {thr listMax : ℕ → ℕ → ℕ} {ext : OpeningExtractor}

theorem stackedDecoder_decodes (hs : StackedOpeningSoundWith thr listMax ext) :
    (stackedWhir thr listMax ext).ListDecodes (stackedDecoder thr) := by
  intro μ R hadm W q
  have hf := hs.candidates_finite W hadm
  simp only [stackedDecoder]
  rw [dite_eq_left hf]
  simp only [Finset.mem_toList, Set.Finite.mem_toFinset]
  rfl

/-- **The stacked opening draws a challenge before it accepts**: the batching challenge. -/
theorem verifyStackedOpening_samples {μ R : ℕ} {claims : List StackClaim} {l : List Ev}
    (h : (verifyStackedOpening μ R claims).after l = some (.ret ())) : ∃ c, Ev.sample c ∈ l := by
  rw [verifyStackedOpening_nf] at h
  obtain ⟨_, l₁, l₂, rfl, -, h2⟩ := after_bind_ret h
  obtain ⟨c, m₁, m₂, rfl, h3, -⟩ := after_bind_ret h2
  obtain rfl := Compiler.sampleChallenge_after_ret h3
  exact ⟨c, by simp⟩

/-- **The stacked opening grinds at most `64` bits.** -/
theorem verifyStackedOpening_grind_le {μ R : ℕ} {claims : List StackClaim} {l : List Ev} {b : ℕ}
    {k : VerifierProgram Unit} (h : (verifyStackedOpening μ R claims).after l = some (.grind b k)) :
    b ≤ 64 :=
  ((moves_verifyStackedOpening_le (B := 64) (by decide) μ R claims).after h).1

/-- **Stacked WHIR is a scheme in WHIR's sense** where pcs's soundness contract holds. -/
theorem stackedWhir_paperSound (hs : StackedOpeningSoundWith thr listMax ext) :
    (stackedWhir thr listMax ext).PaperSound (stackedDecoder thr) :=
  Compiler.PolyCommitment.paperSound_of_sound (stackedWhir_sound hs) (stackedDecoder_decodes hs)
    (fun _ _ _ h ↦ verifyStackedOpening_samples h) fun _ _ _ _ _ h ↦ verifyStackedOpening_grind_le h

/-- **The batching challenge's error** for at most `maxStackedClaims` claims, discounted by the
grind before it (`Whir.batchGrindingBits`), is within `εmsg`. -/
theorem stackedWhir_batch_le (hs : StackedOpeningSoundWith thr listMax ext) {μ R J : ℕ}
    (hadm : Whir.Admissible μ R) (hJ : J ≤ maxStackedClaims) :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.batchGrindingBits * eBatchOf J (listMax μ R) ≤ εmsg :=
  discount_le _ _ (le_trans (Nat.mul_le_mul_right _ (by omega)) (hs.lambda_row hadm))

end
end LeanVM.Protocol.Pcs
