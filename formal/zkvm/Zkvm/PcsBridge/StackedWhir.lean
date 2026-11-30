/-
  Zkvm.PcsBridge.StackedWhir

  The stacked WHIR opening as a polynomial commitment scheme of the compiler
  (`Compiler.PolyCommitment`), sound and complete by pcs's contracts.
-/

module

public import Snark.Statement.Compiler.Iop
import Common.Field
import Pcs.Whir.Complete.Scheme
import Pcs.Whir.Complete.Encoding
import Pcs.Prover.Ntt
public import Pcs.Statement.Scheme

/-!
# Stacked WHIR as a polynomial commitment scheme

`Pcs.stackedWhir thr listMax ext` is the compiler's interface (`Compiler.PolyCommitment`) filled
with the stacked opening at the level-0 threshold `thr`, the list bound `listMax` and the opening
extractor `ext`: the commitment `commitStack`, one level-0 word of `2^(μ − 6 + R)` leaves of `2^6`
words; the opening `verifyStackedOpening` of at most `maxStackedClaims` claims; the honest word
`stackWordFast` and opening `openingByWeights`; the candidates `Candidates μ R (thr μ R)`; the lead
`(J − 1)·L/|E|` of the batching challenge (`eBatchOf`), the error `εmsg = 2^-125`, and the OOD
grind `oodGrindingBits = 15`.

* `stackedWhir_sound`: pcs's soundness contract (`StackedOpeningSoundWith thr listMax ext`) makes it
  sound. Its pooled relation and extraction are pcs's (`Pooled`, `ExtractsGood`, the root alone of
  level 0's shape being `ShapeOK₀`); the OOD row `C(L, 2)·μ ≤ 2^(15 + 3)` gives the OOD error
  within `2^-125` after its grind (`discount_le`) and below `1` (`div_card_lt_one`); at admissible
  sizes `commitStack` is one commitment of level 0's shape (`commitStack_eq`).
* `stackedWhir_complete`: pcs's completeness (`StackedOpeningComplete`) makes it complete, the
  honest word well shaped (`wellShaped_stackWord`).

The compiled verifier's out-of-domain sample at the WHIR grind is the verifier's `readOod`
(`readOod_eq_oodSample`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

@[expose] public section

/-! ## The error arithmetic -/

/-- **A message of error `N/|E|`, `N ≤ 2^(b+3)`, ground by `b` bits, is at most `2^-125`.** -/
theorem discount_le (b N : ℕ) (hN : N ≤ 2 ^ (b + 3)) :
    (2 : ℝ≥0∞)⁻¹ ^ b * ((N : ℝ≥0∞) / Fintype.card E) ≤ εmsg := by
  have hN' : (N : ℝ≥0∞) ≤ 2 ^ (b + 3) := by exact_mod_cast hN
  rw [Protocol.card_E, εmsg, securityBits, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ b * 2 ^ b = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  calc (2 : ℝ≥0∞)⁻¹ ^ b * ((N : ℝ≥0∞) / 2 ^ 128)
      ≤ (2 : ℝ≥0∞)⁻¹ ^ b * (2 ^ (b + 3) / 2 ^ 128) := by gcongr
    _ = (2 : ℝ≥0∞)⁻¹ ^ b * 2 ^ b * (2 ^ 3 / 2 ^ 128) := by
        rw [pow_add, mul_div_assoc, mul_assoc]
    _ = 2 ^ 3 / 2 ^ 128 := by rw [h2, one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ ^ 125 := by
        rw [show (2 : ℝ≥0∞) ^ 128 = 2 ^ 3 * 2 ^ 125 by rw [← pow_add],
          ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp),
          mul_comm ((2 : ℝ≥0∞) ^ 3)⁻¹, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),
          mul_one, ENNReal.inv_pow]

/-- An error `N/|E|` with `N ≤ 2^127` is below `1`. -/
theorem div_card_lt_one {N : ℕ} (hN : N ≤ 2 ^ 127) : (N : ℝ≥0∞) / Fintype.card E < 1 := by
  rw [Protocol.card_E, ENNReal.div_lt_iff (by simp) (by simp), one_mul]
  exact_mod_cast lt_of_le_of_lt hN (by norm_num)

/-- The batching lead grows with the number of claims. -/
theorem eBatchOf_mono {J J' : ℕ} (L : ℕ) (h : J ≤ J') : eBatchOf J L ≤ eBatchOf J' L := by
  unfold eBatchOf
  gcongr

/-- The root of level 0's shape has a word. -/
theorem firstWordC_of_shape {μ R : ℕ} {cs : List (ℕ × ℕ × Word)}
    (h : Whir.Sound.ShapeOK₀ μ R cs) : ∃ W, firstWordC cs = some W := by
  obtain ⟨-, W, hW, -⟩ := h
  exact ⟨W, by rw [firstWordC, List.head?_eq_getElem?, hW]; rfl⟩

end
end LeanVM.Protocol.EndToEnd.Sound

namespace LeanVM.Protocol.Pcs

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front (oodError)
open LeanVM.Protocol.EndToEnd.Sound (eBatchOf discount_le div_card_lt_one eBatchOf_mono)
open LeanVM.Prover (stackWordFast openingByWeights)

@[expose] public section

/-- **Stacked WHIR as a polynomial commitment scheme**, at the level-0 threshold `thr`, with the
list bound `listMax` and the opening extractor `ext`. -/
noncomputable def stackedWhir (thr listMax : ℕ → ℕ → ℕ) (ext : OpeningExtractor) :
    Compiler.PolyCommitment where
  Admissible := Whir.Admissible
  commit := commitStack
  rootShape μ R := (μ - laneBits + R, 2 ^ laneBits)
  opening := verifyStackedOpening
  maxClaims := maxStackedClaims
  word μ R q := stackWordFast μ R q.values.toArray
  honestOpening μ R q := openingByWeights μ R q.values.toArray
  cands μ R W := Candidates μ R (thr μ R) W
  listMax := listMax
  ext := ext
  lead μ R J := eBatchOf J (listMax μ R)
  err := εmsg
  oodGrind := Whir.oodGrindingBits

/-- The verifier's OOD sample is the compiler's at the WHIR grind. -/
theorem readOod_eq_oodSample (μ : ℕ) : readOod μ = Compiler.oodSample Whir.oodGrindingBits μ := rfl

/-- **At admissible sizes the stack's root is one commitment** of level 0's shape. -/
theorem commitStack_eq {μ R : ℕ} (hadm : Whir.Admissible μ R) :
    commitStack μ R = VerifierProgram.readCommitment (μ - laneBits + R) (2 ^ laneBits) := by
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hadm
  simp only [commitStack, hc, Verifier.liftOption, VerifierProgram.bind_eq,
    VerifierProgram.ret_bind, levelShape]

variable {thr listMax : ℕ → ℕ → ℕ} {ext : OpeningExtractor}

/-- **Stacked WHIR is sound** where pcs's soundness contract holds. -/
theorem stackedWhir_sound (hs : StackedOpeningSoundWith thr listMax ext) :
    (stackedWhir thr listMax ext).Sound where
  commit_eq := commitStack_eq
  cands_finite W hadm := hs.candidates_finite W hadm
  card_cands_le W hadm := hs.card_candidates_le W hadm
  ood_lt_one hadm := by
    unfold oodError
    exact div_card_lt_one ((hs.ood_row hadm).trans (Nat.pow_le_pow_right (by norm_num) (by decide)))
  ood_row hadm := by
    unfold oodError
    exact discount_le Whir.oodGrindingBits _ (hs.ood_row hadm)
  lead_mono h := eBatchOf_mono _ h
  opening hadm claims hcl hma Bad h₀ := hs.opening hadm claims hcl hma Bad h₀

/-- **Stacked WHIR is complete** where pcs's completeness holds. -/
theorem stackedWhir_complete (hc : StackedOpeningComplete) :
    (stackedWhir thr listMax ext).Complete where
  commit_eq := commitStack_eq
  word_wellShaped {μ R} hadm q := by
    change WellShaped (2 ^ laneBits) (stackWordFast μ R q.values.toArray)
    rw [LeanVM.Prover.Enc.stackWordFast_eq (hadm.2.1.trans (by decide)) R q]
    exact Whir.Complete.wellShaped_stackWord μ R q
  opening hadm q claims hl hh hm chal h hroot := (hc hadm q claims hl hh hm chal).2 h hroot

end
end LeanVM.Protocol.Pcs
