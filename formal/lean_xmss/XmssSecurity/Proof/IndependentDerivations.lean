module

public import XmssSecurity.Proof.DerivationRows
public import XmssSecurity.Proof.DerivationGame
import Common.PermutationTableHybrid
import XmssSecurity.SigningFailure.Window
import Common.SufCmaRpm
import Common.UniformBytes

/-!
# The forgery game with independently sampled derivations

The table of short derivation answers and the permutation used for all ordinary hashing and
adversarial calls are drawn independently. A permutation output with a disclosed derivation
answer still has 1456 undisclosed bits. The bound includes every signing and verification call.
-/

public section
namespace LeanXmss.DerivationTable
open LeanVM.Semantics HashSig HashSig.OverPermutation
open Rpm Rpm.PermutationCompletion Rpm.PermutationTable

private abbrev Tail := BitVec 112 × (Common.KRest × Common.KCap)

private def split : KeccakState ≃ LeanXmss.Digest × Tail :=
  LeanVM.RpmVcv.stateEquiv.trans ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Common.SufCma.digestBytesEquivBitVec.trans SigningFailure.splitOutput)
      (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

private theorem split_fst (u : KeccakState) : (split u).1 = digest u :=
  by
    rw [digest, stateOutput_eq]
    change (SigningFailure.splitOutput (Common.SufCma.digestBytesEquivBitVec (LeanVM.RpmVcv.stateEquiv u).1.1)).1 = _
    rw [LeanVM.RpmVcv.stateEquiv_apply]
    rfl

private theorem tail_card : Fintype.card Tail = 2^1456 := by
  have size (n : Nat) : Nat.card (Vector UInt8 n) = 2^(8*n) := Nat.card_eq_fintype_card.trans (card_bytes n)
  calc
    _ = Nat.card Tail := Nat.card_eq_fintype_card.symm
    _ = Nat.card (BitVec 112) * (Nat.card Common.KRest * Nat.card Common.KCap) := by rw [Nat.card_prod, Nat.card_prod]
    _ = 2^112 * (2^(8*104) * 2^(8*64)) := by
      rw [Nat.card_eq_fintype_card (α := BitVec 112), Fintype.card_bitVec, size, size]
    _ = _ := by rw [← pow_add, ← pow_add]

private theorem row_guess (u : KeccakState) :
    mean (fun s ↦ mark (∃ i, rowState s i = u)) ≤ 1/(2:Rat)^256 := by
  classical
  by_cases h : ∃ s i, rowState s i = u
  · obtain ⟨s,i,hi⟩ := h
    have unique (t : HashOutput) (ht : ∃ j, rowState t j = u) : t = s := by
      obtain ⟨j,hj⟩ := ht
      exact seed_eq_of_rowState_eq (hj.trans hi.symm)
    have point (t : HashOutput) : mark (∃ j, rowState t j = u) ≤ mark (t = s) := by
      by_cases ht : ∃ j, rowState t j = u
      · simp only [mark, ite_eq_left ht, ite_eq_left (unique t ht), le_refl]
      · simp [mark, ht]
        positivity
    apply (Rpm.PermutationProgramming.mean_mono point).trans
    rw [mean_single, show Fintype.card HashOutput = 2^256 from Fintype.card_bitVec _, Nat.cast_pow, Nat.cast_ofNat]
  · have empty (s : HashOutput) : ¬ ∃ i, rowState s i = u := fun hs ↦ h ⟨s, hs⟩
    simp only [mark, empty, ite_false, mean_const]
    positivity

/-- Winning probability when the honest derivation table is uniform and independent of the
shared permutation. The parameter in the table determines which chain and randomizer rows are read. -/
@[expose] noncomputable def independentWin (a : MasterSeed.Adversary) : Rat :=
  mean (fun π : Equiv.Perm KeccakState ↦ mean (fun d : Row → LeanXmss.Digest ↦
    Pr (game (fromRows d) π a) (· = true)))

private theorem row_losses :
    (Fintype.card Row : Rat) / Fintype.card Tail ≤ 1/2^814 ∧
    2*(Fintype.card Row : Rat)^2 / Fintype.card KeccakState ≤ 1/2^315 := by
  have m : (Fintype.card Row : Rat) ≤ 2^642 := by exact_mod_cast card_rows
  have whole : Fintype.card KeccakState = 2^1600 :=
    Nat.card_eq_fintype_card.symm.trans SigningFailure.card_keccakState
  rw [tail_card, whole, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · refine (div_le_div_of_nonneg_right m (by positivity)).trans ?_
    apply le_of_eq
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [one_mul, ← pow_add]
  · have sq := pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card Row) : (0:Rat) ≤ _) m 2
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by norm_num)) (by positivity)).trans ?_
    apply le_of_eq
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [one_mul, ← pow_mul, mul_assoc, ← pow_add, mul_comm 2, ← pow_succ]

private theorem add_row_losses (p : Rat) (Q : Nat) :
    p + Q * (1/2^256 + (Fintype.card Row : Rat) / Fintype.card Tail) +
      2 * (Fintype.card Row : Rat)^2 / Fintype.card KeccakState ≤
    p + Q * (1/2^256 + 1/2^814) + 1/2^315 :=
  add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right row_losses.1 _) (Nat.cast_nonneg Q)) _) row_losses.2

attribute [local irreducible] Row split digest independentWin

/-- The real byte-level forgery game reduces to the independent derivation table under the
direct permutation and lifetime signing budgets. The first loss accounts for the scheme seed
and its partially disclosed outputs. The final parenthesis accounts for the master seed. -/
theorem forgery_probability_le_independent_table (a : MasterSeed.Adversary) (q : Nat)
    (hd : ∀ pk, (a pk).QueryCostAtMost SufCma.adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost SufCma.signingRequestCost lifetime) :
    Pr (run (SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) <
      independentWin a +
      ((235*2^32-1 + (q + lifetime*(236*2^32) + 120) : Nat) : Rat) *
        (1/2^256 + 1/2^814) + 1/2^315 +
      (q * (1/2^256 + 1/2^1344) + 1/2^183) := by
  have bound := independent_table (H := HashOutput) (I := Row) (D := LeanXmss.Digest) (T := Tail)
    rowState rowState_injective (1/(2:Rat)^256) (by positivity) row_guess
    split (fun d ↦ program (fromRows d) a) _ (fun d ↦ program_cost _ a q lifetime hd hr)
  simp only [split_fst, ← values_eq_fromRows, program_interp] at bound
  have real := MasterSeed.forgery_probability_le_lifetime a q hd hr
  simp only [seeded_eq_game] at real
  rw [mean_comm (α := Equiv.Perm KeccakState) (β := HashOutput)] at real
  apply real.trans_le
  apply add_le_add_left
  apply bound.trans
  unfold independentWin
  exact add_row_losses _ _

private theorem honest_seed_loss :
    ((235*2^32-1 + (lifetime*(236*2^32) + 120) : Nat) : Rat) *
      (1/2^256 + 1/2^814) + 1/2^315 + 1/2^183 ≤ 1/2^182 := by
  have eps (u v : Nat) (h : u ≤ v) : 1/(2:Rat)^v ≤ 1/2^u :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by decide) h)
  have h : ((235*2^32-1 + (lifetime*(236*2^32) + 120) : Nat) : Rat) ≤ 2^72 := by
    exact_mod_cast (show 235*2^32-1 + (lifetime*(236*2^32) + 120) ≤ 2^72 by decide)
  have perCall := add_le_add_right (eps 257 814 (by decide)) (1 / (2 : Rat)^256)
  have work := mul_le_mul h perCall (by positivity) (by positivity)
  refine (add_le_add_left (add_le_add work (eps 185 315 (by decide))) _).trans ?_
  rw [show (2:Rat)^256 = 2^72 * 2^184 by rw [← pow_add],
    show (2:Rat)^257 = 2^72 * (2^184 * 2) by rw [← pow_succ, ← pow_add]]
  rw [show (2:Rat)^185 = 2^182 * 2 * 2 * 2 by repeat rw [← pow_succ],
    show (2:Rat)^184 = 2^182 * 2 * 2 by repeat rw [← pow_succ],
    show (2:Rat)^183 = 2^182 * 2 by rw [← pow_succ]]
  field_simp
  ring_nf
  exact le_rfl

/-- With at most one lifetime of signing requests, honest operations contribute at most
`2⁻¹⁸²` to the two seed comparisons. The remaining loss scales with direct queries. -/
theorem forgery_probability_le_independent_table_direct_cost (a : MasterSeed.Adversary) (q : Nat)
    (hd : ∀ pk, (a pk).QueryCostAtMost SufCma.adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost SufCma.signingRequestCost lifetime) :
    Pr (run (SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) <
      independentWin a + q * (1/2^255 + 1/2^814 + 1/2^1344) + 1/2^182 := by
  apply (forgery_probability_le_independent_table a q hd hr).trans_le
  let honestCalls := 235*2^32-1 + (lifetime*(236*2^32) + 120)
  rw [show 235*2^32-1+(q+lifetime*(236*2^32)+120) = q+honestCalls by dsimp [honestCalls]; omega, Nat.cast_add]
  have eq : 1/(2:Rat)^255 = 1/2^256 + 1/2^256 := by
    rw [show (2 : Rat)^256 = 2^255 * 2 from pow_succ _ _]
    field_simp
    ring
  rw [eq]
  let variableLoss : Rat := q * (1/2^256 + 1/2^256 + 1/2^814 + 1/2^1344)
  calc
    _ = (independentWin a + variableLoss) +
        ((honestCalls : Rat) * (1/2^256 + 1/2^814) + 1/2^315 + 1/2^183) := by
          have distribute (w x h u v r k j : Rat) :
              w + (x+h)*(u+v) + k + (x*(u+r)+j) =
              (w + x*(u+u+v+r)) + (h*(u+v)+k+j) := by ring
          exact distribute _ _ _ _ _ _ _ _
    _ ≤ _ := add_le_add_right honest_seed_loss _

end LeanXmss.DerivationTable
