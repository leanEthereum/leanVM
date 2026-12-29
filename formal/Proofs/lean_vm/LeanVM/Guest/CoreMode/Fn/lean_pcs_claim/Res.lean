/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_claim.Res

  `lean_pcs_claim`'s own residual family, sound on a valuation with the size's words (`claimFam_holds`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_claim.Fam
public import LeanVM.Guest.CoreMode.HeapCSig
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Core.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_claim»

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_claim

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol.Verifier (gen)

public section

/-- The address `b` cells past a pointer moved one cell, the base times `g`. -/
private theorem limb_one (x : E) (b : ℕ) :
    (x * ofK Parameters.g * ofK (addressOfIndex b)).limb 0 = x.limb 0 * addressOfIndex (1 + b) := by
  rw [show Parameters.g = addressOfIndex 1 from (pow_one _).symm, B1.limb0_mul_addr_addr]

/-- **A residual of the family holds** at the size `n = 16 + r`: the selector `g^r`, the size's word
`g^n`, the pairs' bound `g^((n + 1) / 2)`, the parity's guard `0` exactly where `n` is even. For an
odd `n` the value's cell `point[n]` is the second element of the pair `n / 2`. -/
theorem claimFam_holds {σ : Val} {r : ℕ} (hr : r < 17)
    (eNsel : σ (.n (val% «lean_pcs_claim» "nsel")) = gen ^ r)
    (eNg : σ (.n (val% «lean_pcs_claim» "ng")) = gen ^ (16 + r))
    (ePairs : σ (.n (val% «lean_pcs_claim» "pairs_g")) = gen ^ ((16 + r + 1) / 2))
    (hpar : σ (.n (val% «lean_pcs_claim» "odd_test")) = 0 ↔ (16 + r) % 2 = 0) {x : CRes}
    (hx : claimFam x = true) : x.Holds σ := by
  have hE : 1024 < capE := by decide
  have hsize : ∀ q : CRes, sizeRes q = true → q.Holds σ := by
    intro q hq
    unfold sizeRes at hq
    split at hq
    · rename_i a b
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hq
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨r, 17, rep_val eNsel (by omega), rep_const (by omega), hr⟩
      · exact ⟨16 + r, 33, rep_val eNg (by omega), rep_const (by omega), by omega⟩
    · rename_i c b
      simp only [Bool.and_eq_true, CCell.eqK_iff, Nat.ble_eq, Nat.blt_eq] at hq
      obtain ⟨⟨rfl, hb⟩, hbE⟩ := hq
      have h : (idxC (.mono ⟨[(val% «lean_pcs_claim» "nsel", 1)], 16⟩)).valW (vw σ) =
          ofK (addressOfIndex (16 + r)) := by
        simp only [idxC, CCell.valW, prodW, pow_one, mul_one]
        rw [show vw σ (val% «lean_pcs_claim» "nsel") = σ (.n (val% «lean_pcs_claim» "nsel")) from rfl, eNsel,
            ← gen_pow_eq_ofK 16, ← pow_add,
            ← gen_pow_eq_ofK (16 + r),
          Nat.add_comm r 16]
      exact ⟨16 + r, b, by rw [h, rep_of (by omega)], rep_const hbE, by omega⟩
    · cases hq
  have hvalue :
      ∀ (g : List CCond) (q : CRes), valueRes g q = true → (∀ c ∈ g, c.Holds σ) → q.Holds σ := by
    intro g q hq hg
    unfold valueRes at hq
    split at hq
    · rename_i c run
      simp only [Bool.and_eq_true, CCell.eqK_iff, CRun.eqK_iff] at hq
      obtain ⟨⟨rfl, rfl⟩, hany⟩ := hq
      obtain ⟨cnd, hcnd, hc⟩ := List.any_eq_true.mp hany
      cases cnd with
      | nonzero v =>
        simp only [Nat.beq_eq] at hc
        subst hc
        have hne : σ (.n (val% «lean_pcs_claim» "odd_test")) ≠ 0 := hg _ hcnd
        have hodd : (16 + r) % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (16 + r) with h | h
          · exact absurd (hpar.mpr h) hne
          · exact h
        refine ⟨0, (16 + r + 1) / 2, (16 + r) / 2, rep_const (by omega), rep_val ePairs (by omega),
            Nat.zero_le _,
          by omega, ?_⟩
        simp only [valueCell, valueRun, CCell.addrW, CCell.valW, prodW, pow_one, mul_one]
        rw [show vw σ (val% «lean_pcs_claim» "nsel") = ofK (addressOfIndex r) from eNsel.trans
            (gen_pow_eq_ofK r),
          mul_comm (ofK (addressOfIndex r)), B1.limb0_mul_addr_addr, limb_one]
        congr 2
        omega
      | arm t c => simp at hc
      | zero c => simp at hc
    · cases hq
  unfold claimFam at hx
  split at hx
  · rename_i g q
    intro hg
    rcases Bool.or_eq_true_iff.mp hx with h | h
    · exact hsize _ h
    · exact hvalue g q h hg
  · exact hsize _ hx

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_claim
