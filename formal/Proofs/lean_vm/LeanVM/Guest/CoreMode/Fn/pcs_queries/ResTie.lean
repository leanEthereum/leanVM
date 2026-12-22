/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.ResTie

  The loop's tie family, sound (`tieFam_holds`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_queries.FamDefs
public import LeanVM.Guest.CoreMode.HeapCSig
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_queries__L_loop0

/-!
# The loop's tie family on a valuation

`tieFam`'s residual holds where a tie other than the first's has `xi = g^j`, `0 < j` (`htied`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1.Pcs
open LeanVM.Protocol.Verifier (gen)

public section

/-- **`tieFam`'s residual holds** where, under a tie past the first's, the loop's counter is past `1`. -/
theorem tieFam_holds {base w : ℕ} {fn : Fn} (_hbody : fn.body = pqLoopT base w fn.id) {σ : Val}
    (htied : ∀ c, 0 < c → c < 2 ^ 64 - 1 → σ pqTie = ofK (addressOfIndex c) → ∃ j, 0 < j ∧ j < 2 ^ 32 ∧ σ pqXi = gen ^ j)
    {x : CRes} (hx : tieFam fn x = true) : x.Holds σ := by
  unfold tieFam at hx
  split at hx
  · rename_i g v
    simp only [Bool.and_eq_true, Nat.beq_eq] at hx
    obtain ⟨rfl, hany⟩ := hx
    obtain ⟨cnd, hcnd, hany⟩ := List.any_eq_true.mp hany
    cases cnd with
    | arm t c =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hany
      obtain ⟨⟨rfl, hc⟩, hcE⟩ := hany
      intro hg
      obtain ⟨j, hj0, hj, hxi⟩ := htied c hc (lt_trans hcE (by decide)) (hg _ hcnd)
      refine ⟨0, j, ?_, ?_, hj0⟩
      · have h0 : (idxC (.num 0)).valW (vw σ) = ofK (addressOfIndex 0) := by
          simp only [idxC, CCell.valW, prodW, one_mul]
        rw [h0, rep_of (by decide)]
      · have h1 : (idxC (.val (valf% «pcs_queries» «_loop0» "xi"))).valW (vw σ) = ofK (addressOfIndex j) := by
          simp only [idxC, baseC, CCell.valW, prodW, pow_one, mul_one]
          rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one,
            show vw σ (valf% «pcs_queries» «_loop0» "xi") = σ pqXi from rfl, hxi, Value.gen_pow_eq_ofK]
        rw [h1, rep_of (lt_trans hj (by decide))]
    | zero c => simp at hany
    | nonzero c => simp at hany
  · cases hx

end

end LeanVM.Guest.CoreMode.Own.pcs_queries
