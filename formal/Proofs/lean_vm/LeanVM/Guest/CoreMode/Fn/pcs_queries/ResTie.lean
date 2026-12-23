/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.ResTie

  The loop's tie family, the count family and the last query's, sound (`tieFam_holds`,
  `countFam_holds`, `lastFam_holds`).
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
# The own families on a valuation

`tieFam`'s residual holds where a tie other than the first's has `xi = g^j`, `0 < j` (`htied`).
`countFam`'s holds where the count is `g^n` and the last query's word `g^(n - 1)`. `lastFam`'s holds
where the count is `g^n` and its product with the constant `g^(n - 1)`.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1.Pcs
open LeanVM.Protocol.Verifier (gen)

public section

/-- **`tieFam`'s residual holds** where, under a tie past the first's, the loop's counter is past
`1`. -/
theorem tieFam_holds {base w : ℕ} {fn : Fn} (_hbody : fn.body = pqLoopT base w fn.id) {σ : Val}
    (htied : ∀ c, 0 < c → c < 2 ^ 64 - 1 → σ pqTie = ofK (addressOfIndex c) → ∃ j, 0 < j ∧ j < 2 ^
        32 ∧ σ pqXi = gen ^ j)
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
      · have h1 : (idxC (.val (valf% «pcs_queries» «_loop0» "xi"))).valW (vw σ) =
          ofK (addressOfIndex j) := by
          simp only [idxC, baseC, CCell.valW, prodW, pow_one, mul_one]
          rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one,
            show vw σ (valf% «pcs_queries» «_loop0» "xi") = σ pqXi from rfl, hxi,
                Value.gen_pow_eq_ofK]
        rw [h1, rep_of (lt_trans hj (by decide))]
    | zero c => simp at hany
    | nonzero c => simp at hany
  · cases hx

/-- A value `g^k` read as an index. -/
private theorem rep_val {σ : Val} {v k : ℕ} (hv : σ (.n v) = gen ^ k) (hk : k < capE) :
    rep ((idxC (.val v)).valW (vw σ)) = some k := by
  have h : (idxC (.val v)).valW (vw σ) = ofK (addressOfIndex k) := by
    simp only [idxC, baseC, CCell.valW, prodW, pow_one, mul_one]
    rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, show vw σ v =
        σ (.n v) from rfl, hv,
      Value.gen_pow_eq_ofK]
  rw [h, rep_of hk]

/-- **`countFam`'s residual holds** where the count is `g^n` and the last query's word `g^(n - 1)`,
`1 ≤ n < countCap`. -/
theorem countFam_holds {ng nl : ℕ} {σ : Val} {n : ℕ} (hn1 : 1 ≤ n) (hn : n < 512)
    (hng : σ (.n ng) = gen ^ n) (hnl : σ (.n nl) = gen ^ (n - 1)) {x : CRes}
    (hx : countFam ng nl x = true) :
    x.Holds σ := by
  have hE : 1024 < capE := by decide
  have hres : ∀ r : CRes, countRes ng nl r = true → r.Holds σ := by
    intro r hr
    unfold countRes at hr
    split at hr
    · rename_i a b
      simp only [Bool.and_eq_true, Nat.beq_eq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨n - 1, n, rep_val hnl (by omega), rep_val hng (by omega), by omega⟩
    · rename_i a c
      simp only [Bool.and_eq_true, Nat.beq_eq, CCell.eqK_iff] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨n, n + 1, rep_val hng (by omega), ?_, by omega⟩
      have h : (idxC (.mono ⟨[(nl, 1)], countOff⟩)).valW (vw σ) = ofK (addressOfIndex (n + 1)) := by
        simp only [idxC, CCell.valW, prodW, pow_one, mul_one]
        rw [show vw σ nl = σ (.n nl) from rfl, hnl, ← Value.gen_pow_eq_ofK countOff, ← pow_add,
          ← Value.gen_pow_eq_ofK (n + 1), show n - 1 + countOff = n + 1 by unfold countOff; omega]
      rw [h, rep_of (by omega)]
    · rename_i a b
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hr
      obtain ⟨⟨rfl, hb⟩, hbE⟩ := hr
      unfold countCap at hb
      exact ⟨n - 1, b, rep_val hnl (by omega), rep_const hbE, by omega⟩
    · cases hr
  unfold countFam at hx
  split at hx
  · exact fun _ ↦ hres _ hx
  · exact hres _ hx

/-- **`lastFam`'s residual holds** where the count is `g^n`, `1 ≤ n < 512`, and its product with the
constant is `g^(n - 1)`. -/
theorem lastFam_holds {ng ci : ℕ} {σ : Val} {n : ℕ} (hn1 : 1 ≤ n) (hn : n < 512)
    (hng : σ (.n ng) = gen ^ n) (hmul : σ (.n ng) * σ (.n ci) = gen ^ (n - 1)) {x : CRes}
    (hx : lastFam ng ci x = true) : x.Holds σ := by
  have hE : 1024 < capE := by decide
  have hres : ∀ r : CRes, lastRes ng ci r = true → r.Holds σ := by
    intro r hr
    unfold lastRes at hr
    split at hr
    · rename_i a b
      simp only [Bool.and_eq_true, CCell.eqK_iff] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have ha :
          (idxC (.mono ⟨[(ng, 1), (ci, 1)], lastOff⟩)).valW (vw σ) = ofK (addressOfIndex n) := by
        simp only [idxC, CCell.valW, prodW, pow_one, mul_one]
        rw [show vw σ ng * vw σ ci = gen ^ (n - 1) from hmul,
            ← Value.gen_pow_eq_ofK lastOff, ← pow_add,
          ← Value.gen_pow_eq_ofK n, show n - 1 + lastOff = n by unfold lastOff; omega]
      have hb : (idxC (.mono ⟨[(ng, 1)], lastOff⟩)).valW (vw σ) = ofK (addressOfIndex (n + 1)) := by
        simp only [idxC, CCell.valW, prodW, pow_one, mul_one]
        rw [show vw σ ng = σ (.n ng) from rfl, hng, ← Value.gen_pow_eq_ofK lastOff, ← pow_add,
          ← Value.gen_pow_eq_ofK (n + 1), show n + lastOff = n + 1 by unfold lastOff; omega]
      exact ⟨n, n + 1, by rw [ha, rep_of (by omega)], by rw [hb, rep_of (by omega)], by omega⟩
    · cases hr
  unfold lastFam at hx
  split at hx
  · exact fun _ ↦ hres _ hx
  · exact hres _ hx

end

end LeanVM.Guest.CoreMode.Own.pcs_queries
