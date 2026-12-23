/-
  LeanVM.Guest.CoreMode.Fam.PcsGluedXpre

  `pcs_glued`'s runs exempt at entry are cells of its semantic entry set.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsGluedDefs
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits

/-!
# `pcs_glued`: the runs it reads at loaded counts

`pcs_glued` loads the queries' and the out-of-domain point's pointers from the level's record and
three counts from its shape row. The runs its callees read through them are over those five words,
its ghost slots `5` to `9` after its five parameters (`fn/pcs_glued.py`'s `SEM_XPRE`): the queries'
positions and folds by strands of `RES_BATCH` below `qb`'s exponent and one more strand below
`qr`'s, and, below `mu_g`'s exponent, the out-of-domain point and the coordinates at `pts` and
`pts1`.

* `gluedVg`: the five loaded words, as values of its body;
* `gluedXpre`: the test of such a run;
* `glued_xpre`: at words that are the record's and the row's, with `qb`, `qr` the quotient and the
  rest of the queries' count by `RES_BATCH`, a cell of such a run is one of `gluedEntry`.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The body values `pcs_glued`'s ghost words are** (`CoreMode.vgK`), in the ghost slots' order:
the queries' pointer and the out-of-domain point's, loaded through `lv`, then `mu_g`, `qb` and `qr`,
loaded through `ls`. -/
def gluedVg : List ℕ := [5, 9, 11, 12, 13]

/-- **A run `pcs_glued` may have exempt at entry**, over its parameters' slots and the ghost slots
`5` (the queries' pointer), `6` (the out-of-domain point's), `7` (`mu_g`), `8` (`qb`), `9` (`qr`).
-/
def gluedXpre (q : CRun) : Bool :=
  q.lo.eqK (.num 0) &&
    ((Nat.beq q.stride pcsResBatch && q.hi.eqK (.val 8) && basesEqK q.base.bases [(5, 1)] &&
        (Nat.blt q.base.off pcsResBatch ||
          (Nat.ble qFold q.base.off && Nat.blt q.base.off (qFold + pcsResBatch)))) ||
      (Nat.beq q.stride 1 && q.hi.eqK (.val 9) && basesEqK q.base.bases
          [(5, 1), (8, pcsResBatch)] &&
        (Nat.beq q.base.off 0 || Nat.beq q.base.off qFold)) ||
      (Nat.beq q.stride 1 && q.hi.eqK (.val 7) && Nat.beq q.base.off 0 &&
        (basesEqK q.base.bases [(6, 1)] || basesEqK q.base.bases
            [(2, 1)] || basesEqK q.base.bases [(3, 1)])))

end

public section

/-- The cell `a + b` behind a pointer, as a run names it. -/
theorem limb_cell (p : E) (a b : ℕ) :
    (p * ofK (addressOfIndex a) * ofK (addressOfIndex b)).limb 0 = p.limb 0 *
        addressOfIndex (a + b) := by
  rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex,
      addressOfIndex, ← pow_add]

theorem addr_add (a b : ℕ) : addressOfIndex a * addressOfIndex b = addressOfIndex (a + b) := by
  rw [addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]

/-- The exponent of a slot's word `g^n`. -/
theorem rep_slot {ws : ℕ → E} {k n y : ℕ} (hn : n < 2 ^ 32) (hk : ws k = gen ^ n)
    (h : rep ((idxC (.val k)).valW ws) = some y) : y = n := by
  have h' : rep ((baseC k).valW ws) = some y := h
  rw [valW_baseC, hk, gen_pow_eq_ofK, rep_of (lt_trans hn (by decide)), Option.some.injEq] at h'
  exact h'.symm

/-- **A cell of a run exempt at `pcs_glued`'s entry is one of its entry set**, at slot words that
are the level's: the pointers behind `lv`, the counts of the row `ls`, `qb` and `qr` the queries'
count over `RES_BATCH`. -/
theorem glued_xpre {rd : Reader} {ws : ℕ → E} {q ood : E} {n mu : ℕ}
    (h5 : ws 5 = q) (h6 : ws 6 = ood) (h7 : ws 7 = gen ^ mu) (h8 : ws 8 = gen ^ (n / pcsResBatch))
    (h9 : ws 9 = gen ^ (n % pcsResBatch))
    (hq : LoadHolds rd (ws 0) lvQueries q) (hood : LoadHolds rd (ws 0) lvOod ood)
    (hn : LoadHolds rd (ws 1) lsQ (gen ^ n)) (hmu : LoadHolds rd (ws 1) lsMu (gen ^ mu))
    (hn32 : n < 2 ^ 32) (hmu32 : mu < 2 ^ 32) {r : CRun} (hr : gluedXpre r = true) {y : K}
    (hy : r.Set ws y) : gluedEntry rd [ws 0, ws 1, ws 2, ws 3] y := by
  have hB : pcsResBatch = 8 := rfl
  obtain ⟨⟨bs, off⟩, st, lo, hi⟩ := r
  simp only [gluedXpre, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, CIdx.eqK_iff,
      basesEqK_iff, Nat.ble_eq,
    Nat.blt_eq] at hr
  obtain ⟨rfl, hr⟩ := hr
  obtain ⟨ylo, yhi, j, -, hhi, -, hj, rfl⟩ := hy
  rcases hr with (⟨⟨⟨rfl, rfl⟩, rfl⟩, hoff⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, hoff⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩
  · -- a strand of the batches
    obtain rfl := rep_slot (lt_of_le_of_lt (Nat.div_le_self _ _) hn32) h8 hhi
    have hcell : (CCell.valW ws ⟨[(5, 1)], off⟩ * ofK (addressOfIndex (pcsResBatch * j))).limb 0 =
        q.limb 0 * addressOfIndex (off + pcsResBatch * j) := by
      simp only [CCell.valW, prodW, pow_one, mul_one]
      rw [h5, limb_cell]
    rw [hB] at hj hoff hcell
    refine .inl ⟨q, ood, n, mu, hq, hood, hn, hmu, hn32, hmu32, .inl ?_⟩
    rcases hoff with hoff | ⟨h1, h2⟩
    · exact .inl ⟨off + 8 * j, by omega, by rw [hB]; exact hcell⟩
    · refine .inr ⟨off - qFold + 8 * j, by omega, ?_⟩
      rw [foldAddr, show qFold + (off - qFold + 8 * j) = off + 8 * j by omega, hB]
      exact hcell
  · -- the strand of the rest
    obtain rfl := rep_slot (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)) h9 hhi
    have hcell :
        (CCell.valW ws ⟨[(5, 1), (8, pcsResBatch)], off⟩ * ofK (addressOfIndex (1 * j))).limb 0 =
        q.limb 0 * addressOfIndex (pcsResBatch * (n / pcsResBatch) + off + j) := by
      simp only [CCell.valW, prodW, pow_one, mul_one, one_mul]
      rw [h5, h8, ← pow_mul, gen_pow_eq_ofK, mul_assoc, ← ofK_mul, B1.limb0_mul_ofK,
          B1.limb0_mul_ofK,
        mul_assoc, addr_add, addr_add, Nat.mul_comm (n / pcsResBatch), ← Nat.add_assoc]
    rw [hB] at hj hcell
    refine .inl ⟨q, ood, n, mu, hq, hood, hn, hmu, hn32, hmu32, .inl ?_⟩
    rcases hoff with rfl | rfl
    · rw [Nat.add_zero] at hcell
      exact .inl ⟨8 * (n / 8) + j, by omega, by rw [hB]; exact hcell⟩
    · refine .inr ⟨8 * (n / 8) + j, by omega, ?_⟩
      rw [foldAddr, show qFold + (8 * (n / 8) + j) = 8 * (n / 8) + qFold + j by omega, hB]
      exact hcell
  · -- the out-of-domain point, and the coordinates at `pts` and `pts1`
    obtain rfl := rep_slot hmu32 h7 hhi
    have hcell : ∀ b, (CCell.valW ws ⟨[(b, 1)], 0⟩ * ofK (addressOfIndex (1 * j))).limb 0 =
        (ws b).limb 0 * addressOfIndex j := fun b ↦ by
      simp only [CCell.valW, prodW, pow_one, mul_one, one_mul]
      rw [limb_cell, Nat.zero_add]
    rcases hb with (rfl | rfl) | rfl
    · exact .inl ⟨q, ood, n, yhi, hq, hood, hn, hmu, hn32, hmu32, .inr ⟨j, hj, by rw [hcell, h6]⟩⟩
    · exact .inr ⟨yhi, hmu32, hmu, .inl ⟨j, hj, hcell 2⟩⟩
    · exact .inr ⟨yhi, hmu32, hmu, .inr ⟨j, hj, hcell 3⟩⟩

end

end LeanVM.Guest.CoreMode
