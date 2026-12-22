/-
  LeanVM.Guest.Budget.PcsLeafWords

  The exact words of the leanPCS opening's leaves whose placed completeness counts them before a
  memory exists, within the bounds those leaves have in the shapes.
-/

module

public import LeanVM.Guest.Budget.PcsCount
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# Leaves' exact words within their certificates'

A placed completeness bounds its function's words before any memory exists, by the exact count
of its frames and `HeapBuf`s. The node above it sums its callees' bounds to its shape's
(`Budget.Shp.eval`), where a leaf is its words certificate's bound. `leafWordsOf fs` lists the
leaves' exact counts over the frame sizes `fs`, each a constant and a slope in one argument's
exponent (`Budget.LeafWords`). The kernel compares the list with the certificates once
(`leafWords_ok`), and `leafWords_le` gives each entry its bound: a package whose leaf has outputs
adds its entry to the list and reads that.

The entries: `pcs_fold_rounds__L{bits}` (`foldEntry`, with `foldRounds_words_le` in the form of
its frames), `pcs_closing__L{yr}` (`closingEntry`, `closing_words_le`), `pcs_power`
(`power_words_le`), `pcs_cap_hints__L{depth}` (`capHintsEntry`, `capHints_words_le`).
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.Data LeanVM.Guest.Budget

@[expose] public section

/-- `PAIR_SLOTS`: the cells a fold round's record takes of the chain. -/
abbrev pairSlots : ℕ := guest_const% PAIR_SLOTS

/-- **The fold rounds at `b` bits**, the arm `b` of `pcsFoldArms` with its loop: from one round
on, its frame, a record of the chain and the loop's frame once (the last call's tail is at most
it), and a record, a loop frame and, at zero bits, `plain_round`'s frame a round. -/
noncomputable def foldEntry (fs : FnId → ℕ) (b : ℕ) : LeafWords :=
  ⟨pcsFoldArms.getD b 0, some 5, 1,
    fs (pcsFoldArms.getD b 0) + pairSlots + fs (pcsFoldLoops.getD b 0),
    pairSlots + fs (pcsFoldLoops.getD b 0) +
      bif Nat.beq b 0 then fs fn_idx% «plain_round» else 0⟩

/-- **The closing rounds of `i + 1` variables**, the arm `i` of `pcsClosingArms`: its frame and
`plain_round`'s a round. -/
noncomputable def closingEntry (fs : FnId → ℕ) (i : ℕ) : LeafWords :=
  ⟨pcsClosingArms.getD i 0, none, 0,
    fs (pcsClosingArms.getD i 0) + (i + 1) * fs fn_idx% «plain_round», 0⟩

/-- **`pcs_power`**: its frame. -/
noncomputable def powerEntry (fs : FnId → ℕ) : LeafWords :=
  ⟨fn_idx% «pcs_power», none, 0, fs fn_idx% «pcs_power», 0⟩

/-- **The cap's buffers and hints at the depth `j + PCS_CAP_MIN`**, the arm `j` of
`pcsCapHintsArms`: its frame, and the cap's and its flags' buffers, six words and two a leaf. -/
noncomputable def capHintsEntry (fs : FnId → ℕ) (j : ℕ) : LeafWords :=
  ⟨pcsCapHintsArms.getD j 0, none, 0,
    fs (pcsCapHintsArms.getD j 0) + 8 * 2 ^ (j + B1.Pcs.pcsCapMin), 0⟩

/-- **The leaves' exact words** over the frame sizes `fs`. -/
noncomputable def leafWordsOf (fs : FnId → ℕ) : List LeafWords :=
  (List.range 17).map (foldEntry fs) ++ ((List.range 5).map (closingEntry fs) ++
    (powerEntry fs :: (List.range 6).map (capHintsEntry fs)))

/-- Every entry's constant and slope are at most its words certificate's. -/
theorem leafWords_ok : (leafWordsOf fsFast).all (LeafWords.ok wcertFast) = true := by
  decide +kernel

/-- **A listed leaf's exact words are at most its bound in a shape.** -/
theorem leafWords_le {e : LeafWords} (he : e ∈ leafWordsOf B2C.fs) {n : ℕ} (hlo : e.lo ≤ n)
    (hn : n < 2 ^ 64 - 1) :
    ∃ v, (e.shp n).eval true wcertOf B2C.fs = some v ∧ e.c + e.s * n ≤ v := by
  have h := leafWords_ok
  rw [fsFast_eq, wcertFast_eq] at h
  exact LeafWords.le (List.all_eq_true.mp h e he) true B2C.fs hlo hn

/-- **The fold rounds' exact words within their leaf's bound**: `n ≥ 1` rounds at `b` bits. -/
theorem foldRounds_words_le {b n : ℕ} (hb : b < 17) (h1 : 1 ≤ n) (hn : n < 2 ^ 64 - 1) :
    ∃ v, (Shp.leaf (pcsFoldArms.getD b 0) [(5, n)]).eval true wcertOf B2C.fs = some v ∧
      B2C.fs (pcsFoldArms.getD b 0) + pairSlots * (n + 1) +
          n * (B2C.fs (pcsFoldLoops.getD b 0) +
            if b = 0 then B2C.fs fn_idx% «plain_round» else 0) +
          B2C.fs (tailKey (pcsFoldLoops.getD b 0)) ≤ v := by
  obtain ⟨v, hv, hle⟩ := leafWords_le (e := foldEntry B2C.fs b)
    (List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)) (n := n) h1 hn
  refine ⟨v, hv, ?_⟩
  have ht := B2C.fs_tailKey_le (pcsFoldLoops.getD b 0)
  have hpr : (bif Nat.beq b 0 then B2C.fs fn_idx% «plain_round» else 0) =
      if b = 0 then B2C.fs fn_idx% «plain_round» else 0 := by
    cases b <;> rfl
  simp only [foldEntry, pairSlots, hpr] at hle ⊢
  generalize (if b = 0 then B2C.fs fn_idx% «plain_round» else 0) = pr at hle ⊢
  generalize B2C.fs (tailKey (pcsFoldLoops.getD b 0)) = tl at ht ⊢
  generalize B2C.fs (pcsFoldLoops.getD b 0) = fl at hle ht ⊢
  rw [Nat.add_mul, Nat.add_mul] at hle
  rw [Nat.mul_add n fl pr, Nat.mul_comm n fl, Nat.mul_comm n pr]
  omega

/-- **The closing rounds' exact words within their leaf's bound**, at `i + 1` variables. -/
theorem closing_words_le {i : ℕ} (hi : i < 5) :
    ∃ v, (Shp.leaf (pcsClosingArms.getD i 0) []).eval true wcertOf B2C.fs = some v ∧
      B2C.fs (pcsClosingArms.getD i 0) + (i + 1) * B2C.fs fn_idx% «plain_round» ≤ v := by
  obtain ⟨v, hv, hle⟩ := leafWords_le (e := closingEntry B2C.fs i)
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))) (n := 0) (Nat.le_refl _) (by decide)
  exact ⟨v, hv, by simpa only [closingEntry, Nat.zero_mul, Nat.add_zero] using hle⟩

/-- **`pcs_power`'s frame within its leaf's bound.** -/
theorem power_words_le :
    ∃ v, (Shp.leaf fn_idx% «pcs_power» []).eval true wcertOf B2C.fs = some v ∧
      B2C.fs fn_idx% «pcs_power» ≤ v := by
  obtain ⟨v, hv, hle⟩ := leafWords_le (e := powerEntry B2C.fs)
    (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) (n := 0)
    (Nat.le_refl _) (by decide)
  exact ⟨v, hv, by simpa only [powerEntry, Nat.zero_mul, Nat.add_zero] using hle⟩

/-- **The cap's buffers and hints within their leaf's bound**, at the depth `j + PCS_CAP_MIN`. -/
theorem capHints_words_le {j : ℕ} (hj : j < 6) :
    ∃ v, (Shp.leaf (pcsCapHintsArms.getD j 0) []).eval true wcertOf B2C.fs = some v ∧
      B2C.fs (pcsCapHintsArms.getD j 0) + 8 * 2 ^ (j + B1.Pcs.pcsCapMin) ≤ v := by
  obtain ⟨v, hv, hle⟩ := leafWords_le (e := capHintsEntry B2C.fs j)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))) (n := 0) (Nat.le_refl _) (by decide)
  exact ⟨v, hv, by simpa only [capHintsEntry, Nat.zero_mul, Nat.add_zero] using hle⟩

end
end LeanVM.Guest.Count
