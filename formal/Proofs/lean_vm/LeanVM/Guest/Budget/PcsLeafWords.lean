/-
  LeanVM.Guest.Budget.PcsLeafWords

  The exact words of the leanPCS opening's leaves whose placed completeness counts them before a
  memory exists, within the bounds those leaves have in the shapes.
-/

module

public import LeanVM.Guest.Budget.PcsCount
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` and `param%` insert literals, so importers need not see the guest.
import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.LeanPcsOpenings

/-!
# Leaves' exact words within their certificates'

A placed completeness bounds its function's words before any memory exists, by the exact count
of its frames and `HeapBuf`s. The node above it sums its callees' bounds to its shape's
(`Budget.Shp.eval`), where a leaf is its words certificate's bound. `leafWordsOf fs` lists the
leaves' exact counts over the frame sizes `fs`, each a constant and a slope in one argument's
exponent (`Budget.LeafWords`). The kernel compares the list with the certificates once
(`leafWords_ok`), and `leafWords_le` gives each entry its bound: a proof whose leaf has outputs
adds its entry to the list and reads that.

The entries: `pcs_fold_rounds__L{bits}` (`foldEntry`, with `foldRounds_words_le` in the form of
its frames), `pcs_closing__L{yr}` (`closingEntry`, `closing_words_le`), `pcs_power`
(`power_words_le`).
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest
open LeanVM.Guest.Data LeanVM.Guest.Budget

@[expose] public section

/-- `PAIR_SLOTS`: the cells a fold round's record takes of the chain. -/
abbrev pairSlots : ℕ := guest_const% PAIR_SLOTS

/-- **The fold rounds at `b` bits**, the arm `b` of `pcsFoldArms` with its loop: from one round
on, its frame, a record of the chain and the loop's frame once (the last call's tail is at most
it), and a record, a loop frame and, at zero bits, `plain_round`'s frame a round. -/
noncomputable def foldEntry (fs : FnId → ℕ) (b : ℕ) : LeafWords :=
  ⟨pcsFoldArms.getD b 0, some (param% pcs_fold_rounds "rounds_g"), 1,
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

/-- **The leaves' exact words** over the frame sizes `fs`. -/
noncomputable def leafWordsOf (fs : FnId → ℕ) : List LeafWords :=
  (List.range 17).map (foldEntry fs) ++ ((List.range 5).map (closingEntry fs) ++
    [powerEntry fs])

/-- Every entry's constant and slope are at most its words certificate's. -/
theorem leafWords_ok : (leafWordsOf fsFast).all (LeafWords.ok wcertFast) = true := by
  decide +kernel

/-- **A listed leaf's exact words are at most its bound in a shape.** -/
theorem leafWords_le {e : LeafWords} (he : e ∈ leafWordsOf Deployed.fs) {n : ℕ} (hlo : e.lo ≤ n)
    (hn : n < 2 ^ 64 - 1) :
    ∃ v, (e.shp n).eval true wcertOf Deployed.fs = some v ∧ e.c + e.s * n ≤ v := by
  have h := leafWords_ok
  rw [fsFast_eq, wcertFast_eq] at h
  exact LeafWords.le (List.all_eq_true.mp h e he) true Deployed.fs hlo hn

/-- **The fold rounds' exact words within their leaf's bound**: `n ≥ 1` rounds at `b` bits. -/
theorem foldRounds_words_le {b n : ℕ} (hb : b < 17) (h1 : 1 ≤ n) (hn : n < 2 ^ 64 - 1) :
    ∃ v, (Shp.leaf (pcsFoldArms.getD b 0) [(param% pcs_fold_rounds "rounds_g", n)]).eval true
        wcertOf Deployed.fs = some v ∧
      Deployed.fs (pcsFoldArms.getD b 0) + pairSlots * (n + 1) +
          n * (Deployed.fs (pcsFoldLoops.getD b 0) +
            if b = 0 then Deployed.fs fn_idx% «plain_round» else 0) +
          Deployed.fs (tailKey (pcsFoldLoops.getD b 0)) ≤ v := by
  obtain ⟨v, hv, hle⟩ := leafWords_le (e := foldEntry Deployed.fs b)
    (List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)) (n := n) h1 hn
  refine ⟨v, hv, ?_⟩
  have ht := Deployed.fs_tailKey_le (pcsFoldLoops.getD b 0)
  have hpr : (bif Nat.beq b 0 then Deployed.fs fn_idx% «plain_round» else 0) =
      if b = 0 then Deployed.fs fn_idx% «plain_round» else 0 := by
    cases b <;> rfl
  simp only [foldEntry, pairSlots, hpr] at hle ⊢
  generalize (if b = 0 then Deployed.fs fn_idx% «plain_round» else 0) = pr at hle ⊢
  generalize Deployed.fs (tailKey (pcsFoldLoops.getD b 0)) = tl at ht ⊢
  generalize Deployed.fs (pcsFoldLoops.getD b 0) = fl at hle ht ⊢
  rw [Nat.add_mul, Nat.add_mul] at hle
  rw [Nat.mul_add n fl pr, Nat.mul_comm n fl, Nat.mul_comm n pr]
  omega

/-- **The closing rounds' exact words within their leaf's bound**, at `i + 1` variables. -/
theorem closing_words_le {i : ℕ} (hi : i < 5) :
    ∃ v, (Shp.leaf (pcsClosingArms.getD i 0) []).eval true wcertOf Deployed.fs = some v ∧
      Deployed.fs (pcsClosingArms.getD i 0) + (i + 1) * Deployed.fs fn_idx% «plain_round» ≤ v := by
  obtain ⟨v, hv, hle⟩ := leafWords_le (e := closingEntry Deployed.fs i)
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))) (n := 0) (Nat.le_refl _) (by decide)
  exact ⟨v, hv, by simpa only [closingEntry, Nat.zero_mul, Nat.add_zero] using hle⟩

/-- **`pcs_power`'s frame within its leaf's bound.** -/
theorem power_words_le :
    ∃ v, (Shp.leaf fn_idx% «pcs_power» []).eval true wcertOf Deployed.fs = some v ∧
      Deployed.fs fn_idx% «pcs_power» ≤ v := by
  obtain ⟨v, hv, hle⟩ := leafWords_le (e := powerEntry Deployed.fs)
    (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) (n := 0)
    (Nat.le_refl _) (by decide)
  exact ⟨v, hv, by simpa only [powerEntry, Nat.zero_mul, Nat.add_zero] using hle⟩

end
end LeanVM.Guest.Count
