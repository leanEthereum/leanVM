/-
  LeanVM.Guest.Budget.ClaimLoopWords

  The exact words of an iteration of `lean_pcs_claim`'s two loops, within what their words certificates
  count an iteration.
-/

module

public import LeanVM.Guest.Budget.LeanPcsHashWords

/-!
# The claim's loops' words

`lean_pcs_claim`'s two loops are loops of the shapes (`Budget/LeanPcsShape.lean`, `claimShp`), placed by
hand: their completeness counts their words before a memory exists. A run of `n` iterations takes
`n` times an iteration's words (the loop's frame and its callee's words) and the frame of the call
not entered. The shape's bound is `n` times the certificate's words an iteration and the loop's
frame (`Budget.Shp.eval`).

* `LoopWords`, `LoopWords.ok`, `LoopWords.le`: a loop's exact words an iteration, the comparison
  with its certificate, and the run's words within the shape's bound.
* `claimLoopWords`: the two loops' counts. The kernel compares them with the certificates once
  (`claimLoopWords_ok`).
* `claimLoop0_words_le`, `claimLoop1_words_le`: each run's words are at most its loop's bound in
  a shape.
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest
open LeanVM.Guest.Data LeanVM.Guest.Budget

@[expose] public section

/-- **A loop's exact words an iteration**, to compare with its certificate's: the loop helper and
the count. -/
structure LoopWords where
  f : FnId
  k : ℕ

/-- The certificate counts every iteration alike and ends at the loop's argument `1`, and the
exact count is within the certificate's. -/
def LoopWords.ok (cert : FnId → Cert) (e : LoopWords) : Bool :=
  isPlainLoop (cert e.f) && Nat.ble e.k (loopK (cert e.f))

/-- **A loop's run's exact words are at most its bound in a shape**: `e - a` iterations and a
frame of the call not entered, at most the loop's. -/
theorem LoopWords.le {cert : FnId → Cert} {w : LoopWords} (h : w.ok cert = true) (ω : FnId → ℕ)
    {a e t : ℕ} (hae : a < e) (he : e < 2 ^ 64 - 1) (ht : t ≤ ω w.f) :
    ∃ v, (Shp.loop w.f a e).eval true cert ω = some v ∧ (e - a) * w.k + t ≤ v := by
  simp only [LoopWords.ok, Bool.and_eq_true, Nat.ble_eq] at h
  refine ⟨_, by rw [Shp.eval, loopEval_plain h.1 hae he]; rfl, ?_⟩
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h.2) ht

/-- **The claim's loops' exact words an iteration** over the frame sizes `fs`: the pairs' loop's
frame and `lean_pcs_pair`'s words (its frame and two of `lean_pcs_element`'s); the points' loop's frame and
`lean_pcs_ood_coordinate`'s words (its frame and three of `lean_pcs_reverse`'s). -/
noncomputable def claimLoopWords (fs : FnId → ℕ) : List LoopWords :=
  [⟨fn_idx% «lean_pcs_claim_loop0», fs fn_idx% «lean_pcs_claim_loop0» +
      (fs fn_idx% «lean_pcs_pair» + 2 * fs fn_idx% «lean_pcs_element»)⟩,
    ⟨fn_idx% «lean_pcs_claim_loop1», fs fn_idx% «lean_pcs_claim_loop1» +
      (fs fn_idx% «lean_pcs_ood_coordinate» + 3 * fs fn_idx% «lean_pcs_reverse»)⟩]

/-- Each loop's exact words an iteration are at most its words certificate's. -/
theorem claimLoopWords_ok : (claimLoopWords fsFast).all (LoopWords.ok wcertFast) = true := by
  decide +kernel

/-- **The pairs' loop's words over `p` pairs within its loop's bound.** -/
theorem claimLoop0_words_le {p : ℕ} (hp0 : 0 < p) (hp : p < 2 ^ 64 - 1) :
    ∃ v, (Shp.loop fn_idx% «lean_pcs_claim_loop0» 0 p).eval true wcertOf Deployed.fs = some v ∧
      p * (Deployed.fs fn_idx% «lean_pcs_claim_loop0» +
          (Deployed.fs fn_idx% «lean_pcs_pair» + 2 * Deployed.fs fn_idx% «lean_pcs_element»)) +
        Deployed.fs (tailKey fn_idx% «lean_pcs_claim_loop0») ≤ v := by
  have h := claimLoopWords_ok
  rw [fsFast_eq, wcertFast_eq] at h
  obtain ⟨v, hv, hle⟩ := LoopWords.le
    (w := ⟨fn_idx% «lean_pcs_claim_loop0», Deployed.fs fn_idx% «lean_pcs_claim_loop0» +
      (Deployed.fs fn_idx% «lean_pcs_pair» + 2 * Deployed.fs fn_idx% «lean_pcs_element»)⟩)
    (List.all_eq_true.mp h _ (by simp [claimLoopWords])) Deployed.fs hp0 hp (Deployed.fs_tailKey_le _)
  exact ⟨v, hv, by rwa [Nat.sub_zero] at hle⟩

/-- **The points' loop's words over `n` coordinates within its loop's bound.** -/
theorem claimLoop1_words_le {n : ℕ} (hn0 : 0 < n) (hn : n < 2 ^ 64 - 1) :
    ∃ v, (Shp.loop fn_idx% «lean_pcs_claim_loop1» 0 n).eval true wcertOf Deployed.fs = some v ∧
      n * (Deployed.fs fn_idx% «lean_pcs_claim_loop1» +
          (Deployed.fs fn_idx% «lean_pcs_ood_coordinate» + 3 * Deployed.fs fn_idx% «lean_pcs_reverse»)) +
        Deployed.fs (tailKey fn_idx% «lean_pcs_claim_loop1») ≤ v := by
  have h := claimLoopWords_ok
  rw [fsFast_eq, wcertFast_eq] at h
  obtain ⟨v, hv, hle⟩ := LoopWords.le
    (w := ⟨fn_idx% «lean_pcs_claim_loop1», Deployed.fs fn_idx% «lean_pcs_claim_loop1» +
      (Deployed.fs fn_idx% «lean_pcs_ood_coordinate» + 3 * Deployed.fs fn_idx% «lean_pcs_reverse»)⟩)
    (List.all_eq_true.mp h _ (by simp [claimLoopWords])) Deployed.fs hn0 hn (Deployed.fs_tailKey_le _)
  exact ⟨v, hv, by rwa [Nat.sub_zero] at hle⟩

end
end LeanVM.Guest.Count
