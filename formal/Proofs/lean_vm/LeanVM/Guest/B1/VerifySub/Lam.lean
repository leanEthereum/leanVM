/-
  LeanVM.Guest.B1.VerifySub.Lam

  `verify_sub`'s batching challenge and the stacked opening's target.
-/

module

import LeanVM.Guest.B1.VerifySub.Lanes
import LeanVM.Guest.B1.VerifySub.Bus
public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.B1.VerifySub.Front
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»
import LeanVM.Guest.LitRef

/-!
# The batching

After `λ`'s squeeze, `vsLamT` walks the `vsBatched` claims the opening batches (the `N_CLAIMS`
claims but the `KECCAK` virtual columns', the slots from `Tables.virtAt` up to `Tables.virtEnd`;
`vsKept`): claim `j`'s value is read where `verify_tables` left it (`vsClaimAt`: `claim_pool` for
the bus's and the public input's, `col_eval_words` for the tables'), and the target accumulates
`λ^(i+1)·value`; then `λ^(vsBatched + 1)` times the out-of-domain value. `vsLamT_holds`: from the
state `S` whose cells `8 .. 12` are at `839`, `λ` is the squeeze of `S`, its permutation's run is a
run of the state after it, and the target is `dot (powers λ (vsBatched + 2))` of the ring switch's
target, the kept claims' values and the out-of-domain value.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-! ## `dot` and `powers` -/

theorem lam_foldl_add (l : List E) (a : E) : l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (0 + x), zero_add, add_assoc]

theorem lam_dot_cons (a x : E) (as xs : List E) : dot (a :: as) (x :: xs) = a * x + dot as xs := by
  simp only [dot, List.zipWith_cons_cons, List.foldl_cons, zero_add]
  rw [lam_foldl_add]

theorem lam_dot_append {as xs : List E} (h : as.length = xs.length) (bs ys : List E) :
    dot (as ++ bs) (xs ++ ys) = dot as xs + dot bs ys := by
  simp only [dot, List.zipWith_append h, List.foldl_append]
  rw [lam_foldl_add]

theorem lam_powersFrom_add (b : E) : ∀ (n m : ℕ) (acc : E),
    powersFrom acc b (n + m) = powersFrom acc b n ++ powersFrom (acc * b ^ n) b m
  | 0, m, acc => by simp [powersFrom]
  | n + 1, m, acc => by
    rw [show n + 1 + m = (n + m) + 1 by omega, powersFrom, powersFrom, lam_powersFrom_add b n m,
      List.cons_append, pow_succ', mul_assoc]

theorem lam_powersFrom_length (b : E) : ∀ (n : ℕ) (acc : E), (powersFrom acc b n).length = n
  | 0, _ => rfl
  | n + 1, acc => by rw [powersFrom, List.length_cons, lam_powersFrom_length b n]

theorem lam_dot_range (lam : E) (W : ℕ → E) : ∀ (k j : ℕ),
    dot (powersFrom (lam ^ (j + 1)) lam k) ((List.range' j k).map W) =
      ((List.range' j k).map fun i ↦ lam ^ (i + 1) * W i).sum
  | 0, j => by simp [dot, powersFrom]
  | k + 1, j => by
    rw [powersFrom, List.range'_succ, List.map_cons, List.map_cons, List.sum_cons, lam_dot_cons,
      ← pow_succ, lam_dot_range lam W k (j + 1)]

/-! ## The claims' values -/

/-- **Claim `j`'s value where `vsClaimAt` reads it.** -/
theorem claim_load {sc : List ColumnClaim} (hcl : sc.length = lit% Tables.nClaims)
    (hpool : ReadsAt rd (σ (.n (val% «verify_sub» "claim_pool"))) ((sc.take 5).map (·.value)))
    (hcew : ReadsAt rd (σ (.n (val% «verify_sub» "col_eval_words"))) (((sc.drop 5).take lit% Tables.nColEvals).map (·.value)))
    (hpi : ReadsAt rd (σ (.n (val% «verify_sub» "claim_pool")) * gen ^ lit% Tables.nPooled) ((sc.drop lit% Tables.nPooled).map (·.value))) :
    ∀ j < lit% Tables.nClaims, LoadHolds rd (σ (.n (vsClaimAt j).1)) (vsClaimAt j).2
      ((sc.map (·.value)).getD j 0) := by
  intro j hj
  rw [List.getD_eq_getElem _ _ (by simp [hcl]; omega), List.getElem_map]
  have e : vsClaimAt j = if 5 ≤ j ∧ j < lit% Tables.nPooled then (570, j - 5) else (6, j) := rfl
  rw [e]
  split_ifs with h
  · have := hcew (j - 5) (by simp [hcl]; omega)
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
      Nat.add_sub_of_le h.1] at this
    exact this
  · by_cases h5 : j < 5
    · have := hpool j (by simp [hcl]; omega)
      simp only [List.getElem_map, List.getElem_take] at this
      exact this
    · have := hpi (j - lit% Tables.nPooled) (by simp [hcl]; omega)
      rw [loadHolds_mul_gen_pow] at this
      simp only [List.getElem_map, List.getElem_drop,
        Nat.add_sub_of_le (show lit% Tables.nPooled ≤ j by omega)] at this
      exact this

/-! ## The target -/

theorem virtN_eq : Tables.virtN = lit% Tables.virtN := by decide +kernel

theorem vsBatched_eq : vsBatched = lit% vsBatched := by
  rw [vsBatched, virtN_eq]; decide

theorem vsKept_eq (i : ℕ) : vsKept i = if i < lit% Tables.virtAt then i else i + lit% Tables.virtN := by
  rw [vsKept, virtN_eq]

/-- The batching's steps from claim `j`. -/
theorem lam_chain {lam : E} {W : ℕ → E}
    (hW : ∀ i < lit% vsBatched, LoadHolds rd (σ (.n (vsClaimAt (vsKept i)).1)) (vsClaimAt (vsKept i)).2 (W i))
    (hl : σ (.n (val% «verify_sub» "challenge@22")) = lam) :
    ∀ (k j : ℕ) {nx : Prop} {T : E}, j + k ≤ lit% vsBatched → σ (.n (vsTg j)) = T →
      σ (.n (vsPw j)) = lam ^ (j + 1) →
      Stmt.HoldsList C rd σ ((List.range' j k).flatMap vsLamStep) nx kret →
      σ (.n (vsTg (j + k))) = T + ((List.range' j k).map fun i ↦ lam ^ (i + 1) * W i).sum ∧
        σ (.n (vsPw (j + k))) = lam ^ (j + k + 1) ∧ nx
  | 0, j, _, _, _, hT, hP, h => ⟨by simp [hT], by simp [hP], h⟩
  | k + 1, j, _, T, hjk, hT, hP, h => by
    rw [List.range'_succ, List.flatMap_cons, holdsList_append] at h
    obtain ⟨l0, m1, a2, m3, h⟩ := h
    simp only [Atom.Holds] at l0 m1 a2 m3
    have hv := loadHolds_unique l0 (hW j (by omega))
    have hT' : σ (.n (vsTg (j + 1))) = T + lam ^ (j + 1) * W j := by
      rw [show vsTg (j + 1) = 1381 + 4 * j by simp only [vsTg, Nat.add_one_ne_zero, ↓reduceIte]; omega,
        a2, m1, hT, hP, hv]
    have hP' : σ (.n (vsPw (j + 1))) = lam ^ (j + 1 + 1) := by
      rw [show vsPw (j + 1) = 1382 + 4 * j by simp only [vsPw, Nat.add_one_ne_zero, ↓reduceIte]; omega,
        m3, hP, hl, ← pow_succ]
    obtain ⟨e1, e2, hn⟩ := lam_chain hW hl k (j + 1) (by omega) hT' hP' h
    refine ⟨?_, ?_, hn⟩
    · rw [show j + (k + 1) = j + 1 + k by omega, e1, List.range'_succ, List.map_cons, List.sum_cons,
        add_assoc]
    · rw [show j + (k + 1) = j + 1 + k by omega, e2]

set_option linter.constructorNameAsVariable false in
/-- **The batching challenge and the target**: `λ` the squeeze of the state `S` whose cells
`8 .. 12` are at `839`, its permutation's run a run of the state after it, and the target
`dot (powers λ (vsBatched + 2))` of the ring switch's target, the claims kept (not a `KECCAK` virtual
column's) and the out-of-domain value `v` (`365`). -/
theorem vsLamT_holds (hz : PadRunOk σ 7) {S : KeccakState} (hc : (vRun 839 5).map σ = capOf S)
    {sc : List ColumnClaim} (hcl : sc.length = lit% Tables.nClaims)
    (hpool : ReadsAt rd (σ (.n (val% «verify_sub» "claim_pool"))) ((sc.take 5).map (·.value)))
    (hcew : ReadsAt rd (σ (.n (val% «verify_sub» "col_eval_words"))) (((sc.drop 5).take lit% Tables.nColEvals).map (·.value)))
    (hpi : ReadsAt rd (σ (.n (val% «verify_sub» "claim_pool")) * gen ^ lit% Tables.nPooled) ((sc.drop lit% Tables.nPooled).map (·.value)))
    {v : E} (hv : σ (.n (val% «verify_sub» "x@11")) = v)
    (h : Stmt.HoldsList C rd σ vsLamT next kret) :
    σ (.n (val% «verify_sub» "challenge@22")) = (⟨S, []⟩ : Fs).squeeze.1 ∧ RunOf σ (vRun 1363 13) (⟨S, []⟩ : Fs).squeeze.2.state ∧
      σ (.n (val% «verify_sub» "batch_target")) = dot (powers (σ (.n (val% «verify_sub» "challenge@22"))) lit% (vsBatched + 2))
        (σ (.n (val% «verify_sub» "target@1")) :: ((sc.take lit% Tables.virtAt ++ sc.drop lit% Tables.virtEnd).map (·.value) ++ [v])) ∧ next := by
  rw [vsLamT, holdsList_append, holdsList_append, holds_cons1] at h
  obtain ⟨hp, h⟩ := Tables.permHolds_of (by simp [vsZeroRate, rateIns]) h
  obtain ⟨hch, h⟩ := (holds_challengeT _ _ _ _ _).1 h
  have htk : RunOf σ (vRun 1363 13) (⟨S, []⟩ : Fs).squeeze.2.state :=
    permA_carried (by simp) (by rw [List.map_append, vsZeroRate_map hz, hc]) hp
  have hsq : σ (.n (val% «verify_sub» "challenge@22")) = (⟨S, []⟩ : Fs).squeeze.1 := Tables.runOf_challenge htk hch
  set lam := σ (.n (val% «verify_sub» "challenge@22")) with hlam
  set W : ℕ → E := fun i ↦ (sc.map (·.value)).getD (vsKept i) 0 with hWdef
  have hW : ∀ i < lit% vsBatched, LoadHolds rd (σ (.n (vsClaimAt (vsKept i)).1)) (vsClaimAt (vsKept i)).2
      (W i) := fun i hi ↦
    claim_load hcl hpool hcew hpi (vsKept i) (by rw [vsKept_eq]; split <;> omega)
  rw [vsBatched_eq, List.range_eq_range'] at h
  obtain ⟨e1, e2, h⟩ := lam_chain hW rfl lit% vsBatched 0 (T := σ (.n (val% «verify_sub» "target@1"))) (by omega) rfl
    (by simp [vsPw]) h
  rw [show vsTg (0 + lit% vsBatched) = lit% (vsTg vsBatched) from rfl] at e1
  rw [show vsPw (0 + lit% vsBatched) = lit% (vsPw vsBatched) from rfl] at e2
  obtain ⟨m1975, a1976, hn⟩ := h
  simp only [Atom.Holds] at m1975 a1976
  refine ⟨hsq, htk, ?_, hn⟩
  -- the kept claims' values
  have hV : (sc.take lit% Tables.virtAt ++ sc.drop lit% Tables.virtEnd).map (·.value) = (List.range' 0 lit% vsBatched).map W := by
    apply List.ext_getElem (by simp [hcl])
    intro i h1 h2
    simp only [List.length_range', List.length_map] at h2
    simp only [List.getElem_map, List.getElem_range', W, vsKept_eq, zero_add, Nat.one_mul]
    rw [List.getD_eq_getElem _ _ (by simp [hcl]; split <;> omega), List.getElem_map]
    by_cases hi : i < lit% Tables.virtAt
    · simp only [hi, ↓reduceIte]
      rw [List.getElem_append_left (by simp [hcl]; omega), List.getElem_take]
    · simp only [hi, ↓reduceIte]
      rw [List.getElem_append_right (by simp [hcl]; omega), List.getElem_drop]
      simp only [List.length_take, hcl, show min lit% Tables.virtAt lit% Tables.nClaims = lit% Tables.virtAt from rfl,
        show lit% Tables.virtEnd + (i - lit% Tables.virtAt) = i + lit% Tables.virtN by omega]
  -- the powers
  have hp : powers lam lit% (vsBatched + 2) =
      1 :: (powersFrom (lam ^ (0 + 1)) lam lit% vsBatched ++ powersFrom (lam ^ (0 + 1) * lam ^ lit% vsBatched) lam 1) := by
    rw [← lam_powersFrom_add, powers, show (lit% (vsBatched + 2) : ℕ) = lit% (vsBatched + 1) + 1 from rfl, powersFrom, one_mul,
      zero_add, pow_one]
  have hlen : (powersFrom (lam ^ (0 + 1)) lam lit% vsBatched).length = ((List.range' 0 lit% vsBatched).map W).length := by
    rw [List.length_map, List.length_range', lam_powersFrom_length]
  rw [hV, hp, lam_dot_cons, lam_dot_append hlen, lam_dot_range]
  simp only [powersFrom, dot, List.zipWith_cons_cons, List.zipWith_nil_right, List.foldl_cons,
    List.foldl_nil]
  rw [a1976, m1975, e1, e2, hv]
  simp only [hlam]
  ring

end
end LeanVM.Guest.B1.VerifySub
