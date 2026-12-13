/-
  Guest.Functions.Tables.VerifyTablesComplete.ZDefs

  The table sumcheck's honest rounds: the sponge state, claim and challenge of each round from the
  transcript words, the buffers they fill, and the specification's sumcheck run by them.
-/

module

public import Guest.Functions.Common.Run
public import Guest.Functions.Tables.Basic
public import Zkvm.Verifier.Claims
import Guest.Functions.Sumcheck.Run
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Transcript Iop
open Common Common.Parameters

@[expose] public section
/-! ## The honest rounds -/

/-- The sponge state and the claim before round `j`. -/
def zcRec (S0 : KeccakState) (cl0 : E) (xs : List E) : ℕ → KeccakState × E
  | 0 => (S0, cl0)
  | j + 1 =>
    let r := zcRec S0 cl0 xs j
    let c0 := xs.getD (3 * j) 0
    let c2 := xs.getD (3 * j + 1) 0
    let c3 := xs.getD (3 * j + 2) 0
    let s := ((⟨r.1, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze
    (s.2.state, polyEval [c0, r.2 + sumE [c2, c3], c2, c3] s.1)

/-- Round `j`'s challenge. -/
def zcCh (S0 : KeccakState) (cl0 : E) (xs : List E) (j : ℕ) : E :=
  ((⟨(zcRec S0 cl0 xs j).1, []⟩ : Fs).absorbAll
    [xs.getD (3 * j) 0, xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] dsObserve).squeeze.1

/-- Record `j`: the pointer to the sponge state before round `j` (`tr j`), the cursor, the claim. -/
def zcRecW (tr : ℕ → E) (S0 : KeccakState) (cl0 cur0 : E) (xs : List E) (j : ℕ) : List E :=
  [tr j, cur0 * gen ^ (3 * j), (zcRec S0 cl0 xs j).2]

/-- The records `0 ..= n` (`zc_rounds`). -/
def zcRoundsW (tr : ℕ → E) (S0 : KeccakState) (cl0 cur0 : E) (xs : List E) (n : ℕ) : List E :=
  (List.range (n + 1)).flatMap (zcRecW tr S0 cl0 cur0 xs)

/-- The challenges' running products (`zc_cprod`). -/
def zcCprodW (S0 : KeccakState) (cl0 : E) (xs : List E) (n : ℕ) : List E :=
  (List.range (n + 1)).map fun j ↦ ((List.range j).map (zcCh S0 cl0 xs)).prod

/-- The challenges, in round order (`zc_rk`). -/
def zcRkW (S0 : KeccakState) (cl0 : E) (xs : List E) (n : ℕ) : List E :=
  (List.range n).map (zcCh S0 cl0 xs)

/-- The challenges, last first (`chi`). -/
def zcChis (S0 : KeccakState) (cl0 : E) (xs : List E) (n : ℕ) : List E :=
  (zcRkW S0 cl0 xs n).reverse

theorem zcRecW_len {tr : ℕ → E} {S0 : KeccakState} {cl0 cur0 : E} {xs : List E} (j : ℕ) :
    (zcRecW tr S0 cl0 cur0 xs j).length = 3 := rfl

theorem zcRoundsW_len {tr : ℕ → E} {S0 : KeccakState} {cl0 cur0 : E} {xs : List E} :
    ∀ n, (zcRoundsW tr S0 cl0 cur0 xs n).length = 3 * (n + 1)
  | 0 => rfl
  | n + 1 => by
    rw [zcRoundsW, List.range_succ, List.flatMap_append, List.length_append, ← zcRoundsW,
      zcRoundsW_len n]
    simp [zcRecW_len]; ring

/-- **The records**, one by one. -/
theorem zcRoundsW_reads {rd : Reader} {R : E} {tr : ℕ → E} {S0 : KeccakState} {cl0 cur0 : E}
    {xs : List E} {n : ℕ} (hR : ReadsAt rd R (zcRoundsW tr S0 cl0 cur0 xs n)) :
    ∀ j ≤ n, ReadsAt rd (R * gen ^ (3 * j)) (zcRecW tr S0 cl0 cur0 xs j) := by
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa [zcRoundsW] using hR
  | succ n ih =>
    rw [zcRoundsW, List.range_succ, List.flatMap_append, ← zcRoundsW, tbReadsAt_append,
      zcRoundsW_len] at hR
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
    · exact ih hR.1 j (by omega)
    · obtain rfl : j = n + 1 := by omega
      simpa using hR.2

/-- A record's parts. -/
theorem zc_rec_parts {rd : Reader} {p t a b : E} (h : ReadsAt rd p [t, a, b]) :
    LoadHolds rd p 0 t ∧ LoadHolds rd p 1 a ∧ LoadHolds rd p 2 b :=
  ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp)⟩

/-- **`chi` is `zc_rk` reversed** on the honest buffers. -/
theorem zc_chiRev {rd : Reader} {rkb chi : E} {S0 : KeccakState} {cl0 : E} {xs : List E} {n : ℕ}
    (hrk : ReadsAt rd rkb (zcRkW S0 cl0 xs n)) (hchi : ReadsAt rd chi (zcChis S0 cl0 xs n)) :
    ∀ x < n, ∃ v, LoadHolds rd rkb (n - 1 - x) v ∧ LoadHolds rd chi x v := by
  intro x hx
  refine ⟨zcCh S0 cl0 xs (n - 1 - x), ?_, ?_⟩
  · simpa [zcRkW] using hrk (n - 1 - x) (by simp [zcRkW]; omega)
  · have := hchi x (by simp [zcChis, zcRkW]; omega)
    simpa [zcChis, zcRkW, List.getElem_reverse] using this

theorem zc_slice {xs : List E} {j k : ℕ} (h : 3 * (j + k + 1) ≤ xs.length) :
    (xs.drop (3 * j)).take (3 * (k + 1)) =
      [xs.getD (3 * j) 0, xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] ++
        (xs.drop (3 * (j + 1))).take (3 * k) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    rcases Nat.lt_or_ge i 3 with hi | hi
    · rw [List.getElem_append_left (by simpa using hi)]
      interval_cases i <;> simp <;> rw [List.getElem?_eq_getElem (by omega)] <;> rfl
    · rw [List.getElem_append_right (by simpa using hi)]
      simp only [List.length_cons, List.length_nil, List.getElem_take, List.getElem_drop]
      congr 1; omega

/-- **The honest rounds are the specification's sumcheck.** -/
theorem zc_run (S0 : KeccakState) (cl0 : E) {xs : List E} {n : ℕ} (hxl : xs.length = 3 * n) :
    RunsTo (sumcheck cl0 4 (List.replicate n none)) ⟨S0, []⟩ xs
      ((List.range n).map (zcCh S0 cl0 xs), (zcRec S0 cl0 xs n).2)
      ⟨(zcRec S0 cl0 xs n).1, []⟩ := by
  have key : ∀ k j, j + k = n → RunsTo (sumcheck (zcRec S0 cl0 xs j).2 4 (List.replicate k none))
      ⟨(zcRec S0 cl0 xs j).1, []⟩ ((xs.drop (3 * j)).take (3 * k))
      ((List.range k).map (fun i ↦ zcCh S0 cl0 xs (j + i)), (zcRec S0 cl0 xs n).2)
      ⟨(zcRec S0 cl0 xs n).1, []⟩ := by
    intro k
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = n := by omega
      exact runsTo_sumcheck_nil _ _ _
    | succ k ih =>
      intro j hj
      have h1 := runsTo_roundPolyNone ⟨(zcRec S0 cl0 xs j).1, []⟩ (zcRec S0 cl0 xs j).2
        (xs.getD (3 * j) 0) [xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] 4 rfl (by decide)
      have h2 := ih (j + 1) (by omega)
      have e : ((⟨(zcRec S0 cl0 xs j).1, []⟩ : Fs).absorb (xs.getD (3 * j) 0) dsObserve).absorbAll
          [xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] dsObserve =
          (⟨(zcRec S0 cl0 xs j).1, []⟩ : Fs).absorbAll
            [xs.getD (3 * j) 0, xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] dsObserve := rfl
      rw [e] at h1
      have h := runsTo_sumcheck_cons h1 h2
      rw [List.replicate_succ, zc_slice (by omega), List.range_succ_eq_map, List.map_cons,
        List.map_map]
      refine h.of_eq rfl rfl ?_ rfl
      rw [Nat.add_zero]
      refine Prod.ext (congrArg₂ List.cons rfl (List.map_congr_left fun i _ => ?_)) rfl
      simp only [Function.comp_apply]
      rw [show j + 1 + i = j + (i + 1) by omega]
  have := key n 0 (by omega)
  simp only [Nat.mul_zero, List.drop_zero, Nat.zero_add] at this
  rw [← hxl, List.take_length] at this
  exact this

end
end LeanVM.Guest.Functions.Tables
