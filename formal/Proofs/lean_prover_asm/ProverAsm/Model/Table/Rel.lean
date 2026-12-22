module

public import ProverAsm.Model.Table.Driver
import Mathlib.Tactic.Ring

/-!
# The driver against the specification's state

`Setup` holds what both sides read: the point `ζ`, the log-heights, the specification's forms and
sums `σ`, and per table the model's summand and columns and the specification's lifted columns
`F0`; `Setup.Ok` relates them. `Rel S f d st`: before the round binding `f - 1`, the model's
driver `d` and the specification's state `st` agree (`TRel` per table): the same weights, the
specification's columns the original ones folded at the challenges so far (`foldDown`), a joined
table's state holding those rows and its next message built, the joined tables' sums in
`waiting`, and the running claim `k·Σ_t σ_t` off the round's sum at `0` and `1`.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- What both sides read. -/
structure Setup where
  zeta : List E
  logs : List Nat
  terms : Array (List (List Nat × E))
  sigma : Array E
  summ : Nat → Summand
  mcols : Nat → List (Array K)
  F0 : Array (Array (Array E))
  n : Nat

namespace Setup

variable (S : Setup)

abbrev h (t : Nat) : Nat := S.logs.getD t 0
abbrev F (t : Nat) : Array (Array E) := S.F0.getD t #[]
abbrev tm (t : Nat) : List (List Nat × E) := S.terms.getD t []

/-- A table's sum over all its rows, unfolded. -/
abbrev sig0 (t : Nat) : E := sig S.zeta (S.tm t) (S.F t) (S.h t)

/-- Every table's sum. -/
def tot : E := ∑ t ∈ Finset.range 6, S.sig0 t

/-- The specification's round polynomial in the state `st`. -/
abbrev R (st : TableState) : List E := tableRound S.zeta S.logs S.terms S.sigma st

/-- The setup's facts. -/
structure Ok : Prop where
  logs_le : ∀ t < 6, S.h t ≤ S.n
  n_le : S.n ≤ S.zeta.length
  rep : ∀ t < 6, Represents (S.summ t) (S.tm t)
  used : ∀ t < 6, UsedCovers (S.summ t)
  cols : ∀ t < 6, ∀ i, ((S.mcols t).getD i #[]).map ofK = (S.F t).getD i #[]
  ncols : ∀ t < 6, (S.mcols t).length = (S.F t).size
  size : ∀ t < 6, ∀ i < (S.F t).size, ((S.F t).getD i #[]).size = 2 ^ S.h t
  sigma : ∀ t < 6, S.h t < S.n → S.sigma.getD t 0 = S.sig0 t

end Setup

/-- Table `t` of the driver against the specification's state, before the round binding `f - 1`. -/
structure TRel (S : Setup) (f : Nat) (d : Driver) (st : TableState) (t : Nat) : Prop where
  tau : (d.tables.getD t default).tau = S.h t
  form : (d.tables.getD t default).form = S.summ t
  cols : (d.tables.getD t default).cols = S.mcols t
  weight : (d.tables.getD t default).weight = st.weights.getD t 0
  folded : st.cols.getD t #[] = (S.F t).map (foldDown d.chi f (S.h t - f))
  waiting : S.h t ≤ f → (d.tables.getD t default).nextMessage = none ∧ st.weights.getD t 0 = d.k
  joined : f < S.h t → 1 ≤ f → ∃ X, (d.tables.getD t default).state = some X ∧
    StateRep (S.summ t) (rowsOf (st.cols.getD t #[])) (2 ^ (f - 1)) X ∧
    (d.tables.getD t default).nextMessage = some (msgSem (S.summ t) (rowsOf (st.cols.getD t #[]))
      (eqTable (S.zeta.take (f - 1))) (2 ^ (f - 1)) (decide (S.zeta.getD (f - 1) 0 = 0)))

/-- The driver against the specification's state, before the round binding `f - 1`. -/
structure Rel (S : Setup) (f : Nat) (d : Driver) (st : TableState) : Prop where
  free : st.free = f
  le : f ≤ S.n
  length : d.tables.length = 6
  chi : d.chi.length = S.n
  table : ∀ t < 6, TRel S f d st t
  waiting : d.waiting = ∑ t ∈ Finset.range 6, if f < S.h t then S.sig0 t else 0
  eqr : 1 ≤ f → d.eqr = eqTable (S.zeta.take (f - 1))
  claim : 1 ≤ f → d.claim = (S.R st).getD 1 0 + (S.R st).getD 2 0 + (S.R st).getD 3 0 + d.k * S.tot

/-! ## Rows -/

theorem rowK_eq {S : Setup} (hS : S.Ok) {t : Nat} (ht : t < 6) : rowK (S.mcols t) = rowsOf (S.F t) := by
  funext y i
  simp only [rowK, rowsOf, ← hS.cols t ht i]
  set a := (S.mcols t).getD i #[]
  by_cases hy : y < a.size
  · exact (getD_map_lt a ofK 0 0 hy).symm
  · have h1 : a.getD y 0 = 0 := by simp [Array.getD_eq_getD_getElem?, hy]
    have h2 : (a.map ofK).getD y 0 = 0 := by simp [Array.getD_eq_getD_getElem?, hy]
    rw [h1, h2]
    exact map_zero ofKHom

theorem size_folded {S : Setup} (hS : S.Ok) {t : Nat} (ht : t < 6) {f : Nat} (hf : f ≤ S.h t)
    (chi : List E) : ∀ i < ((S.F t).map (foldDown chi f (S.h t - f))).size,
      (((S.F t).map (foldDown chi f (S.h t - f))).getD i #[]).size = 2 ^ f := by
  intro i hi
  rw [Array.size_map] at hi
  rw [getD_map_lt _ _ #[] #[] hi, size_foldDown, hS.size t ht i hi,
    show S.h t = f + (S.h t - f) by omega, pow_add, Nat.add_sub_cancel_left]
  simp

theorem map_foldDown_zero (F : Array (Array E)) (chi : List E) (lo : Nat) :
    F.map (foldDown chi lo 0) = F := by
  simp [foldDown]

/-- Rows that agree below `2·half` hold the same state. -/
theorem StateRep.congr {s : Summand} {row row' : Nat → Nat → E} {half : Nat} {X : State}
    (h : StateRep s row half X) (he : ∀ y < 2 * half, row' y = row y) : StateRep s row' half X :=
  fun y hy j hj ↦ by rw [he y hy]; exact h y hy j hj

/-- Rows that agree below `2·half` have the same message. -/
theorem msgSem_congr (s : Summand) {row row' : Nat → Nat → E} (eq : Array E) {half : Nat}
    (he : ∀ y < 2 * half, row' y = row y) (atOne : Bool) :
    msgSem s row' eq half atOne = msgSem s row eq half atOne := by
  unfold msgSem
  refine Prod.ext ?_ ?_ <;> simp only
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx := Finset.mem_range.1 hx
    rw [he _ (by split <;> omega)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx := Finset.mem_range.1 hx
    rw [he x (by omega), he (x + half) (by omega)]

end ProverAsm.Model.Table

end
