/-
  LeanVM.Guest.B1.Terminal.Claims

  Each claim's term of `check_opening_terminal`'s sum is the claim's batched weight on the stack.
-/

module

public import LeanVM.Guest.B1.Terminal.Blocks
import LeanVM.Guest.B1.Terminal.Weights
import LeanVM.Guest.B1.Placement.Kappas
public import LeanVM.Guest.B1.Terminal.Layout
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.check_opening_terminal
public import LeanVM.Guest.B1.Terminal.Sum
public import LeanVM.Guest.B1.Terminal.EqMath
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The claims' terms

`claimFact_all` checks, entry by entry, what the source's arrays say of each claim against the
specification's claims (`ClaimFact`). `ClaimsCtx` collects what the head of `check_opening_terminal` and its precondition establish
about the words the claims' blocks read: the selectors (`selProd` of each committed column's offset
bits), the chains at `zeta` and `chi` (the points' weights), the columns' sizes (over the base
`[0, log_mem, τ_0, …, τ_6]`, `kbExp`) and placements and
the claims' points and their low lengths (`claimLow`). A claim's source and adjustment are its
column's (`ChainFact`), so its low length is its column's size.
`claimTerm_eq`: claim `j`'s term at `λ^(1 + poolRank j)` is that power times its weight on the
stack, `0` for a `KECCAK` virtual column's.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier Finset

@[expose] public section

/-- The claims' global columns: the bus's `0 .. 4`, the tables' (past `q_keccak`). -/
def claimColOf (j : ℕ) : ℕ := if j < Tables.nBusClaims then j else j + 1

theorem claimColumns_eq : Tables.claimColumns = (List.range Tables.nClaims).map claimColOf := by
  decide +kernel

theorem claimColumns_getD {j : ℕ} (hj : j < Tables.nClaims) : Tables.claimColumns.getD j 0 = claimColOf j := by
  rw [claimColumns_eq, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getElem_range]

/-- The pool's sizes: the bus's claims, then the tables'. -/
theorem claims_sizes : Tables.nBusClaims < Tables.nClaims := by decide

theorem gen_pow_inj_le {a b : ℕ} (ha : a ≤ 64) (hb : b ≤ 64) (h : gen ^ a = gen ^ b) : a = b :=
  gen_pow_inj (lt_of_le_of_lt ha (by norm_num)) (lt_of_le_of_lt hb (by norm_num)) h

/-- The exponents of `kappa_base`: `[0, log_mem, τ_0, …, τ_6]`. -/
def kbExp (layout : Layout) (i : ℕ) : ℕ :=
  ([0, layout.logMemory] ++ layout.tableLogHeights).getD i 0

/-- A claim on a committed column `termCol j`: that column is claim `j`'s, and its source and
adjustment are the claim's. -/
abbrev ChainFact (j : ℕ) : Prop :=
  termCol j < Tables.nCommittedCols ∧ colOfCommitted (termCol j) = claimColOf j ∧
    Tables.colKappaSrc (termCol j) = claimKappaSrc j ∧ Tables.colKappaAdj (termCol j) = claimKappaAdj j

/-- **What claim `j`'s kind says of it**, the source's arrays against the specification's claims:
its sources are `Tables`', a `KECCAK` virtual column's kind is `2`, the bus's claims are the first
`N_BUS_CLAIMS`, the tables' the rest of the pool. -/
abbrev ClaimFact (j : ℕ) : Prop :=
  termKind j < 3 ∧
    (claimColOf j ∈ (List.range lit% nVirtualCols).map (lit% keccakOutAt + ·) ↔ termKind j = 2) ∧
    Tables.claimKappaSrc.getD j 0 = claimKappaSrc j ∧ Tables.claimKappaAdj j = claimKappaAdj j ∧
    (termKind j = 0 → j < Tables.nBusClaims ∧ ChainFact j) ∧
    (termKind j = 1 → Tables.nBusClaims ≤ j ∧ ChainFact j)

instance (j : ℕ) : Decidable (ClaimFact j) := by unfold ClaimFact ChainFact; infer_instance

theorem claimFact_all : ∀ j < Tables.nClaims, ClaimFact j := by decide +kernel

theorem claimCol_out {j : ℕ} (hj : j < Tables.nClaims) :
    Tables.claimColumns.getD j 0 ∈ keccakVirtualColumns ↔ termKind j = 2 := by
  rw [claimColumns_getD hj, keccakVirtualColumns_eq]
  exact (claimFact_all j hj).2.1

theorem termKind_lt {j : ℕ} (hj : j < Tables.nClaims) : termKind j < 3 := (claimFact_all j hj).1

theorem cLow_kbExp (layout : Layout) {j : ℕ} (hj : j < Tables.nClaims) :
    cLow (kbExp layout) j = claimLow layout j := by
  obtain ⟨-, -, hs, ha, -⟩ := claimFact_all j hj
  rw [cLow, claimLow, Tables.claimLowDim, hs, ha]
  rfl

/-- What the head and the precondition give the claims' blocks. -/
structure ClaimsCtx (rd : Reader) (σ : Val) (layout : Layout) (kappas : List ℕ)
    (claims : List ColumnClaim) (zs chis x : List E) : Prop where
  hkap : kappas.length = Tables.nGlobalCols
  hKC : Tables.committedKappas kappas = (List.range Tables.nCommittedCols).map fun c ↦
    (0 :: layout.logMemory :: layout.tableLogHeights).getD (Tables.colKappaSrc c) 0 +
      Tables.colKappaAdj c
  hP : layout.placements = (placementsOf kappas).1
  hx : x.length = layout.stackLog
  hL : layout.stackLog ≤ 32
  hK : ∀ c < Tables.nCommittedCols, (Tables.committedKappas kappas).getD c 0 ≤ layout.stackLog
  hcols : claims.map (·.column) = Tables.claimColumns
  hzs : zs.length ≤ 40
  hchis : chis.length ≤ zs.length
  hpz : ∀ j < Tables.nBusClaims, (claims.getD j default).point = zs.take (claims.getD j default).point.length
  hpc : ∀ j, Tables.nBusClaims ≤ j → j < Tables.nClaims →
    (claims.getD j default).point = chis.take (claims.getD j default).point.length
  hlen : ∀ j < Tables.nClaims, (claims.getD j default).point.length = claimLow layout j
  hsel : ∀ c < Tables.nCommittedCols, σ (.n (selV c)) =
    selProd ((stackOffsets (Tables.committedKappas kappas)).1.getD c 0)
      ((Tables.committedKappas kappas).getD c 0)
      (layout.stackLog - (Tables.committedKappas kappas).getD c 0) x
  hzc : ∀ n ≤ zs.length, n ≤ layout.stackLog →
    valOf rd (σ (.n (val% «check_opening_terminal» "zeta_eq_chain"))) n = eqEval (zs.take n) (x.take n)
  hrc : ∀ n ≤ chis.length, n ≤ layout.stackLog →
    valOf rd (σ (.n (val% «check_opening_terminal» "chi_eq_chain"))) n = eqEval (chis.take n) (x.take n)

theorem ClaimsCtx.kappa_eq {rd : Reader} {σ : Val} {layout : Layout} {kappas : List ℕ}
    {claims : List ColumnClaim} {zs chis x : List E}
    (T : ClaimsCtx rd σ layout kappas claims zs chis x) {c : ℕ}
    (hc : c < Tables.nCommittedCols) :
    (Tables.committedKappas kappas).getD c 0 =
      (0 :: layout.logMemory :: layout.tableLogHeights).getD (Tables.colKappaSrc c) 0 +
        Tables.colKappaAdj c := by
  rw [T.hKC, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]

theorem claim_column {claims : List ColumnClaim} (hcols : claims.map (·.column) = Tables.claimColumns)
    {j : ℕ} (hj : j < Tables.nClaims) : (claims.getD j default).column = claimColOf j := by
  have hl : claims.length = Tables.nClaims := by
    rw [← List.length_map (f := (·.column)), hcols, claimColumns_eq]; simp
  rw [← claimColumns_getD hj, ← hcols, List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]

/-- A pooled claim on a committed column, its point a prefix of `A` read by the chain `ch`. -/
theorem term_committed {layout : Layout} {kappas : List ℕ} {x : List E} {c : ColumnClaim}
    {cc : ℕ} (hcc : cc < Tables.nCommittedCols) (hkap : kappas.length = Tables.nGlobalCols)
    (hP : layout.placements = (placementsOf kappas).1)
    (hcol : c.column = (Tables.committedCols Tables.nGlobalCols).getD cc 0)
    (hx : x.length = layout.stackLog) (hK : (Tables.committedKappas kappas).getD cc 0 ≤ layout.stackLog)
    (hlen : c.point.length = (Tables.committedKappas kappas).getD cc 0) {L chainV sel : E}
    (hch : chainV = eqEval c.point (x.take c.point.length))
    (hsel : sel = selProd ((stackOffsets (Tables.committedKappas kappas)).1.getD cc 0)
      ((Tables.committedKappas kappas).getD cc 0)
      (layout.stackLog - (Tables.committedKappas kappas).getD cc 0) x) :
    L * chainV * sel = L * wOf layout x c := by
  rw [wOf_committed (by rw [hcol]; exact placement_committed hkap hP hcc) hlen hx hK, hch, hsel,
    hlen, mul_assoc]

/-- A claim on a committed column, its point a prefix of `A`, read by a chain whose values at
every `n` are `A`'s weight. -/
theorem term_chain {rd : Reader} {σ : Val} {layout : Layout} {kappas : List ℕ}
    {claims : List ColumnClaim} {zs chis x : List E}
    (T : ClaimsCtx rd σ layout kappas claims zs chis x) {j : ℕ} (hj : j < Tables.nClaims)
    (hf : ChainFact j) {A : List E} {ch : ℕ}
    (hpA : (claims.getD j default).point = A.take (claims.getD j default).point.length)
    (hch : ∀ n ≤ A.length, n ≤ layout.stackLog → valOf rd (σ (.n ch)) n = eqEval (A.take n) (x.take n))
    (L : E) :
    L * valOf rd (σ (.n ch)) (cLow (kbExp layout) j) * σ (.n (selV (termCol j))) =
      L * wOf layout x (claims.getD j default) := by
  obtain ⟨hcc, hcolc, hsrc, hadj⟩ := hf
  have hκ : (claims.getD j default).point.length =
      (Tables.committedKappas kappas).getD (termCol j) 0 := by
    rw [T.hlen j hj, ← cLow_kbExp layout hj, T.kappa_eq hcc, cLow, hsrc, hadj]
    rfl
  have hpl : (claims.getD j default).point.length ≤ A.length := by
    have := congrArg List.length hpA; rw [List.length_take] at this; omega
  have hKj := T.hK _ hcc
  refine term_committed hcc T.hkap T.hP ?_ T.hx hKj hκ ?_ (T.hsel _ hcc)
  · rw [claim_column T.hcols hj, committedCols_getD hcc, hcolc]
  · rw [cLow_kbExp layout hj, ← T.hlen j hj, hch _ hpl (by rw [hκ]; exact hKj), ← hpA]

/-- **Claim `j`'s term** is its batched weight on the stack, `0` on a `KECCAK` virtual column. -/
theorem claimTerm_eq {rd : Reader} {σ : Val} {layout : Layout} {kappas : List ℕ}
    {claims : List ColumnClaim} {zs chis x : List E} {lam : E}
    (T : ClaimsCtx rd σ layout kappas claims zs chis x) {j : ℕ} (hj : j < Tables.nClaims) :
    claimTerm rd σ (kbExp layout) (lam ^ (1 + poolRank j)) j =
      if Tables.claimColumns.getD j 0 ∉ keccakVirtualColumns then
        lam ^ (1 + poolRank j) * wOf layout x (claims.getD j default) else 0 := by
  have hS := claims_sizes
  have hcolj := claim_column T.hcols hj
  have hout := claimCol_out hj
  obtain ⟨-, -, -, -, f0, f1⟩ := claimFact_all j hj
  have hL := T.hL
  have hzs := T.hzs
  have hchis := T.hchis
  rcases hk : termKind j with _ | _ | k
  · -- the bus's claims
    obtain ⟨hj4, hf⟩ := f0 hk
    have hno : Tables.claimColumns.getD j 0 ∉ keccakVirtualColumns := fun h ↦ by
      have := hout.mp h; omega
    simp only [claimTerm, hk, hno, not_false_eq_true, ↓reduceIte]
    exact term_chain T hj hf (T.hpz j hj4) T.hzc _
  · -- the tables' claims
    obtain ⟨hj4, hf⟩ := f1 hk
    have hno : Tables.claimColumns.getD j 0 ∉ keccakVirtualColumns := fun h ↦ by
      have := hout.mp h; omega
    simp only [claimTerm, hk, hno, not_false_eq_true, ↓reduceIte]
    exact term_chain T hj hf (T.hpc j hj4 hj) T.hrc _
  · -- a `KECCAK` virtual column's claim
    have h2 : termKind j = 2 := by have := termKind_lt hj; omega
    simp only [claimTerm, hk, hout.mpr h2, not_true_eq_false, ↓reduceIte]

end
end LeanVM.Guest.B1.VerifySub
