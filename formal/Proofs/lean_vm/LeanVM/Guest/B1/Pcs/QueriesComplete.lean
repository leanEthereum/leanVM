/-
  LeanVM.Guest.B1.Pcs.QueriesComplete

  `pcs_queries` and its loop, conversely: the honest frames of an iteration and of the function.
-/

module

public import LeanVM.Guest.B1.Pcs.QueriesT
public import LeanVM.Guest.B1.Pcs.Loads
public import LeanVM.Guest.B1.Pcs.RecChain
public import LeanVM.Guest.B1.Opening.QueriesPlaced1
public import LeanVM.Guest.Memory.LowDef
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits

/-!
# `pcs_queries`, conversely

`pcs_queries` walks a level's `n` queries, one an iteration of its loop. For the `j`-th path, of
data `d : PqIter` (the query's slot, the tie's number, the query's windows pointer and fold, and
the two words its callees return: the pointer to the leaf's node and `pcs_path`'s result):

* `pqIterVal` is the iteration's frame: the loop's arguments `pqLoopArgs`, then the values
  `pqIterVals` from `pqT`. The memory enters it only through the words the range checks read;
* `pqIterLoads` is what the iteration loads, as data (pointer, offset, word): the query's mark
  `g^j`, its windows pointer and its fold, and the same two words and the leaf's pointer in the
  path's record;
* **`pqLoopA_in`**: the iteration's statements hold at that frame, its loads among `pqIterLoads`
  (`BlockIn`), for any call relation in which the leaf's call and the tie's `pcs_path` call hold;
  `pqLoopA_holds` and **`pqLoopT_holds`** are the statements and the body on a memory holding
  those loads, the body with the next call.

`pqMainVal` is the function's frame, on the address `links` of its records, `pqMainLoads` its one
load, and **`pqMainT_holds`** its body there, for any call relation holding the loop's first call.

On the relation: `IterHeld` is an iteration's loads on the path's record `pathRecPtr links j`,
`pqLoop_rel` the loop from the `j`-th path on, by induction on the paths left, and
**`pcsQueries_rel_of`** the function, from the leaves' and the paths' calls.
**`pcsQueries_rel`** is the function on a level's record chain (`ChainHeld`) and its queries'
records (`SlotHeld`), the ties' numbers in range (`Walked.Ok.code_lt`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-! ## Where the values are

The frames' layouts, each a statement of its own: the named values sit at these places after `pqT`
and `pqmT`, which follow the parameters. -/

theorem pqT_eq : pqT = 9 := rfl

theorem pqSlot_eq : pqSlot = pqT + 4 := rfl

theorem pqW_eq : pqW = pqT + 11 := rfl

theorem pqmT_eq : pqmT = 6 := rfl

/-- A value set by `setl`, by its place in the list. -/
theorem setl_at {σ : Val} {b : ℕ} {l : List E} {c : ℕ} (hc : c < l.length) :
    setl σ b l (.n (b + c)) = l.getD c 0 := by
  have h := set_n_in (σ := σ) (f := fun k ↦ l.getD k 0) (Nat.le_add_right b c)
    (Nat.add_lt_add_left hc b)
  rw [Nat.add_sub_cancel_left] at h
  exact h

/-- A value below those `setl` sets. -/
theorem setl_below {σ : Val} {b : ℕ} {l : List E} {i : ℕ} (h : i < b) :
    setl σ b l (.n i) = σ (.n i) := set_n_lt h

/-! ## One iteration -/

/-- **The data of one path's iteration**: the slot of the query it opens, its tie's number, the
query's windows pointer, its row's fold, and what its callees return: the pointer to its leaf's
node and `pcs_path`'s result. -/
structure PqIter where
  /-- The query's slot among the level's records. -/
  slot : ℕ
  /-- The tie's number: `0` first, `1` cap, `2` same position, `3 + d` at `d` levels below the
  cap's leaves. -/
  tie : ℕ
  /-- The pointer to the position's windows. -/
  wins : E
  /-- The row's fold. -/
  fold : E
  /-- The pointer to the leaf's node, the leaf's call's result. -/
  leaf : E
  /-- `pcs_path`'s result. -/
  tied : E

/-- The loop helper's arguments at the `j`-th path. -/
def pqLoopArgs (n : ℕ) (links queries eqw tabs cap flags : E) (j : ℕ) : List E :=
  [gen ^ j, gen ^ n, links, queries, gen ^ (n - 1), eqw, tabs, cap, flags]

/-- **The iteration's values from `pqT`**: the record before the path's, the slot's (`g^slot`,
`g^tie`, the range check's three, the query's record), the leaf's pointer, the windows pointer and
the fold, the tie's range check, the path's record, `pcs_path`'s result, and the guard. -/
noncomputable def pqIterVals (rd : Reader) (w n : ℕ) (links queries : E) (j : ℕ) (d : PqIter) :
    List E :=
  [gen ^ (2 * j), gen ^ (4 * j), gen ^ (pcsRec * j), links * gen ^ (pcsRec * j),
    gen ^ d.slot, gen ^ d.tie, gen ^ (n - 1 - d.slot), rdw rd d.slot, rdw rd (n - 1 - d.slot),
    queries * gen ^ d.slot,
    d.leaf, d.wins, d.fold,
    gen ^ (2 + qw * w), gen ^ (2 + qw * w - d.tie), rdw rd d.tie, rdw rd (2 + qw * w - d.tie),
    gen ^ pcsRec, pathRecPtr links j, d.tied,
    gen, gen ^ (j + 1), gen ^ (j + 1) + gen ^ n, gen, gen ^ (j + 1)]

theorem length_pqIterVals (rd : Reader) (w n : ℕ) (links queries : E) (j : ℕ) (d : PqIter) :
    (pqIterVals rd w n links queries j d).length = 25 := rfl

/-- **The frame of the `j`-th path's iteration.** -/
noncomputable def pqIterVal (rd : Reader) (w n : ℕ) (links queries eqw tabs cap flags : E) (j : ℕ)
    (d : PqIter) : Val :=
  setl (Val.ofArgs (pqLoopArgs n links queries eqw tabs cap flags j)) pqT
    (pqIterVals rd w n links queries j d)

/-- **What the iteration loads**: the query's mark, windows pointer and fold through its record
`queries · g^slot`, and the path's windows pointer, fold and leaf pointer through the record
before it, `links · g^(PCS_REC · j)`. -/
def pqIterLoads (links queries : E) (j : ℕ) (d : PqIter) : Loads :=
  [(queries * gen ^ d.slot, qMark, gen ^ j),
    (queries * gen ^ d.slot, qWins, d.wins),
    (links * gen ^ (pcsRec * j), pcsRec + recWins, d.wins),
    (queries * gen ^ d.slot, qFold, d.fold),
    (links * gen ^ (pcsRec * j), pcsRec + recFold, d.fold),
    (links * gen ^ (pcsRec * j), pcsRec + recLeaf, d.leaf)]

section Iter

variable {w n : ℕ} {links queries eqw tabs cap flags : E} {j : ℕ} {d : PqIter}

/-- The frame at a value after the parameters. -/
theorem pqIterVal_at {c : ℕ} (hc : c < 25) :
    pqIterVal rd w n links queries eqw tabs cap flags j d (.n (pqT + c)) =
      (pqIterVals rd w n links queries j d).getD c 0 :=
  setl_at (by rw [length_pqIterVals]; exact hc)

/-- The frame at a parameter. -/
theorem pqIterVal_arg {i : ℕ} (hi : i < 9) :
    pqIterVal rd w n links queries eqw tabs cap flags j d (.n i) =
      (pqLoopArgs n links queries eqw tabs cap flags j).getD i 0 :=
  setl_below (by rw [pqT_eq]; exact hi)

theorem pqIterVal_xi : pqIterVal rd w n links queries eqw tabs cap flags j d pqXi = gen ^ j :=
  pqIterVal_arg (i := 0) (by decide)

theorem pqIterVal_bound :
    pqIterVal rd w n links queries eqw tabs cap flags j d pqBound = gen ^ n :=
  pqIterVal_arg (i := 1) (by decide)

theorem pqIterVal_links :
    pqIterVal rd w n links queries eqw tabs cap flags j d pqLinks = links :=
  pqIterVal_arg (i := 2) (by decide)

theorem pqIterVal_queries :
    pqIterVal rd w n links queries eqw tabs cap flags j d pqQueries = queries :=
  pqIterVal_arg (i := 3) (by decide)

theorem pqIterVal_nLast :
    pqIterVal rd w n links queries eqw tabs cap flags j d pqNLast = gen ^ (n - 1) :=
  pqIterVal_arg (i := 4) (by decide)

theorem pqIterVal_eqw : pqIterVal rd w n links queries eqw tabs cap flags j d pqEqw = eqw :=
  pqIterVal_arg (i := 5) (by decide)

theorem pqIterVal_tabs : pqIterVal rd w n links queries eqw tabs cap flags j d pqTabs = tabs :=
  pqIterVal_arg (i := 6) (by decide)

theorem pqIterVal_cap : pqIterVal rd w n links queries eqw tabs cap flags j d pqCap = cap :=
  pqIterVal_arg (i := 7) (by decide)

theorem pqIterVal_flags :
    pqIterVal rd w n links queries eqw tabs cap flags j d pqFlags = flags :=
  pqIterVal_arg (i := 8) (by decide)

/-- **The frame's parameters are the loop's arguments.** -/
theorem pqIterVal_params :
    pqLoopParams.map (pqIterVal rd w n links queries eqw tabs cap flags j d) =
      pqLoopArgs n links queries eqw tabs cap flags j := by
  simp only [pqLoopParams, List.map_cons, List.map_nil]
  rw [pqIterVal_xi, pqIterVal_bound, pqIterVal_links, pqIterVal_queries, pqIterVal_nLast,
    pqIterVal_eqw, pqIterVal_tabs, pqIterVal_cap, pqIterVal_flags]
  rfl

/-- The record before the path's. -/
theorem pqIterVal_prev :
    pqIterVal rd w n links queries eqw tabs cap flags j d pqPrev =
      links * gen ^ (pcsRec * j) :=
  pqIterVal_at (c := 3) (by decide)

/-- The hinted slot, in the exponent. -/
theorem pqIterVal_slot :
    pqIterVal rd w n links queries eqw tabs cap flags j d (.n pqSlot) = gen ^ d.slot :=
  pqIterVal_at (c := 4) (by decide)

/-- The hinted tie, in the exponent. -/
theorem pqIterVal_tie :
    pqIterVal rd w n links queries eqw tabs cap flags j d pqTie = gen ^ d.tie :=
  pqIterVal_at (c := 5) (by decide)

/-- The query's record. -/
theorem pqIterVal_query :
    pqIterVal rd w n links queries eqw tabs cap flags j d pqQuery = queries * gen ^ d.slot :=
  pqIterVal_at (c := 9) (by decide)

theorem pqIterVal_leaf : pqIterVal rd w n links queries eqw tabs cap flags j d pqLeaf = d.leaf :=
  pqIterVal_at (c := 10) (by decide)

theorem pqIterVal_wins :
    pqIterVal rd w n links queries eqw tabs cap flags j d (.n pqW) = d.wins :=
  pqIterVal_at (c := 11) (by decide)

theorem pqIterVal_fold : pqIterVal rd w n links queries eqw tabs cap flags j d pqFold = d.fold :=
  pqIterVal_at (c := 12) (by decide)

/-- The path's record. -/
theorem pqIterVal_rec :
    pqIterVal rd w n links queries eqw tabs cap flags j d pqRec = pathRecPtr links j :=
  pqIterVal_at (c := 18) (by decide)

theorem pqIterVal_tied : pqIterVal rd w n links queries eqw tabs cap flags j d pqTied = d.tied :=
  pqIterVal_at (c := 19) (by decide)

/-- The guard: `xi·g + bound`. -/
theorem pqIterVal_guard :
    pqIterVal rd w n links queries eqw tabs cap flags j d (.n (pqW + 11)) =
      gen ^ (j + 1) + gen ^ n :=
  pqIterVal_at (c := 22) (by decide)

/-- **The guard is nonzero exactly when a path is left.** -/
theorem pqIterVal_guard_ne (hj : j < n) (hn : n < 2 ^ 64 - 1) :
    pqIterVal rd w n links queries eqw tabs cap flags j d (.n (pqW + 11)) ≠ 0 ↔ j + 1 < n := by
  rw [pqIterVal_guard, Ne, e_add_eq_zero_iff]
  constructor
  · intro hne
    by_contra hge
    exact hne (by rw [show j + 1 = n by omega])
  · intro hlt he
    have := gen_pow_inj (by omega) hn he
    omega

/-- **The leaf's call's words in the frame.** -/
theorem pqIterVal_leafArgs :
    [pqEqw, pqQuery].map (pqIterVal rd w n links queries eqw tabs cap flags j d) =
        [eqw, queries * gen ^ d.slot] ∧
      [pqLeaf].map (pqIterVal rd w n links queries eqw tabs cap flags j d) = [d.leaf] := by
  simp only [List.map_cons, List.map_nil]
  rw [pqIterVal_eqw, pqIterVal_query, pqIterVal_leaf]
  exact ⟨rfl, rfl⟩

/-- **`pcs_path`'s call's words in the frame**: the leaf's pointer, the path's record, the record
before it, the links, `g^j`, the tables, the cap's leaves and their flags; and its result. -/
theorem pqIterVal_pathArgs :
    pqPathArgs.map (pqIterVal rd w n links queries eqw tabs cap flags j d) =
        [d.leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap,
          flags] ∧
      [pqTied].map (pqIterVal rd w n links queries eqw tabs cap flags j d) = [d.tied] := by
  simp only [pqPathArgs, List.map_cons, List.map_nil]
  rw [pqIterVal_leaf, pqIterVal_rec, pqIterVal_prev, pqIterVal_links, pqIterVal_xi,
    pqIterVal_tabs, pqIterVal_cap, pqIterVal_flags, pqIterVal_tied]
  exact ⟨rfl, rfl⟩

/-- **The next call's words are the loop's arguments at the next path.** -/
theorem pqIterVal_next :
    (pqNextArgs (pqW + 9)).map (pqIterVal rd w n links queries eqw tabs cap flags j d) =
      pqLoopArgs n links queries eqw tabs cap flags (j + 1) := by
  simp only [pqNextArgs, List.map_cons, List.map_nil]
  rw [pqIterVal_bound, pqIterVal_links, pqIterVal_queries, pqIterVal_nLast, pqIterVal_eqw,
    pqIterVal_tabs, pqIterVal_cap, pqIterVal_flags,
    show pqIterVal rd w n links queries eqw tabs cap flags j d (.n (pqW + 9 + 4)) =
      gen ^ (j + 1) from pqIterVal_at (c := 24) (by decide)]
  rfl

/-- The specialisation of `pcs_path` a tie's number names. -/
theorem pqPathNames_getElem {c : ℕ} (hc : c < (pqPathNames w).length) :
    (pqPathNames w)[c] = pcsPathName c w := by
  simp only [pqPathNames, List.getElem_map, List.getElem_range]

theorem length_pqPathNames (w : ℕ) : (pqPathNames w).length = 3 + qw * w := by
  rw [pqPathNames, List.length_map, List.length_range]

/-- The path's record is the record before it moved by a record. -/
theorem pathRecPtr_eq (links : E) (j : ℕ) :
    pathRecPtr links j = links * gen ^ (pcsRec * j) * gen ^ pcsRec := by
  rw [pathRecPtr, mul_assoc, ← pow_add, Nat.mul_succ]

/-- **The iteration's statements hold at its frame, its loads among `pqIterLoads`**: on a memory
defined below `2^κ` (the range checks read it), the slot below `n` and the tie's number below
`3 + QW · w`, for any call relation in which the leaf's call and the tie's `pcs_path` call
hold. -/
theorem pqLoopA_in {base κ : ℕ} (hlow : LowDef κ rd) (hn : n ≤ 2 ^ κ)
    (hwκ : 3 + qw * w ≤ 2 ^ κ) (hw4 : w ≤ 4) (hslot : d.slot < n) (htie : d.tie < 3 + qw * w)
    (hleaf : C (pqLeafName base) [eqw, queries * gen ^ d.slot] [d.leaf])
    (hpath : C (pcsPathName d.tie w)
      [d.leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap, flags]
      [d.tied]) :
    BlockIn C rd (pqIterVal rd w n links queries eqw tabs cap flags j d)
      (pqIterLoads links queries j d) (pqLoopA base w) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = pqIterVal rd w n links queries eqw tabs cap flags j d := ⟨_, rfl⟩
  rw [← hσ]
  have hv : ∀ c (_ : c < 25), σ (.n (pqT + c)) = (pqIterVals rd w n links queries j d).getD c 0 :=
    fun c hc ↦ by rw [hσ]; exact pqIterVal_at hc
  have h8 : pcsRec = 8 := rfl
  have hq6 : qw = 6 := qw_eq
  have xXi : σ pqXi = gen ^ j := by rw [hσ]; exact pqIterVal_xi
  have xBound : σ pqBound = gen ^ n := by rw [hσ]; exact pqIterVal_bound
  have xLinks : σ pqLinks = links := by rw [hσ]; exact pqIterVal_links
  have xQueries : σ pqQueries = queries := by rw [hσ]; exact pqIterVal_queries
  have xNLast : σ pqNLast = gen ^ (n - 1) := by rw [hσ]; exact pqIterVal_nLast
  have xEqw : σ pqEqw = eqw := by rw [hσ]; exact pqIterVal_eqw
  have v0 : σ (.n pqT) = gen ^ (2 * j) := hv 0 (by decide)
  have v1 : σ (.n (pqT + 1)) = gen ^ (4 * j) := hv 1 (by decide)
  have v2 : σ (.n (pqT + 2)) = gen ^ (pcsRec * j) := hv 2 (by decide)
  have vPrev : σ pqPrev = links * gen ^ (pcsRec * j) := hv 3 (by decide)
  have vSlot : σ (.n pqSlot) = gen ^ d.slot := hv 4 (by decide)
  have vTie : σ pqTie = gen ^ d.tie := hv 5 (by decide)
  have v6 : σ (.n (pqSlot + 2)) = gen ^ (n - 1 - d.slot) := hv 6 (by decide)
  have v7 : σ (.n (pqSlot + 3)) = rdw rd d.slot := hv 7 (by decide)
  have v8 : σ (.n (pqSlot + 4)) = rdw rd (n - 1 - d.slot) := hv 8 (by decide)
  have vQuery : σ pqQuery = queries * gen ^ d.slot := hv 9 (by decide)
  have vLeaf : σ pqLeaf = d.leaf := hv 10 (by decide)
  have vWins : σ (.n pqW) = d.wins := hv 11 (by decide)
  have vFold : σ pqFold = d.fold := hv 12 (by decide)
  have v13 : σ (.n (pqW + 2)) = gen ^ (2 + qw * w) := hv 13 (by decide)
  have v14 : σ (.n (pqW + 3)) = gen ^ (2 + qw * w - d.tie) := hv 14 (by decide)
  have v15 : σ (.n (pqW + 4)) = rdw rd d.tie := hv 15 (by decide)
  have v16 : σ (.n (pqW + 5)) = rdw rd (2 + qw * w - d.tie) := hv 16 (by decide)
  have v17 : σ (.n (pqW + 6)) = gen ^ pcsRec := hv 17 (by decide)
  have vRec : σ pqRec = pathRecPtr links j := hv 18 (by decide)
  have v20 : σ (.n (pqW + 9)) = gen := hv 20 (by decide)
  have v21 : σ (.n (pqW + 9 + 1)) = gen ^ (j + 1) := hv 21 (by decide)
  have v22 : σ (.n (pqW + 9 + 2)) = gen ^ (j + 1) + gen ^ n := hv 22 (by decide)
  have v23 : σ (.n (pqW + 9 + 3)) = gen := hv 23 (by decide)
  have v24 : σ (.n (pqW + 9 + 4)) = gen ^ (j + 1) := hv 24 (by decide)
  intro s hs
  unfold pqLoopA at hs
  simp only [List.mem_append] at hs
  rcases hs with ((((h | h) | h) | h) | h) | h
  · -- the record before the path's
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · show σ (.n pqT) = σ pqXi * σ pqXi
      rw [v0, xXi, two_mul, pow_add]
    · show σ (.n (pqT + 1)) = σ (.n pqT) * σ (.n pqT)
      rw [v1, v0, ← pow_add]
      congr 1
      omega
    · show σ (.n (pqT + 2)) = σ (.n (pqT + 1)) * σ (.n (pqT + 1))
      rw [v2, v1, ← pow_add, h8]
      congr 1
      omega
    · show σ pqPrev = σ pqLinks * σ (.n (pqT + 2))
      rw [vPrev, xLinks, v2]
  · -- the slot: hinted, range checked below `n`, the query's record, its mark `g^j`
    simp only [oqSlotT, oqSlotA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl | rfl) | rfl
    · trivial
    · show LoadHolds rd (σ (.n pqSlot)) 0 (σ (.n (pqSlot + 3))) ∧
        σ pqNLast = σ (.n pqSlot) * σ (.n (pqSlot + 2)) ∧
        LoadHolds rd (σ (.n (pqSlot + 2))) 0 (σ (.n (pqSlot + 4)))
      rw [vSlot, v6, v7, v8, xNLast, ← pow_add]
      refine ⟨loadHolds_rdw hlow (by omega), ?_, loadHolds_rdw hlow (by omega)⟩
      congr 1
      omega
    · show σ pqQuery = σ pqQueries * σ (.n pqSlot)
      rw [vQuery, xQueries, vSlot]
    · show (σ pqQuery, qMark, σ pqXi) ∈ pqIterLoads links queries j d
      rw [vQuery, xXi]
      simp [pqIterLoads]
  · -- the leaf
    obtain rfl := List.mem_singleton.mp h
    show C (pqLeafName base) [σ pqEqw, σ pqQuery] [σ pqLeaf]
    rw [xEqw, vQuery, vLeaf]
    exact hleaf
  · -- the record's cells, the tie's range check, the path's record
    simp only [pqRecordA, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (σ pqQuery, qWins, σ (.n pqW)) ∈ pqIterLoads links queries j d
      rw [vQuery, vWins]
      simp [pqIterLoads]
    · show (σ pqPrev, pcsRec + recWins, σ (.n pqW)) ∈ pqIterLoads links queries j d
      rw [vPrev, vWins]
      simp [pqIterLoads]
    · show (σ pqQuery, qFold, σ pqFold) ∈ pqIterLoads links queries j d
      rw [vQuery, vFold]
      simp [pqIterLoads]
    · show (σ pqPrev, pcsRec + recFold, σ pqFold) ∈ pqIterLoads links queries j d
      rw [vPrev, vFold]
      simp [pqIterLoads]
    · show (σ pqPrev, pcsRec + recLeaf, σ pqLeaf) ∈ pqIterLoads links queries j d
      rw [vPrev, vLeaf]
      simp [pqIterLoads]
    · show σ (.n (pqW + 2)) = word (2 ^ (2 + qw * w)) 0
      rw [v13, word_two_pow (by rw [hq6]; omega)]
    · show LoadHolds rd (σ pqTie) 0 (σ (.n (pqW + 4))) ∧
        σ (.n (pqW + 2)) = σ pqTie * σ (.n (pqW + 3)) ∧
        LoadHolds rd (σ (.n (pqW + 3))) 0 (σ (.n (pqW + 5)))
      rw [vTie, v13, v14, v15, v16, ← pow_add]
      refine ⟨loadHolds_rdw hlow (by omega), ?_, loadHolds_rdw hlow (by omega)⟩
      congr 1
      omega
    · show σ (.n (pqW + 6)) = word (2 ^ pcsRec) 0
      rw [v17, word_two_pow (by decide)]
    · show σ pqRec = σ pqPrev * σ (.n (pqW + 6))
      rw [vRec, vPrev, v17, pathRecPtr_eq]
  · -- the tie's `pcs_path`
    obtain rfl := List.mem_singleton.mp h
    have hlen : d.tie < (pqPathNames w).length := by rw [length_pqPathNames]; exact htie
    refine ⟨d.tie, hlen, by rw [vTie, gen_pow_eq_ofK], ?_⟩
    rw [pqPathNames_getElem hlen, hσ, pqIterVal_pathArgs.1, pqIterVal_pathArgs.2]
    exact hpath
  · -- the guard
    simp only [pqGuardA, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · show σ (.n (pqW + 9)) = word 2 0
      rw [v20, word_gen]
    · show σ (.n (pqW + 9 + 1)) = σ pqXi * σ (.n (pqW + 9))
      rw [v21, xXi, v20, pow_succ]
    · show σ (.n (pqW + 9 + 2)) = σ (.n (pqW + 9 + 1)) + σ pqBound
      rw [v22, v21, xBound]
    · show σ (.n (pqW + 9 + 3)) = word 2 0
      rw [v23, word_gen]
    · show σ (.n (pqW + 9 + 4)) = σ pqXi * σ (.n (pqW + 9 + 3))
      rw [v24, xXi, v23, pow_succ]

/-- An iteration is atoms, a call and a dispatch. A copy of `pqLoopA_flatC`
(`B1/Pcs/QueriesSound.lean`), which this module does not import. -/
theorem pqLoopA_flatC' (base w : ℕ) : FlatC (pqLoopA base w) := by
  intro x hx
  unfold pqLoopA at hx
  simp only [List.mem_append] at hx
  rcases hx with ((((h | h) | h) | h) | h) | h
  · exact Or.inl (allAtoms_atoms [_, _, _, _] x h)
  · exact Or.inl (oqSlotT_atoms _ _ _ _ x h)
  · obtain rfl := List.mem_singleton.mp h
    exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
  · exact Or.inl (allAtoms_atoms [_, _, _, _, _, _, _, _, _] x h)
  · obtain rfl := List.mem_singleton.mp h
    exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))
  · exact Or.inl (allAtoms_atoms [_, _, _, _, _] x h)

/-- **The iteration's one dispatch is on the tie's number**, in range (`DispOk`). -/
theorem pqIterVal_dispOk {base : ℕ} (htie : d.tie < 3 + qw * w) (hw4 : w ≤ 4) :
    ∀ s ∈ pqLoopA base w, DispOk (pqIterVal rd w n links queries eqw tabs cap flags j d) s := by
  intro s hs
  unfold pqLoopA at hs
  simp only [List.mem_append] at hs
  rcases hs with ((((h | h) | h) | h) | h) | h
  · obtain ⟨a, rfl⟩ := allAtoms_atoms [_, _, _, _] s h
    trivial
  · obtain ⟨a, rfl⟩ := oqSlotT_atoms _ _ _ _ s h
    trivial
  · obtain rfl := List.mem_singleton.mp h
    trivial
  · obtain ⟨a, rfl⟩ := allAtoms_atoms [_, _, _, _, _, _, _, _, _] s h
    trivial
  · obtain rfl := List.mem_singleton.mp h
    have h6 : qw = 6 := qw_eq
    exact ⟨d.tie, by rw [length_pqPathNames]; exact htie, by rw [h6] at htie; omega,
      by rw [pqIterVal_tie, gen_pow_eq_ofK]⟩
  · obtain ⟨a, rfl⟩ := allAtoms_atoms [_, _, _, _, _] s h
    trivial

/-- **The iteration's statements hold at its frame**, on a memory holding its loads. -/
theorem pqLoopA_holds {base κ : ℕ} (hlow : LowDef κ rd) (hn : n ≤ 2 ^ κ)
    (hwκ : 3 + qw * w ≤ 2 ^ κ) (hw4 : w ≤ 4) (hslot : d.slot < n) (htie : d.tie < 3 + qw * w)
    (hloads : LoadsHeld rd (pqIterLoads links queries j d))
    (hleaf : C (pqLeafName base) [eqw, queries * gen ^ d.slot] [d.leaf])
    (hpath : C (pcsPathName d.tie w)
      [d.leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap, flags]
      [d.tied]) :
    BlockOkC C rd (pqIterVal rd w n links queries eqw tabs cap flags j d) (pqLoopA base w) :=
  (pqLoopA_in hlow hn hwκ hw4 hslot htie hleaf hpath).blockOkC hloads

/-- **The loop helper's body holds at the frame**, returning nothing: the iteration's statements
(`pqLoopA_holds`), and the next call where a path is left. -/
theorem pqLoopT_holds {base κ : ℕ} {loop : FnId} (hlow : LowDef κ rd) (hn : n ≤ 2 ^ κ)
    (hwκ : 3 + qw * w ≤ 2 ^ κ) (hw4 : w ≤ 4) (hj : j < n) (hslot : d.slot < n)
    (htie : d.tie < 3 + qw * w) (hloads : LoadsHeld rd (pqIterLoads links queries j d))
    (hleaf : C (pqLeafName base) [eqw, queries * gen ^ d.slot] [d.leaf])
    (hpath : C (pcsPathName d.tie w)
      [d.leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap, flags]
      [d.tied])
    (hnext : j + 1 < n → C loop (pqLoopArgs n links queries eqw tabs cap flags (j + 1)) []) :
    Stmt.HoldsList C rd (pqIterVal rd w n links queries eqw tabs cap flags j d)
      (pqLoopT base w loop) False (fun rs ↦ rs = []) := by
  unfold pqLoopT
  rw [holdsList_append, holdsList_flatC (pqLoopA_flatC' _ _)]
  refine ⟨pqLoopA_holds hlow hn hwκ hw4 hslot htie hloads hleaf hpath, ?_⟩
  show IsInK (pqIterVal rd w n links queries eqw tabs cap flags j d (.n (pqW + 11))) ∧
    (pqIterVal rd w n links queries eqw tabs cap flags j d (.n (pqW + 11)) ≠ 0 →
      C loop ((pqNextArgs (pqW + 9)).map
        (pqIterVal rd w n links queries eqw tabs cap flags j d)) []) ∧
    ([] : List E) = []
  rw [pqIterVal_guard, pqIterVal_next]
  refine ⟨isInK_add (gen_pow_isInK _) (gen_pow_isInK _), fun hne ↦ hnext ?_, rfl⟩
  by_contra hge
  exact hne (by rw [show j + 1 = n by omega, e_add_self])

end Iter

/-! ## The function -/

/-- **The function's values from `pqmT`**: the links' size `(n_g · g)^PCS_REC`, their address,
the `0` of the record before the first, `n_last`, the loop's guard `1 + n_g` and start `1`, and
the `0` returned. -/
noncomputable def pqMainVals (n : ℕ) (links : E) : List E :=
  [gen, gen ^ (n + 1), gen ^ (2 * (n + 1)), gen ^ (4 * (n + 1)), gen ^ (pcsRec * (n + 1)), links,
    0, oqGInv, gen ^ (n - 1), 1, 1 + gen ^ n, 1, 0]

/-- **The frame of `pcs_queries`**, its records at `links`. -/
noncomputable def pqMainVal (n : ℕ) (cap flags eqw queries tabs links : E) : Val :=
  setl (Val.ofArgs [cap, flags, eqw, queries, tabs, gen ^ n]) pqmT (pqMainVals n links)

/-- **What the function loads**: the windows pointer of the record before the first, `0`. -/
def pqMainLoads (links : E) : Loads := [(links, recWins, 0)]

/-- The function's statements before its return: the start, the loop's call, the `0`. -/
def pqMainPre (loop : FnId) : List Stmt :=
  pqMainA ⧺ [.callIf (.n (pqmT + 10)) loop (.n (pqmT + 11) :: pqMainRest),
    .atom (.const (.n (pqmT + 12)) (word 0 0))]

theorem pqMainT_eq (loop : FnId) : pqMainT loop = pqMainPre loop ⧺ [.ret [.n (pqmT + 12)]] := by
  rw [pqMainT, pqMainPre, List.append_assoc]
  rfl

section Main

variable {n : ℕ} {cap flags eqw queries tabs links : E}

theorem pqMainVal_at {c : ℕ} (hc : c < 13) :
    pqMainVal n cap flags eqw queries tabs links (.n (pqmT + c)) =
      (pqMainVals n links).getD c 0 :=
  setl_at (by rw [show (pqMainVals n links).length = 13 from rfl]; exact hc)

theorem pqMainVal_arg {i : ℕ} (hi : i < 6) :
    pqMainVal n cap flags eqw queries tabs links (.n i) =
      ([cap, flags, eqw, queries, tabs, gen ^ n] : List E).getD i 0 :=
  setl_below (by rw [pqmT_eq]; exact hi)

theorem pqMainVal_cap : pqMainVal n cap flags eqw queries tabs links pqmCap = cap :=
  pqMainVal_arg (i := 0) (by decide)

theorem pqMainVal_flags : pqMainVal n cap flags eqw queries tabs links pqmFlags = flags :=
  pqMainVal_arg (i := 1) (by decide)

theorem pqMainVal_eqw : pqMainVal n cap flags eqw queries tabs links pqmEqw = eqw :=
  pqMainVal_arg (i := 2) (by decide)

theorem pqMainVal_queries : pqMainVal n cap flags eqw queries tabs links pqmQueries = queries :=
  pqMainVal_arg (i := 3) (by decide)

theorem pqMainVal_tabs : pqMainVal n cap flags eqw queries tabs links pqmTabs = tabs :=
  pqMainVal_arg (i := 4) (by decide)

theorem pqMainVal_n : pqMainVal n cap flags eqw queries tabs links pqmN = gen ^ n :=
  pqMainVal_arg (i := 5) (by decide)

/-- **The frame's parameters are the function's arguments.** -/
theorem pqMainVal_params :
    pqMainParams.map (pqMainVal n cap flags eqw queries tabs links) =
      [cap, flags, eqw, queries, tabs, gen ^ n] := by
  simp only [pqMainParams, List.map_cons, List.map_nil]
  rw [pqMainVal_cap, pqMainVal_flags, pqMainVal_eqw, pqMainVal_queries, pqMainVal_tabs,
    pqMainVal_n]

/-- The frame's address of the records. -/
theorem pqMainVal_links : pqMainVal n cap flags eqw queries tabs links pqmLinks = links :=
  pqMainVal_at (c := 5) (by decide)

/-- **The records' size in the frame** is `PCS_REC · (n + 1)` words, in the exponent. -/
theorem pqMainVal_size (hn : pcsRec * (n + 1) < 2 ^ 64 - 1) :
    logG (pqMainVal n cap flags eqw queries tabs links (.n (pqmT + 4))) = pcsRec * (n + 1) := by
  rw [show pqMainVal n cap flags eqw queries tabs links (.n (pqmT + 4)) =
    gen ^ (pcsRec * (n + 1)) from pqMainVal_at (c := 4) (by decide), logG_gen_pow hn]

/-- The loop's guard in the frame: `1 + n_g`. -/
theorem pqMainVal_guard :
    pqMainVal n cap flags eqw queries tabs links (.n (pqmT + 10)) = 1 + gen ^ n :=
  pqMainVal_at (c := 10) (by decide)

/-- **The loop is entered**: its guard is nonzero for `n ≥ 1` queries. -/
theorem pqMainVal_guard_ne (hn0 : 0 < n) (hn : n < 2 ^ 64 - 1) :
    pqMainVal n cap flags eqw queries tabs links (.n (pqmT + 10)) ≠ 0 := by
  rw [pqMainVal_guard, Ne, e_add_eq_zero_iff]
  intro h
  have := (gen_pow_eq_one_iff hn).mp h.symm
  omega

/-- **The loop's first call's words are the loop's arguments at the first path.** -/
theorem pqMainVal_first :
    (V.n (pqmT + 11) :: pqMainRest).map (pqMainVal n cap flags eqw queries tabs links) =
      pqLoopArgs n links queries eqw tabs cap flags 0 := by
  simp only [pqMainRest, List.map_cons, List.map_nil]
  rw [pqMainVal_links, pqMainVal_n, pqMainVal_queries, pqMainVal_eqw, pqMainVal_tabs,
    pqMainVal_cap, pqMainVal_flags,
    show pqMainVal n cap flags eqw queries tabs links (.n (pqmT + 11)) = 1 from
      pqMainVal_at (c := 11) (by decide),
    show pqMainVal n cap flags eqw queries tabs links pqmNLast = gen ^ (n - 1) from
      pqMainVal_at (c := 8) (by decide)]
  rw [pqLoopArgs, pow_zero]

/-- The function's returned word in the frame. -/
theorem pqMainVal_ret :
    [V.n (pqmT + 12)].map (pqMainVal n cap flags eqw queries tabs links) = [0] := by
  simp only [List.map_cons, List.map_nil]
  rw [show pqMainVal n cap flags eqw queries tabs links (.n (pqmT + 12)) = 0 from
    pqMainVal_at (c := 12) (by decide)]

theorem pqMainA_atoms : AllAtoms pqMainA :=
  allAtoms_atoms [_, _, _, _, _, _, _, _, _, _, _, _, _]

/-- The loads of the function's statements: pointer and offset. -/
theorem pqMainPre_loadS (loop : FnId) :
    (pqMainPre loop).filterMap Stmt.loadS = [(pqmLinks, recWins)] := rfl

/-- **Every load of the function is one of `pqMainLoads`**, at its frame. -/
theorem pqMainPre_loads (loop : FnId) :
    ∀ q ∈ (pqMainPre loop).filterMap Stmt.loadS, ∃ v,
      (pqMainVal n cap flags eqw queries tabs links q.1, q.2, v) ∈ pqMainLoads links := by
  intro q hq
  rw [pqMainPre_loadS] at hq
  obtain rfl := List.mem_singleton.mp hq
  exact ⟨0, by rw [pqMainVal_links]; simp [pqMainLoads]⟩

/-- **The function's body holds at its frame**, returning `0`: for `n ≥ 1` queries, on a memory
holding the function's load, and for any call relation holding the loop's call from the first
path. -/
theorem pqMainT_holds {loop : FnId} (hn : 0 < n) (hloads : LoadsHeld rd (pqMainLoads links))
    (hloop : C loop (pqLoopArgs n links queries eqw tabs cap flags 0) []) :
    Stmt.HoldsList C rd (pqMainVal n cap flags eqw queries tabs links) (pqMainT loop) False
      (fun rs ↦ rs = [0]) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = pqMainVal n cap flags eqw queries tabs links := ⟨_, rfl⟩
  have hv : ∀ c (_ : c < 13), σ (.n (pqmT + c)) = (pqMainVals n links).getD c 0 :=
    fun c hc ↦ by rw [hσ]; exact pqMainVal_at hc
  have h8 : pcsRec = 8 := rfl
  have hfirst : LoadHolds rd links recWins 0 := hloads (_, _, _) (by simp [pqMainLoads])
  have xN : σ pqmN = gen ^ n := by rw [hσ]; exact pqMainVal_n
  have v0 : σ (.n pqmT) = gen := hv 0 (by decide)
  have v1 : σ (.n (pqmT + 1)) = gen ^ (n + 1) := hv 1 (by decide)
  have v2 : σ (.n (pqmT + 2)) = gen ^ (2 * (n + 1)) := hv 2 (by decide)
  have v3 : σ (.n (pqmT + 3)) = gen ^ (4 * (n + 1)) := hv 3 (by decide)
  have v4 : σ (.n (pqmT + 4)) = gen ^ (pcsRec * (n + 1)) := hv 4 (by decide)
  have vLinks : σ pqmLinks = links := hv 5 (by decide)
  have v6 : σ (.n (pqmT + 6)) = 0 := hv 6 (by decide)
  have v7 : σ (.n (pqmT + 7)) = oqGInv := hv 7 (by decide)
  have vNLast : σ pqmNLast = gen ^ (n - 1) := hv 8 (by decide)
  have v9 : σ (.n (pqmT + 9)) = 1 := hv 9 (by decide)
  have v10 : σ (.n (pqmT + 10)) = 1 + gen ^ n := hv 10 (by decide)
  have v11 : σ (.n (pqmT + 11)) = 1 := hv 11 (by decide)
  unfold pqMainT
  rw [holdsList_append, holdsList_atoms pqMainA_atoms]
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · rw [← hσ]
    simp only [pqMainA, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show σ (.n pqmT) = word 2 0
      rw [v0, word_gen]
    · show σ (.n (pqmT + 1)) = σ pqmN * σ (.n pqmT)
      rw [v1, xN, v0, pow_succ]
    · show σ (.n (pqmT + 2)) = σ (.n (pqmT + 1)) * σ (.n (pqmT + 1))
      rw [v2, v1, two_mul, pow_add]
    · show σ (.n (pqmT + 3)) = σ (.n (pqmT + 2)) * σ (.n (pqmT + 2))
      rw [v3, v2, ← pow_add]
      congr 1
      omega
    · show σ (.n (pqmT + 4)) = σ (.n (pqmT + 3)) * σ (.n (pqmT + 3))
      rw [v4, v3, ← pow_add, h8]
      congr 1
      omega
    · trivial
    · show σ (.n (pqmT + 6)) = word 0 0
      rw [v6, word_zero]
    · show LoadHolds rd (σ pqmLinks) recWins (σ (.n (pqmT + 6)))
      rw [vLinks, v6]
      exact hfirst
    · show σ (.n (pqmT + 7)) = oqGInv
      exact v7
    · show σ pqmNLast = σ pqmN * σ (.n (pqmT + 7))
      rw [vNLast, xN, v7, show gen ^ n = gen ^ (n - 1) * gen by
        rw [← pow_succ, Nat.sub_add_cancel hn], mul_assoc, mul_comm gen, oqGInv_mul_gen, mul_one]
    · show σ (.n (pqmT + 9)) = word 1 0
      rw [v9, word_one]
    · show σ (.n (pqmT + 10)) = σ (.n (pqmT + 9)) + σ pqmN
      rw [v10, v9, xN]
    · show σ (.n (pqmT + 11)) = word 1 0
      rw [v11, word_one]
  · show IsInK (pqMainVal n cap flags eqw queries tabs links (.n (pqmT + 10))) ∧
      (pqMainVal n cap flags eqw queries tabs links (.n (pqmT + 10)) ≠ 0 →
        C loop ((V.n (pqmT + 11) :: pqMainRest).map
          (pqMainVal n cap flags eqw queries tabs links)) []) ∧
      pqMainVal n cap flags eqw queries tabs links (.n (pqmT + 12)) = word 0 0 ∧
      [V.n (pqmT + 12)].map (pqMainVal n cap flags eqw queries tabs links) = [0]
    rw [pqMainVal_first, pqMainVal_guard, pqMainVal_ret,
      show pqMainVal n cap flags eqw queries tabs links (.n (pqmT + 12)) = 0 from
        pqMainVal_at (c := 12) (by decide), word_zero]
    exact ⟨isInK_add (by simpa using gen_pow_isInK 0) (gen_pow_isInK _), fun _ ↦ hloop, rfl,
      rfl⟩

end Main

/-! ## On the relation -/

/-- **What the memory holds for the `j`-th path's iteration**, of a level of `n` queries and `w`
windows, on the path's record `pathRecPtr links j`: the query's slot and the tie's number are in
range, the query's record holds the mark `g^j`, the windows pointer and the fold, and the path's
record holds the same windows pointer and fold and the leaf's pointer. -/
structure IterHeld (rd : Reader) (w n : ℕ) (links queries : E) (j : ℕ) (d : PqIter) : Prop where
  slot_lt : d.slot < n
  tie_lt : d.tie < 3 + qw * w
  mark : LoadHolds rd queries (qMark + d.slot) (gen ^ j)
  qwins : LoadHolds rd queries (qWins + d.slot) d.wins
  qfold : LoadHolds rd queries (qFold + d.slot) d.fold
  rwins : LoadHolds rd (pathRecPtr links j) recWins d.wins
  rfold : LoadHolds rd (pathRecPtr links j) recFold d.fold
  rleaf : LoadHolds rd (pathRecPtr links j) recLeaf d.leaf

section Rel

variable {base w n κ : ℕ} {cap flags eqw queries tabs links : E}

/-- A cell of the path's record, read through the record before it. -/
theorem loadHolds_prev {j off : ℕ} {v : E} (h : LoadHolds rd (pathRecPtr links j) off v) :
    LoadHolds rd (links * gen ^ (pcsRec * j)) (pcsRec + off) v := by
  rw [pathRecPtr, loadHolds_mul_gen_pow, Nat.mul_succ, Nat.add_assoc] at h
  rw [loadHolds_mul_gen_pow]
  exact h

/-- A cell of a query's record, read through the record. -/
theorem loadHolds_query {slot off : ℕ} {v : E} (h : LoadHolds rd queries (off + slot) v) :
    LoadHolds rd (queries * gen ^ slot) off v := by
  rw [loadHolds_mul_gen_pow, Nat.add_comm]
  exact h

/-- **A memory holding an iteration's words holds its loads.** -/
theorem IterHeld.loads {j : ℕ} {d : PqIter} (h : IterHeld rd w n links queries j d) :
    LoadsHeld rd (pqIterLoads links queries j d) := by
  intro x hx
  simp only [pqIterLoads, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact loadHolds_query h.mark
  · exact loadHolds_query h.qwins
  · exact loadHolds_prev h.rwins
  · exact loadHolds_query h.qfold
  · exact loadHolds_prev h.rfold
  · exact loadHolds_prev h.rleaf

variable {D : ℕ → PqIter}

/-- **The loop from the `j`-th path on**, on the relation: with `t` paths after it. -/
theorem pqLoop_rel (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hlow : LowDef κ rd)
    (hn : n ≤ 2 ^ κ) (hwκ : 3 + qw * w ≤ 2 ^ κ)
    (hD : ∀ j < n, IterHeld rd w n links queries j (D j))
    (hleaf : ∀ j < n, coreProgram.Rel rd (pqLeafName base)
      [eqw, queries * gen ^ (D j).slot] [(D j).leaf])
    (hpath : ∀ j < n, coreProgram.Rel rd (pcsPathName (D j).tie w)
      [(D j).leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap,
        flags] [(D j).tied]) :
    ∀ (t j : ℕ), j + t + 1 = n →
      coreProgram.Rel rd (pqLoopName base w) (pqLoopArgs n links queries eqw tabs cap flags j) []
  | t, j, hN => by
    obtain ⟨-, fl, hfl, hpl, hbl⟩ := pcsQueries_shape hb hw1 hw4
    refine (rel_iff_sem hfl _ _).mpr
      ⟨pqIterVal rd w n links queries eqw tabs cap flags j (D j), ?_, ?_⟩
    · rw [hpl]
      exact pqIterVal_params
    · rw [hbl]
      have hjn : j < n := by omega
      refine pqLoopT_holds hlow hn hwκ hw4 hjn (hD j hjn).slot_lt (hD j hjn).tie_lt
        (hD j hjn).loads (hleaf j hjn) (hpath j hjn) fun hlt ↦ ?_
      cases t with
      | zero => omega
      | succ t => exact pqLoop_rel hb hw1 hw4 hlow hn hwκ hD hleaf hpath t (j + 1) (by omega)

/-- **`pcs_queries` holds on the honest words**, at the base `base` and `w` windows, for `n ≥ 1`
queries: on a memory defined below `2^κ` whose record before the first has the windows pointer
`0` and which holds each path's words (`IterHeld`), from the leaves' and the paths' calls. -/
theorem pcsQueries_rel_of (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hlow : LowDef κ rd)
    (hn : n ≤ 2 ^ κ) (hwκ : 3 + qw * w ≤ 2 ^ κ) (hn0 : 0 < n)
    (hfirst : LoadHolds rd links recWins 0)
    (hD : ∀ j < n, IterHeld rd w n links queries j (D j))
    (hleaf : ∀ j < n, coreProgram.Rel rd (pqLeafName base)
      [eqw, queries * gen ^ (D j).slot] [(D j).leaf])
    (hpath : ∀ j < n, coreProgram.Rel rd (pcsPathName (D j).tie w)
      [(D j).leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap,
        flags] [(D j).tied]) :
    coreProgram.Rel rd (pqName base w) [cap, flags, eqw, queries, tabs, gen ^ n] [0] := by
  obtain ⟨⟨fm, hfm, hpm, hbm⟩, -⟩ := pcsQueries_shape hb hw1 hw4
  refine (rel_iff_sem hfm _ _).mpr ⟨pqMainVal n cap flags eqw queries tabs links, ?_, ?_⟩
  · rw [hpm]
    exact pqMainVal_params
  · rw [hbm]
    refine pqMainT_holds hn0 (fun x hx ↦ ?_)
      (pqLoop_rel hb hw1 hw4 hlow hn hwκ hD hleaf hpath (n - 1) 0 (by omega))
    obtain rfl := List.mem_singleton.mp hx
    exact hfirst

end Rel

/-! ## On the record chain -/

/-- **A walked path's tie has a number the loop's range check passes**: below `3 + depth`, for a
path of `depth` levels below the cap that passes the guest's checks. -/
theorem _root_.LeanPcs.Walked.Ok.code_lt {H : LeanVM.Protocol.Compile.Bytes → Digest320}
    {capOf : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop} {depth height : ℕ} {ws : List Walked}
    {j : ℕ} {p : Walked} (h : p.Ok H capOf flag depth height ws j) : p.tie.code < 3 + depth := by
  have ht := h.tie
  cases hp : p.tie with
  | first => exact Nat.lt_add_right _ (by decide)
  | cap => exact Nat.lt_add_right _ (by decide)
  | same => exact Nat.lt_add_right _ (by decide)
  | level d =>
    rw [hp] at ht
    obtain ⟨hd, -⟩ := ht
    show d + 3 < 3 + depth
    omega

/-- **The query the `j`-th path opens is held at the slot `slot`**, of a level of `n` queries: its
record holds the mark `g^j`, the row's fold, and the windows pointer the path's record holds. -/
structure SlotHeld (rd : Reader) (n : ℕ) (queries links : E) (j slot : ℕ) (fold : E) : Prop where
  slot_lt : slot < n
  mark : LoadHolds rd queries (qMark + slot) (gen ^ j)
  fold : LoadHolds rd queries (qFold + slot) fold
  wins : ∃ wins, LoadHolds rd queries (qWins + slot) wins ∧
    LoadHolds rd (pathRecPtr links j) recWins wins

section Chain

variable {base w cd n κ : ℕ} {cap flags eqw queries tabs links : E}

/-- **`pcs_queries` holds on a level's record chain**, at the base `base` and `w` windows, for
`n ≥ 1` queries walked as the paths `ws`: on a memory defined below `2^κ` holding the chain
(`ChainHeld`) and each path's query (`SlotHeld`), the ties' numbers below `3 + QW · w`, from the
leaf's call and the path's call of each path, on the leaf's pointer its record holds. -/
theorem pcsQueries_rel (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hlow : LowDef κ rd)
    (hn : n ≤ 2 ^ κ) (hwκ : 3 + qw * w ≤ 2 ^ κ) (hn0 : 0 < n) {ws : List Walked}
    {folds : List E} (hlen : ws.length = n) (hchain : ChainHeld rd w cd links ws folds)
    (hties : ∀ j (hj : j < ws.length), ws[j].tie.code < 3 + qw * w) {slots : ℕ → ℕ}
    (hslots : ∀ j < n, SlotHeld rd n queries links j (slots j) (folds.getD j 0))
    (hleaf : ∀ j < n, ∀ leaf, LoadHolds rd (pathRecPtr links j) recLeaf leaf →
      coreProgram.Rel rd (pqLeafName base) [eqw, queries * gen ^ slots j] [leaf])
    (hpath : ∀ j (hj : j < ws.length), ∀ leaf, LoadHolds rd (pathRecPtr links j) recLeaf leaf →
      coreProgram.Rel rd (pcsPathName ws[j].tie.code w)
        [leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap, flags]
        [0]) :
    coreProgram.Rel rd (pqName base w) [cap, flags, eqw, queries, tabs, gen ^ n] [0] := by
  -- each path's data: its query's slot and windows pointer, its record's fold and leaf pointer
  have hex : ∀ j, ∃ d : PqIter, ∀ hj : j < ws.length,
      IterHeld rd w n links queries j d ∧ d.slot = slots j ∧ d.tie = ws[j].tie.code ∧
        d.tied = 0 := by
    intro j
    by_cases hj : j < ws.length
    · obtain ⟨_, leaf, hrec, -, -, -⟩ := hchain.2 j hj
      have hs := hslots j (hlen ▸ hj)
      obtain ⟨wins, hqw, hrw⟩ := hs.wins
      exact ⟨⟨slots j, ws[j].tie.code, wins, folds.getD j 0, leaf, 0⟩, fun _ ↦
        ⟨⟨hs.slot_lt, hties j hj, hs.mark, hqw, hs.fold, hrw, hrec.fold, hrec.leaf⟩, rfl, rfl,
          rfl⟩⟩
    · exact ⟨⟨0, 0, 0, 0, 0, 0⟩, fun h ↦ absurd h hj⟩
  choose D hD using hex
  refine pcsQueries_rel_of (D := D) hb hw1 hw4 hlow hn hwκ hn0 hchain.1
    (fun j hj ↦ (hD j (hlen ▸ hj)).1) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · obtain ⟨hI, hs, -, -⟩ := hD j (hlen ▸ hj)
    rw [hs]
    exact hleaf j hj _ hI.rleaf
  · obtain ⟨hI, -, ht, hz⟩ := hD j (hlen ▸ hj)
    rw [ht, hz]
    exact hpath j (hlen ▸ hj) _ hI.rleaf

end Chain

end

end LeanVM.Guest.B1.Pcs
