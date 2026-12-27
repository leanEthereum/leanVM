/-
  LeanVM.Guest.B1.LeanPcs.Tree

  `lean_pcs_tree`: a level's eq table, its cap checked up to its root, and its queries walked into it.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Cap
public import LeanVM.Guest.B1.LeanPcs.PathSlots
public import LeanVM.Guest.B1.Whir.LqSound
public import LeanVM.Core.StmtsAppend
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_tree__L»
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# A leanPCS level's tree

`lean_pcs_tree(queries, alphas, tabs, n_g, capsel, wsel)`, specialized on the level's base and fold
rounds, allocates and writes what the level's rows fold by, as `level_queries` does (`lqTabT`:
level `0`'s weights, a later level's eq table), has the cap allocated, hinted and checked
(`lean_pcs_cap_hints`, by the cap's depth, which returns the cap and the pointers to its leaves and
their flags), has the queries opened and walked into the cap's leaves (`lean_pcs_queries`, by the
windows below the cap), and returns the root's three cells.

* `ptBody`, `ptCheck_all`: the two deployed specializations are one template, its table
  `level_queries`' (`lqTabT`, in the buffer at value `7`);
* `ptCap`: the value of the frame that holds the cap's buffer, the pointers to its leaves and to
  their flags the next two;
* `lqTabT_atoms`, `ptPre_mem`: the body before its return is atoms and two dispatches;
* `holdsList_ptCalls`, **`pt_unfold`**: what the body gives under any call relation, at its
  valuation: the fold table (`FoldTabAt`), the two dispatches' arms and the root's cells;
* `capHints_arm`: the arm of `lean_pcs_cap_hints` a selector names returns the cap of its depth,
  checked, with the pointers to its leaves and their flags;
* **`pt_sound_at`**: under a call relation below the program's, for a cap of `cd` levels and `w`
  windows below it: the fold table, `CapHeap` of the cap in memory for some flags' buffer, the
  `lean_pcs_queries` call on the cap's leaves, and the returned words, the cells of the cap's node `1`;
* `capLeaf_of_flag`, **`treeOpens_of_cap_queries_marks`**: a leaf the walk flags is flagged in the cap
  and has its node, so the cap's checks and the queries' paths (`MeaningLeanPcsQueries`) open the
  level's tree against the cap's root, with each query's path the one its mark names: the phase
  the witness reads;
* `treeFn_mem`, `levelFolds_eq`, `rowLen_level`, `leanPcsQueriesFns_getElem`: a level's
  specializations are deployed ones, at its base, folds and windows.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Whir (lqTabT lqTabEnd lqTabOff eqwT eqTreeT eqLevels eqLevel osHeap gw AllOk)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

/-! ## The template -/

/-- `lean_pcs_cap_hints`' functions, by the cap's depth from `LEAN_PCS_CAP_MIN`. -/
def capHintsFns : List FnId := capHintsNames.map (·.1)

/-- `lean_pcs_queries`' functions of a base, by the windows below the cap less one. -/
def leanPcsQueriesFns : ℕ → List FnId
  | 0 => [fn_idx% «lean_pcs_queries__L0_L1», fn_idx% «lean_pcs_queries__L0_L2»,
      fn_idx% «lean_pcs_queries__L0_L3», fn_idx% «lean_pcs_queries__L0_L4»]
  | _ => [fn_idx% «lean_pcs_queries__L1_L1», fn_idx% «lean_pcs_queries__L1_L2»,
      fn_idx% «lean_pcs_queries__L1_L3», fn_idx% «lean_pcs_queries__L1_L4»]

/-- `lean_pcs_tree`'s range checks of its two selectors, from the value `k`: the cap's below `32`
depths, the windows' below `8`. -/
def ptChecks (k : ℕ) : List Stmt :=
  [.atom (.const (.n k) (word 32 0)),
    .atom (.rangeCheck (.n 4) (.n (k + 1)) (.n (k + 2)) (.n (k + 3)) (.n k)),
    .atom (.const (.n (k + 4)) (word 8 0)),
    .atom (.rangeCheck (.n 5) (.n (k + 5)) (.n (k + 6)) (.n (k + 7)) (.n (k + 4)))]

/-- `lean_pcs_tree`'s calls and loads, from the value `k`: the cap allocated, hinted and checked, its
three returned words the cap and the pointers to its leaves and to their flags, the table's
pointer `off` words on (`eqwT`), the queries walked into the cap's leaves, and the root's cells
loaded. With them, the value that holds the table's pointer and the value of the queries' return,
the root's cells in the three values after it. -/
def ptCalls (k off : ℕ) (queries : List FnId) : List Stmt × ℕ × ℕ :=
  let w := eqwT off (k + 3)
  (.dispatch (.n 4) capHintsFns [] [.n k, .n (k + 1), .n (k + 2)] :: (w.1 ++
    [.dispatch (.n 5) queries [.n (k + 1), .n (k + 2), .n w.2.1, .n 0, .n 2, .n 3] [.n w.2.2],
      .atom (.load (.n (w.2.2 + 1)) (.n k) 3), .atom (.load (.n (w.2.2 + 2)) (.n k) 4),
      .atom (.load (.n (w.2.2 + 3)) (.n k) 5)]), w.2.1, w.2.2)

/-- The values `lean_pcs_tree` returns, the root's three cells, after the value `r`. -/
def ptRets (r : ℕ) : List V := [.n (r + 1), .n (r + 2), .n (r + 3)]

/-- The value of `lean_pcs_tree`'s frame that holds the cap's buffer, at a base and `folds` fold
rounds: the first after the table's and the range checks'. The pointer to the cap's leaves is the
next and the pointer to their flags the one after. -/
def ptCap (base folds : ℕ) : ℕ := lqTabEnd base folds + 8

/-- `lean_pcs_tree`'s calls and loads at a base and `folds` fold rounds. -/
def ptC (base folds : ℕ) : List Stmt × ℕ × ℕ :=
  ptCalls (ptCap base folds) (lqTabOff base folds) (leanPcsQueriesFns base)

/-- **`lean_pcs_tree`'s body before its return** at a base and `folds` fold rounds: what the level's
rows fold by, from the challenges at `alphas` (value `1`) into the buffer at value `7` (`lqTabT`),
the range checks, the calls and the loads. -/
def ptPre (base folds : ℕ) : List Stmt :=
  lqTabT base folds ++ ptChecks (lqTabEnd base folds) ++ (ptC base folds).1

/-- **`lean_pcs_tree`'s body** at a base and `folds` fold rounds. -/
def ptBody (base folds : ℕ) : List Stmt :=
  ptPre base folds ⧺ [.ret (ptRets (ptC base folds).2.2)]

/-- The deployed `lean_pcs_tree__L{base}_L{folds}`: index, base, fold rounds. -/
def leanPcsTreeNames : List (FnId × ℕ × ℕ) :=
  [(fn_idx% «lean_pcs_tree__L0_L5», 0, 5), (fn_idx% «lean_pcs_tree__L1_L6», 1, 6)]

/-- Whether a deployed specialization has the template's parameters and body. -/
noncomputable def ptCheck (p : FnId × ℕ × ℕ) : Bool :=
  fnIs coreProgram p.1 ((List.range 6).map V.n) (ptBody p.2.1 p.2.2)

theorem ptCheck_all : leanPcsTreeNames.all ptCheck = true := by decide +kernel

/-- **A deployed `lean_pcs_tree` is the template.** -/
theorem ptFound {p : FnId × ℕ × ℕ} (hp : p ∈ leanPcsTreeNames) :
    ∃ fn : Fn, coreProgram.find? p.1 = some fn ∧ fn.params = (List.range 6).map V.n ∧
      fn.body = ptBody p.2.1 p.2.2 :=
  fnIs_sound (List.all_eq_true.mp ptCheck_all p hp)

theorem ptChecks_atoms (k : ℕ) : AllAtoms (ptChecks k) := fun s hs ↦ by
  simp only [ptChecks, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- The eq table's levels are atoms. -/
theorem eqLevels_atoms : ∀ (f t k : ℕ), AllAtoms (eqLevels t f k)
  | 0, _, _ => allAtoms_nil
  | f + 1, t, k => by
    rw [eqLevels, eqLevel]
    refine allAtoms_append (allAtoms_append ?_ (allAtoms_map_flatten fun i _ ↦ ?_))
      (eqLevels_atoms f (t + 1) _)
    all_goals ((repeat' apply allAtoms_cons); exact allAtoms_nil)

/-- What a level's rows fold by is written by atoms. -/
theorem lqTabT_atoms (base folds : ℕ) : AllAtoms (lqTabT base folds) := by
  unfold lqTabT
  split
  · refine allAtoms_append ?_ Whir.l0TabA_atoms
    unfold osHeap
    (repeat' apply allAtoms_cons); exact allAtoms_nil
  · unfold eqTreeT osHeap
    refine allAtoms_append ?_ (allAtoms_append ?_ (eqLevels_atoms _ _ _))
    all_goals ((repeat' apply allAtoms_cons); exact allAtoms_nil)

/-- The table's pointer is materialized by atoms. -/
theorem eqwT_atoms (off k : ℕ) : AllAtoms (eqwT off k).1 := by
  unfold eqwT
  split
  · exact allAtoms_nil
  · (repeat' apply allAtoms_cons); exact allAtoms_nil

/-- A statement of `lean_pcs_tree` before its return (`ptPre`): one of its two dispatches, or an
atom. -/
theorem ptPre_mem {base folds : ℕ} {s : Stmt} (h : s ∈ ptPre base folds) :
    s = .dispatch (.n 4) capHintsFns []
        [.n (ptCap base folds), .n (ptCap base folds + 1), .n (ptCap base folds + 2)] ∨
      s = .dispatch (.n 5) (leanPcsQueriesFns base)
        [.n (ptCap base folds + 1), .n (ptCap base folds + 2), .n (ptC base folds).2.1, .n 0,
          .n 2, .n 3] [.n (ptC base folds).2.2] ∨
      ∃ a, s = .atom a := by
  unfold ptPre at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact .inr (.inr (lqTabT_atoms _ _ s h))
    · exact .inr (.inr (ptChecks_atoms _ s h))
  · simp only [ptC, ptCalls, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (eqwT_atoms _ _ s h))
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_, rfl⟩)
    · exact .inr (.inr ⟨_, rfl⟩)
    · exact .inr (.inr ⟨_, rfl⟩)

/-! ## The body, unfolded -/

/-- **What the level's rows fold by, as `lean_pcs_tree` writes it** (`lqTabT`): for `folds` challenges
at `alphas`, the buffer at value `7` holds their fold table where the rows read it. -/
theorem foldTabAt_of_lqTab {C : CallRel} {rd : Reader} {σ : Val} {base folds : ℕ} (hf : 1 ≤ folds)
    (hb6 : base = 1 → folds = 6) (hT : AllOk C rd σ (lqTabT base folds)) {as : List E}
    (hl : as.length = folds) (hal : ReadsAt rd (σ (.n 1)) as) :
    FoldTabAt rd base (σ (.n 7) * gen ^ lqTabOff base folds) as := by
  by_cases hb1 : base = 1
  · rw [lqTabT, ite_eq_left hb1, Whir.allOk_append] at hT
    have := Whir.l0Tab_sound (hl.trans (hb6 hb1)) hal hT.2
    simpa [FoldTabAt, lqTabOff, hb1] using this
  · rw [lqTabT, ite_eq_right hb1] at hT
    have hw := Whir.eqw_of_row (rd := rd) (tab := σ (.n 7)) (alphas := as) (by omega)
      (by rw [hl]; exact Whir.eqTree_sound hf hl hal hT)
    rw [hl] at hw
    simpa [FoldTabAt, lqTabOff, hb1] using hw

/-- **The table's pointer `off` words on is materialized at the value `k`** (`eqwT`): nothing at
no offset, else the offset's power of `g`, then its product with the buffer's pointer. -/
def EqwOk (σ : Val) (off k : ℕ) : Prop :=
  off ≠ 0 → σ (.n k) = gw off ∧ σ (.n (k + 1)) = σ (.n 7) * σ (.n k)

theorem eqwT_zero (k : ℕ) : eqwT 0 k = ([], 7, k) := rfl

theorem eqwT_pos {off : ℕ} (h : off ≠ 0) (k : ℕ) :
    eqwT off k = ([Whir.osCst k (gw off), Whir.osMul (k + 1) 7 k], k + 1, k + 2) := by
  rw [eqwT, ite_eq_right h]

/-- The value of the table's pointer holds it. -/
theorem EqwOk.val {σ : Val} {off k : ℕ} (h : EqwOk σ off k) (hoff : off < u128Bound) :
    σ (.n (eqwT off k).2.1) = σ (.n 7) * gen ^ off := by
  by_cases h0 : off = 0
  · subst h0
    rw [eqwT_zero, pow_zero, mul_one]
  · rw [eqwT_pos h0, (h h0).2, (h h0).1, Whir.gw_eq hoff]

/-- **`lean_pcs_tree`'s calls and loads** at the cap's value `k` and the table's pointer `off` words
on hold exactly where the two dispatches' arms do, the second on the table's pointer, the pointer
is materialized, and the root's three cells are in the values after the queries' return. -/
theorem holdsList_ptCalls {C : CallRel} {rd : Reader} {σ : Val} {k off : ℕ} {queries : List FnId}
    {next : Prop} {kret : List E → Prop} :
    Stmt.HoldsList C rd σ (ptCalls k off queries).1 next kret ↔
      (∃ (j : ℕ) (hj : j < capHintsFns.length), σ (.n 4) = ofK (addressOfIndex j) ∧
        C capHintsFns[j] [] [σ (.n k), σ (.n (k + 1)), σ (.n (k + 2))]) ∧
      EqwOk σ off (k + 3) ∧
      (∃ (j : ℕ) (hj : j < queries.length), σ (.n 5) = ofK (addressOfIndex j) ∧
        C queries[j]
          [σ (.n (k + 1)), σ (.n (k + 2)), σ (.n (eqwT off (k + 3)).2.1), σ (.n 0), σ (.n 2),
            σ (.n 3)] [σ (.n (eqwT off (k + 3)).2.2)]) ∧
      LoadHolds rd (σ (.n k)) 3 (σ (.n ((eqwT off (k + 3)).2.2 + 1))) ∧
      LoadHolds rd (σ (.n k)) 4 (σ (.n ((eqwT off (k + 3)).2.2 + 2))) ∧
      LoadHolds rd (σ (.n k)) 5 (σ (.n ((eqwT off (k + 3)).2.2 + 3))) ∧ next := by
  by_cases h0 : off = 0
  · subst h0
    simp only [ptCalls, eqwT_zero, List.nil_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
      List.map_cons, List.map_nil]
    exact ⟨fun ⟨hc, hq⟩ ↦ ⟨hc, fun h ↦ absurd rfl h, hq⟩, fun ⟨hc, _, hq⟩ ↦ ⟨hc, hq⟩⟩
  · simp only [ptCalls, eqwT_pos h0, Whir.osCst, Whir.osMul, List.cons_append, List.nil_append,
      Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
    exact ⟨fun ⟨hc, c3, m4, hq⟩ ↦ ⟨hc, fun _ ↦ ⟨c3, m4⟩, hq⟩,
      fun ⟨hc, hw, hq⟩ ↦ ⟨hc, (hw h0).1, (hw h0).2, hq⟩⟩

/-- The table's pointer is at most `62` words on. -/
theorem lqTabOff_lt {base folds : ℕ} (hfl : 2 ^ folds - 2 < 64) :
    lqTabOff base folds < u128Bound := by
  have h : lqTabOff base folds < 64 := by
    unfold lqTabOff
    split <;> omega
  exact lt_trans h (by decide)

/-- **`lean_pcs_tree`'s body, unfolded** under a call relation `C` at a valuation `σ`: the fold table
of the challenges at `alphas`; the arm of `lean_pcs_cap_hints` the cap's selector names, which returns
the cap and the pointers to its leaves and to their flags; the arm of `lean_pcs_queries` the windows'
selector names, on those two pointers, the fold table, the query records, the tables and `n_g`;
and the returned words, the three cells of the cap's node `1`. -/
theorem pt_unfold {C : CallRel} {rd : Reader} {σ : Val} {base folds : ℕ} {rets : List E}
    (hf : 1 ≤ folds) (hb6 : base = 1 → folds = 6) (hfl : 2 ^ folds - 2 < 64)
    (hb : Stmt.HoldsList C rd σ (ptBody base folds) False (· = rets)) :
    (∀ as : List E, as.length = folds → ReadsAt rd (σ (.n 1)) as →
        FoldTabAt rd base (σ (.n 7) * gen ^ lqTabOff base folds) as) ∧
      (∃ (j : ℕ) (hj : j < capHintsFns.length), σ (.n 4) = gen ^ j ∧
        C capHintsFns[j] []
          [σ (.n (ptCap base folds)), σ (.n (ptCap base folds + 1)),
            σ (.n (ptCap base folds + 2))]) ∧
      (∃ (j : ℕ) (hj : j < (leanPcsQueriesFns base).length), σ (.n 5) = gen ^ j ∧
        ∃ r, C (leanPcsQueriesFns base)[j]
          [σ (.n (ptCap base folds + 1)), σ (.n (ptCap base folds + 2)),
            σ (.n 7) * gen ^ lqTabOff base folds, σ (.n 0), σ (.n 2), σ (.n 3)] [r]) ∧
      ∃ r0 r1 r2, LoadHolds rd (σ (.n (ptCap base folds))) 3 r0 ∧
        LoadHolds rd (σ (.n (ptCap base folds))) 4 r1 ∧
        LoadHolds rd (σ (.n (ptCap base folds))) 5 r2 ∧ rets = [r0, r1, r2] := by
  unfold ptBody ptPre ptC at hb
  rw [holdsList_append, holdsList_append, holdsList_append, holdsList_atoms (lqTabT_atoms _ _),
    holdsList_atoms (ptChecks_atoms _), holdsList_ptCalls] at hb
  obtain ⟨hT, -, ⟨jc, hjc, hsel, hhint⟩, hw, ⟨j, hj, hwsel, hq⟩, l0, l1, l2, hr⟩ := hb
  simp only [ptCalls, Stmt.HoldsList, Stmt.Holds, ptRets, List.map_cons, List.map_nil] at hr
  rw [hw.val (lqTabOff_lt hfl)] at hq
  have hTok : AllOk C rd σ (lqTabT base folds) := fun s hs ↦ by
    obtain ⟨a, rfl⟩ := lqTabT_atoms _ _ s hs
    exact hT a hs
  exact ⟨fun as hl hal ↦ foldTabAt_of_lqTab hf hb6 hTok hl hal,
    ⟨jc, hjc, by rw [hsel, gen_pow_eq_ofK], hhint⟩, ⟨j, hj, by rw [hwsel, gen_pow_eq_ofK], _, hq⟩,
    _, _, _, l0, l1, l2, hr.symm⟩

/-! ## The cap and the root, at a valuation -/

/-- **The arm of `lean_pcs_cap_hints` a selector names**: under a call relation below the program's,
the arm `j` returns a cap's buffer and the pointers to its leaves and, in some flags' buffer, to
their flags, for a cap of `j + LEAN_PCS_CAP_MIN` levels, and the cap is checked (`CapHeap`). -/
theorem capHints_arm {C : CallRel} {rd : Reader} (hC : CallRel.Le C (coreProgram.Rel rd)) {j : ℕ}
    (hj : j < capHintsFns.length) {cap leaves reached : E}
    (h : C capHintsFns[j] [] [cap, leaves, reached]) :
    ∃ flags : E, leaves = cap * gen ^ (3 * 2 ^ (j + leanPcsCapMin)) ∧
      reached = flags * gen ^ 2 ^ (j + leanPcsCapMin) ∧
      CapHeap rd cap flags (j + leanPcsCapMin) (capNode rd cap) (capFlagAt rd flags) := by
  have hj' : j < capHintsNames.length := by simpa [capHintsFns] using hj
  have hmem : capHintsNames[j] ∈ capHintsNames := List.getElem_mem hj'
  have hj6 : j < 6 := hj'
  have hd : capHintsNames[j].2 = j + leanPcsCapMin := by
    interval_cases j <;> rfl
  have hm : MeaningLeanPcsCapHints (j + leanPcsCapMin) rd [] [cap, leaves, reached] := by
    rw [← hd]
    exact (lean_pcs_cap_hints_holds _ hmem rd [] [cap, leaves, reached]).mp
      (hC _ _ _ (by simpa [capHintsFns] using h))
  have hmin : leanPcsCapMin = 2 := rfl
  obtain ⟨cap', flags', hr, hheap⟩ := capHints_capHeap (by omega)
    (lt_trans (Nat.pow_lt_pow_right (by decide) (by omega : j + leanPcsCapMin < 8)) (by decide)) hm
  simp only [List.cons.injEq, and_true] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  exact ⟨flags', rfl, rfl, hheap⟩

/-- **`lean_pcs_tree`'s body under a call relation below the program's**, at a valuation `σ`, for a cap
of `cd` levels (`capsel = g^(cd - LEAN_PCS_CAP_MIN)`) and `w` windows below it (`wsel = g^(w - 1)`): the
fold table of the challenges at `alphas`; `CapHeap` of the cap and some flags' buffer, read off
memory, the two values after the cap's the pointers to its leaves and to their flags; the call of
`lean_pcs_queries` at `w` windows on those pointers, the fold table, the query records, the tables and
`n_g`; and the returned words, the cells of the cap's node `1`. -/
theorem pt_sound_at {C : CallRel} {rd : Reader} (hC : CallRel.Le C (coreProgram.Rel rd)) {σ : Val}
    {base folds : ℕ} {rets : List E} (hf : 1 ≤ folds) (hb6 : base = 1 → folds = 6)
    (hfl : 2 ^ folds - 2 < 64)
    (hb : Stmt.HoldsList C rd σ (ptBody base folds) False (· = rets)) {cd w : ℕ}
    (hcd1 : leanPcsCapMin ≤ cd) (hcd2 : cd < leanPcsCapMin + leanPcsCaps) (hw1 : 1 ≤ w) (hw2 : w ≤ leanPcsWindows)
    (hcapsel : σ (.n (valf% «lean_pcs_tree» "capsel")) = gen ^ (cd - leanPcsCapMin))
    (hwsel : σ (.n (valf% «lean_pcs_tree» "wsel")) = gen ^ (w - 1)) :
    (∀ as : List E, as.length = folds → ReadsAt rd (σ (.n (valf% «lean_pcs_tree» "alphas"))) as →
        FoldTabAt rd base (σ (.n 7) * gen ^ lqTabOff base folds) as) ∧
      (∃ flags : E,
        σ (.n (ptCap base folds + 1)) = σ (.n (ptCap base folds)) * gen ^ (3 * 2 ^ cd) ∧
        σ (.n (ptCap base folds + 2)) = flags * gen ^ 2 ^ cd ∧
        CapHeap rd (σ (.n (ptCap base folds))) flags cd (capNode rd (σ (.n (ptCap base folds))))
          (capFlagAt rd flags)) ∧
      (∃ (hw : w - 1 < (leanPcsQueriesFns base).length) (r : E), C (leanPcsQueriesFns base)[w - 1]
        [σ (.n (ptCap base folds + 1)), σ (.n (ptCap base folds + 2)),
          σ (.n 7) * gen ^ lqTabOff base folds,
          σ (.n (valf% «lean_pcs_tree» "queries")), σ (.n (valf% «lean_pcs_tree» "tabs")),
          σ (.n (valf% «lean_pcs_tree» "n_g"))] [r]) ∧
      rets = digestOdd (capNode rd (σ (.n (ptCap base folds))) 1) := by
  obtain ⟨hE, ⟨jc, hjc, hjsel, hhint⟩, ⟨j, hj, hjw, r, hq⟩, r0, r1, r2, l0, l1, l2, rfl⟩ :=
    pt_unfold hf hb6 hfl hb
  have hcd8 : cd < 8 := hcd2
  have hjc6 : jc < 6 := by simpa [capHintsFns, capHintsNames] using hjc
  obtain rfl : jc = cd - leanPcsCapMin :=
    gen_pow_inj (by omega) (by omega) (hjsel.symm.trans hcapsel)
  obtain ⟨flags, hlv, hre, hheap⟩ := capHints_arm hC hjc hhint
  rw [Nat.sub_add_cancel hcd1] at hlv hre hheap
  have hj4 : j < 4 := by cases base <;> exact hj
  have hw4 : w ≤ 4 := hw2
  obtain rfl : j = w - 1 := gen_pow_inj (by omega) (by omega) (hjw.symm.trans hwsel)
  refine ⟨hE, ⟨flags, hlv, hre, hheap⟩, ⟨hj, r, hq⟩, ?_⟩
  have hroot := hheap.nodeAt 1 le_rfl (Nat.one_lt_two_pow (by omega)) hheap.root
  refine readsAt_unique (p := σ (.n (ptCap base folds)) * gen ^ (3 * 1)) (readsAt_three.mpr
    ⟨(loadHolds_mul_gen_pow rd _ 3 0 r0).mpr l0, (loadHolds_mul_gen_pow rd _ 3 1 r1).mpr l1,
      (loadHolds_mul_gen_pow rd _ 3 2 r2).mpr l2⟩) hroot rfl

/-! ## The cap against the walk -/

/-- The cap's leaves, as the walk reads them at `cap · g^(3 · 2^cd)`, are the cap's nodes from
`2^cd`. -/
theorem capLeafAt_eq (rd : Reader) (cap : E) (cd k i : ℕ) :
    capLeafAt rd (cap * gen ^ (3 * 2 ^ cd)) k i = capNode rd cap (2 ^ cd + i) := by
  unfold capLeafAt capNode nodeAtOff
  rw [memRead_mul_gen_pow, memRead_mul_gen_pow, memRead_mul_gen_pow,
    show 3 * 2 ^ cd + 3 * i = 3 * (2 ^ cd + i) by ring,
    show 3 * 2 ^ cd + (3 * i + 1) = 3 * (2 ^ cd + i) + 1 by ring,
    show 3 * 2 ^ cd + (3 * i + 2) = 3 * (2 ^ cd + i) + 2 by ring]

/-- **A leaf the walk flags is flagged in the cap and has its node**, the cap's leaves at any level
`pd`: what `pathsOut_of_queries_idx` asks of the cap. -/
theorem capLeaf_of_flag (rd : Reader) (cap flags : E) (pd cd i : ℕ)
    (h : capLeafFlag rd (flags * gen ^ 2 ^ cd) pd i) :
    flagLevel (capFlagAt rd flags) pd cd pd i ∧
      capLevel (capNode rd cap) pd cd pd i = capLeafAt rd (cap * gen ^ (3 * 2 ^ cd)) pd i := by
  unfold flagLevel capLevel
  rw [Nat.add_sub_cancel_left, capLeafAt_eq]
  exact ⟨⟨1, (loadHolds_mul_gen_pow rd flags _ i 1).mp h, one_ne_zero⟩, rfl⟩

/-- **A level's tree, its phase read off the marks**, of a level of fewer than `2^34` queries: the
phase is the rebuilt opening, for each sampled query, of the walked path its mark names, the mark
read by a logarithm `lg` exact below the query count, as the witness of an opening proof reads it
(`leanPcsPhaseOf`, by `idxLog`). -/
theorem treeOpens_of_cap_queries_marks {rd : Reader} {cap flags eqw queries tabs : E}
    {base folds w cd n : ℕ} {ws : List Walked} {rets : List E}
    (hcap : CapHeap rd cap flags cd (capNode rd cap) (capFlagAt rd flags))
    (hm : MeaningLeanPcsQueries base folds w cd n rd ws
      [cap * gen ^ (3 * 2 ^ cd), flags * gen ^ 2 ^ cd, eqw, queries, tabs, gen ^ n] rets)
    (hd : qw * w + cd ≤ 64) (hn : n < 2 ^ 34) {lg : E → ℕ} (hlg : ∀ e < n, lg (gen ^ e) = e)
    {positions : List ℕ} (hpl : positions.length = n) (hp64 : ∀ q ∈ positions, q < 2 ^ 64)
    (hpos : ∀ j (hj : j < positions.length), LoadHolds rd queries j (eOfNat positions[j]))
    {alphas : List E} (hal : alphas.length = folds) (hE : FoldTabAt rd base eqw alphas) :
    TreeOpens rd queries base alphas (capNode rd cap 1) (qw * w + cd) (rowLen base folds) positions
      ((List.range n).map fun q ↦
        (fullOpenings (capLevel (capNode rd cap) (qw * w) cd) (qw * w) (qw * w + cd) ws).getD
          (lg (memRead rd queries (qMark + q))) default) := by
  have hok := hcap.capOk (qw * w)
  have h := treeOpens_of_paths hok (Nat.le_add_right _ _) (pathsOut_of_queries_marks hm hok
    (fun i hi ↦ capLeaf_of_flag rd cap flags (qw * w) cd i hi) hd hn hlg hpl hp64 hpos hal hE)
  rwa [phaseOf, List.map_map] at h

/-! ## A level's specializations -/

/-- The tree's specialization of a level is a deployed one, at the level's base and folds. -/
theorem treeFn_mem (i : ℕ) : (treeFn i, levelBase i, levelFolds i) ∈ leanPcsTreeNames := by
  unfold treeFn levelBase levelFolds leanPcsTreeNames
  split <;> simp

/-- The guest's fold rounds of a level are the verifier's. -/
theorem levelFolds_eq (i : ℕ) : levelFolds i = levelFold i := by
  unfold levelFolds levelFold
  split <;> rfl

/-- A row of a level has the level's width. -/
theorem rowLen_level (i : ℕ) : rowLen (levelBase i) (levelFolds i) = levelWidth i := by
  unfold levelBase levelFolds levelWidth rowLen
  split <;> rfl

/-- The arm of `lean_pcs_queries` at `w` windows is the witness's specialization. -/
theorem leanPcsQueriesFns_getElem (i w : ℕ) (hw1 : 1 ≤ w)
    (hw : w - 1 < (leanPcsQueriesFns (levelBase i)).length) :
    (leanPcsQueriesFns (levelBase i))[w - 1] = queriesFn i w := by
  obtain ⟨j, rfl⟩ : ∃ j, w = j + 1 := ⟨w - 1, by omega⟩
  unfold queriesFn
  by_cases h0 : i = 0
  · subst h0
    have hj : j < 4 := hw
    interval_cases j <;> rfl
  · have hb : levelBase i = 0 := ite_eq_right h0
    simp only [hb, ite_eq_right h0] at hw ⊢
    have hj : j < 4 := hw
    interval_cases j <;> rfl

end
end LeanVM.Guest.B1.LeanPcs
