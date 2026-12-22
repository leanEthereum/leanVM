/-
  LeanVM.Guest.B1.Pcs.Tree

  `pcs_tree`: a level's eq table, its cap checked up to its root, and its queries walked into it.
-/

module

public import LeanVM.Guest.B1.Pcs.Cap
public import LeanVM.Guest.B1.Pcs.PathSlots
public import LeanVM.Guest.B1.Eq.EqTree
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.Bits
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_tree__L»
import Mathlib.Tactic.Ring

/-!
# A leanPCS level's tree

`pcs_tree(queries, alphas, tabs, n_g, nodes_g, capsel, wsel)`, specialized on the level's base and
fold rounds, allocates the eq table, the cap and its flags, writes the eq table of the level's
challenges (`eqtree`, inline), has the cap hinted (`pcs_cap_hints`, by the cap's depth) and checked
(`pcs_cap`), has the queries opened and walked into the cap's leaves (`pcs_queries`, by the windows
below the cap), and returns the root's three cells.

* `ptBody`, `ptCheck_all`: the two deployed specializations are one template, `eqtree`'s the
  shared `eqtreeT`;
* **`pt_unfold`**: what the body gives under any call relation, at its valuation: the eq table,
  the two dispatches' arms, the cap's call and the root's cells;
* **`pt_sound_at`**: under a call relation below the program's, for a cap of `cd` levels and `w`
  windows below it: the eq table, `CapHeap` of the cap in memory, the `pcs_queries` call on the
  cap's leaves, and the returned words, the cells of the cap's node `1`;
* `capLeaf_of_flag`, **`treeOpens_of_cap_queries`**: a leaf the walk flags is flagged in the cap
  and has its node, so the cap's checks and the queries' paths (`MeaningPcsQueries`) open the
  level's tree against the cap's root, by the openings rebuilt from the walked paths;
  **`treeOpens_of_cap_queries_marks`**: with each query's path the one its mark names, the phase
  the witness reads;
* `PcsQueriesSound`: what this module takes of `pcs_queries`, the paths' package, under that
  package's precondition `Pre` on the query records and the tables;
* `MeaningPcsTreeP`, **`pcs_tree_sound`**: the function's meaning, from a call of it.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

/-! ## The template -/

/-- `pcs_cap_hints`' functions, by the cap's depth from `PCS_CAP_MIN`. -/
def capHintsFns : List FnId := capHintsNames.map (·.1)

/-- `pcs_queries`' functions of a base, by the windows below the cap less one. -/
def pcsQueriesFns : ℕ → List FnId
  | 0 => [fn_idx% «pcs_queries__L0_L1», fn_idx% «pcs_queries__L0_L2»,
      fn_idx% «pcs_queries__L0_L3», fn_idx% «pcs_queries__L0_L4»]
  | _ => [fn_idx% «pcs_queries__L1_L1», fn_idx% «pcs_queries__L1_L2»,
      fn_idx% «pcs_queries__L1_L3», fn_idx% «pcs_queries__L1_L4»]

/-- The size of the eq table's buffer, `g^(2^(folds + 1) - 2)`, as the guest's literal. -/
def ptEqsG : ℕ → E
  | 5 => word 4611686018427387904 0
  | _ => word 13835058055282163802 0

/-- `pcs_tree`'s statements before the eq table: its three buffers, and the range checks of the
two selectors. -/
def ptHead (eqsG : E) : List Stmt :=
  [.atom (.const (.n 7) eqsG), .atom (.hint (.allocDyn (.n 8) (.n 7))),
    .atom (.mul (.n 9) (.n 4) (.n 4)), .atom (.mul (.n 10) (.n 9) (.n 4)),
    .atom (.mul (.n 11) (.n 10) (.n 10)), .atom (.hint (.allocDyn (.n 12) (.n 11))),
    .atom (.mul (.n 13) (.n 4) (.n 4)), .atom (.hint (.allocDyn (.n 14) (.n 13))),
    .atom (.const (.n 15) (word 32 0)),
    .atom (.rangeCheck (.n 5) (.n 16) (.n 17) (.n 18) (.n 15)),
    .atom (.const (.n 19) (word 8 0)),
    .atom (.rangeCheck (.n 6) (.n 20) (.n 21) (.n 22) (.n 19))]

/-- `pcs_tree`'s statements after the eq table, from the value `k`: the cap hinted and checked, the
queries walked into its leaves, the root's cells returned. -/
def ptTail (k : ℕ) (eqwG : E) (queries : List FnId) : List Stmt :=
  [.dispatch (.n 5) capHintsFns [.n 12, .n 14] [.n k],
    .call fn_idx% «pcs_cap» [.n 12, .n 14, .n 4] [],
    .atom (.mul (.n (k + 1)) (.n 4) (.n 4)), .atom (.mul (.n (k + 2)) (.n (k + 1)) (.n 4)),
    .atom (.mul (.n (k + 3)) (.n 12) (.n (k + 2))), .atom (.mul (.n (k + 4)) (.n 14) (.n 4)),
    .atom (.const (.n (k + 5)) eqwG), .atom (.mul (.n (k + 6)) (.n 8) (.n (k + 5))),
    .dispatch (.n 6) queries [.n (k + 3), .n (k + 4), .n (k + 6), .n 0, .n 2, .n 3] [.n (k + 7)],
    .atom (.load (.n (k + 8)) (.n 12) 3), .atom (.load (.n (k + 9)) (.n 12) 4),
    .atom (.load (.n (k + 10)) (.n 12) 5), .ret [.n (k + 8), .n (k + 9), .n (k + 10)]]

/-- **`pcs_tree`'s body** at a base and `folds` fold rounds: the eq table is `eqtree` of the
challenges at `alphas` (value `1`) into the buffer at value `8`, from the value `23`. -/
def ptBody (base folds : ℕ) : List Stmt :=
  ptHead (ptEqsG folds) ⧺ eqtreeT (.n 1) (.n 8) 0 23 folds ⧺
    ptTail (eqtreeS 23 folds) (word (2 ^ (2 ^ folds - 2)) 0) (pcsQueriesFns base)

/-- The deployed `pcs_tree__L{base}_L{folds}`: index, base, fold rounds. -/
def pcsTreeNames : List (FnId × ℕ × ℕ) :=
  [(fn_idx% «pcs_tree__L0_L5», 0, 5), (fn_idx% «pcs_tree__L1_L6», 1, 6)]

/-- Whether a deployed specialization has the template's parameters and body. -/
noncomputable def ptCheck (p : FnId × ℕ × ℕ) : Bool :=
  fnIs coreProgram p.1 ((List.range 7).map V.n) (ptBody p.2.1 p.2.2)

theorem ptCheck_all : pcsTreeNames.all ptCheck = true := by decide +kernel

/-- **A deployed `pcs_tree` is the template.** -/
theorem ptFound {p : FnId × ℕ × ℕ} (hp : p ∈ pcsTreeNames) :
    ∃ fn : Fn, coreProgram.find? p.1 = some fn ∧ fn.params = (List.range 7).map V.n ∧
      fn.body = ptBody p.2.1 p.2.2 :=
  fnIs_sound (List.all_eq_true.mp ptCheck_all p hp)

theorem ptHead_atoms (eqsG : E) : AllAtoms (ptHead eqsG) := fun s hs ↦ by
  simp only [ptHead, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl⟩

/-! ## The body, unfolded -/

/-- **`eqtree`'s table is the one `EqwAt` names**: its last level, read from `out · g^(2^n - 2)`. -/
theorem eqwAt_of_eqtree {rd : Reader} {σ : Val} {p o : V} {b n : ℕ} (hn : 1 ≤ n)
    (hA : ∀ a, Stmt.atom a ∈ eqtreeT p o 0 b n → a.Holds rd σ) {as : List E} (hl : as.length = n)
    (hal : ReadsAt rd (σ p) as) : EqwAt rd (σ o * gen ^ (2 ^ n - 2)) as := by
  subst hl
  have h := eqtree_sound hn hA rfl (fun t ht ↦ by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]
    exact hal t ht) as.length hn le_rfl
  intro l hlt
  rw [loadHolds_mul_gen_pow]
  have := h l hlt
  rwa [List.take_length] at this

/-- **`pcs_tree`'s body, unfolded** under a call relation `C` at a valuation `σ`: the eq table of
the challenges at `alphas`; the arm of `pcs_cap_hints` the cap's selector names; `pcs_cap` on the
cap, its flags and `nodes_g`; the arm of `pcs_queries` the windows' selector names, on the cap's
leaves `cap · nodes_g³`, their flags `flags · nodes_g`, the eq table, the query records, the tables
and `n_g`; and the returned words, the three cells of the cap's node `1`. -/
theorem pt_unfold {C : CallRel} {rd : Reader} {σ : Val} {base folds : ℕ} {rets : List E}
    (hf : 1 ≤ folds) (hfl : 2 ^ folds - 2 < 64)
    (hb : Stmt.HoldsList C rd σ (ptBody base folds) False (· = rets)) :
    (∀ as : List E, as.length = folds → ReadsAt rd (σ (.n 1)) as →
        EqwAt rd (σ (.n 8) * gen ^ (2 ^ folds - 2)) as) ∧
      (∃ (j : ℕ) (hj : j < capHintsFns.length), σ (.n 5) = gen ^ j ∧
        ∃ r, C capHintsFns[j] [σ (.n 12), σ (.n 14)] [r]) ∧
      C fn_idx% «pcs_cap» [σ (.n 12), σ (.n 14), σ (.n 4)] [] ∧
      (∃ (j : ℕ) (hj : j < (pcsQueriesFns base).length), σ (.n 6) = gen ^ j ∧
        ∃ r, C (pcsQueriesFns base)[j]
          [σ (.n 12) * (σ (.n 4) * σ (.n 4) * σ (.n 4)), σ (.n 14) * σ (.n 4),
            σ (.n 8) * gen ^ (2 ^ folds - 2), σ (.n 0), σ (.n 2), σ (.n 3)] [r]) ∧
      ∃ r0 r1 r2, LoadHolds rd (σ (.n 12)) 3 r0 ∧ LoadHolds rd (σ (.n 12)) 4 r1 ∧
        LoadHolds rd (σ (.n 12)) 5 r2 ∧ rets = [r0, r1, r2] := by
  unfold ptBody at hb
  rw [holdsList_append, holdsList_append, holdsList_atoms (ptHead_atoms _),
    holdsList_atoms (eqtreeT_atoms _ _ _ _ _)] at hb
  obtain ⟨-, hE, hT⟩ := hb
  simp only [ptTail, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hT
  obtain ⟨⟨j, hj, hsel, hhint⟩, hcap, m1, m2, m3, m4, c5, m6, ⟨i, hi, hwsel, hq⟩, l0, l1, l2,
    hr⟩ := hT
  rw [word_two_pow hfl] at c5
  refine ⟨fun as hl hal ↦ eqwAt_of_eqtree hf hE hl hal,
    ⟨j, hj, by rw [hsel, gen_pow_eq_ofK], _, hhint⟩, hcap,
    ⟨i, hi, by rw [hwsel, gen_pow_eq_ofK], σ (.n (eqtreeS 23 folds + 7)), ?_⟩, _, _, _, l0, l1, l2,
    hr.symm⟩
  rw [m3, m2, m1, m4, m6, c5] at hq
  exact hq

/-! ## The cap and the root, at a valuation -/

private theorem gen_pow_cube' (N : ℕ) : gen ^ N * gen ^ N * gen ^ N = gen ^ (3 * N) := by ring

/-- **`pcs_tree`'s body under a call relation below the program's**, at a valuation `σ`, for a cap
of `cd` levels (`nodes_g = g^(2^cd)`) and `w` windows below it (`wsel = g^(w - 1)`): the eq table of
the challenges at `alphas`; `CapHeap` of the cap and its flags, read off memory; the call of
`pcs_queries` at `w` windows on the cap's leaves, their flags, the eq table, the query records, the
tables and `n_g`; and the returned words, the cells of the cap's node `1`. -/
theorem pt_sound_at {C : CallRel} {rd : Reader} (hC : CallRel.Le C (coreProgram.Rel rd)) {σ : Val}
    {base folds : ℕ} {rets : List E} (hf : 1 ≤ folds) (hfl : 2 ^ folds - 2 < 64)
    (hb : Stmt.HoldsList C rd σ (ptBody base folds) False (· = rets)) {cd w : ℕ}
    (hcd1 : pcsCapMin ≤ cd) (hcd2 : cd < pcsCapMin + pcsCaps) (hw1 : 1 ≤ w) (hw2 : w ≤ pcsWindows)
    (hnodes : σ (.n (valf% «pcs_tree» "nodes_g")) = gen ^ 2 ^ cd)
    (hwsel : σ (.n (valf% «pcs_tree» "wsel")) = gen ^ (w - 1)) :
    (∀ as : List E, as.length = folds → ReadsAt rd (σ (.n (valf% «pcs_tree» "alphas"))) as →
        EqwAt rd (σ (.n (valf% «pcs_tree» "eqs")) * gen ^ (2 ^ folds - 2)) as) ∧
      CapHeap rd (σ (.n (valf% «pcs_tree» "cap"))) (σ (.n (valf% «pcs_tree» "flags"))) cd
        (capNode rd (σ (.n (valf% «pcs_tree» "cap"))))
        (capFlagAt rd (σ (.n (valf% «pcs_tree» "flags")))) ∧
      (∃ (hw : w - 1 < (pcsQueriesFns base).length) (r : E), C (pcsQueriesFns base)[w - 1]
        [σ (.n (valf% «pcs_tree» "cap")) * gen ^ (3 * 2 ^ cd),
          σ (.n (valf% «pcs_tree» "flags")) * gen ^ 2 ^ cd,
          σ (.n (valf% «pcs_tree» "eqs")) * gen ^ (2 ^ folds - 2),
          σ (.n (valf% «pcs_tree» "queries")), σ (.n (valf% «pcs_tree» "tabs")),
          σ (.n (valf% «pcs_tree» "n_g"))] [r]) ∧
      rets = digestOdd (capNode rd (σ (.n (valf% «pcs_tree» "cap"))) 1) := by
  obtain ⟨hE, -, hcap, ⟨j, hj, hjw, r, hq⟩, r0, r1, r2, l0, l1, l2, rfl⟩ := pt_unfold hf hfl hb
  have hcd8 : cd < 8 := hcd2
  have hlt : 2 ^ cd < ordG :=
    lt_trans (Nat.pow_lt_pow_right (by decide) hcd8) (by decide)
  rw [hnodes] at hcap hq
  obtain ⟨-, hheap⟩ := pcs_cap_capHeap (by have : 2 ≤ cd := hcd1; omega) hlt (hC _ _ _ hcap)
  have hj4 : j < 4 := by cases base <;> exact hj
  have hw4 : w ≤ 4 := hw2
  obtain rfl : j = w - 1 := gen_pow_inj (by omega) (by omega) (hjw.symm.trans hwsel)
  rw [gen_pow_cube'] at hq
  refine ⟨hE, hheap, ⟨hj, r, hq⟩, ?_⟩
  have hroot := hheap.nodeAt 1 le_rfl (Nat.one_lt_two_pow (by omega)) hheap.root
  refine readsAt_unique (p := σ (.n 12) * gen ^ (3 * 1)) (readsAt_three.mpr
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
`pd`: what `pathsOut_of_queries` asks of the cap. -/
theorem capLeaf_of_flag (rd : Reader) (cap flags : E) (pd cd i : ℕ)
    (h : capLeafFlag rd (flags * gen ^ 2 ^ cd) pd i) :
    flagLevel (capFlagAt rd flags) pd cd pd i ∧
      capLevel (capNode rd cap) pd cd pd i = capLeafAt rd (cap * gen ^ (3 * 2 ^ cd)) pd i := by
  unfold flagLevel capLevel
  rw [Nat.add_sub_cancel_left, capLeafAt_eq]
  exact ⟨⟨1, (loadHolds_mul_gen_pow rd flags _ i 1).mp h, one_ne_zero⟩, rfl⟩

/-- **A level's tree from its cap in memory and its queries' paths**: with `CapHeap` of the cap at
`cap` and `flags`, and `pcs_queries`' meaning on the cap's leaves for the walked paths `ws`, the
openings rebuilt from `ws` against the cap, in the order the queries were sampled, open the tree
against the cap's node `1`. -/
theorem treeOpens_of_cap_queries {rd : Reader} {cap flags eqw queries tabs : E}
    {base folds w cd n : ℕ} {ws : List Walked} {rets : List E}
    (hcap : CapHeap rd cap flags cd (capNode rd cap) (capFlagAt rd flags))
    (hm : MeaningPcsQueries base folds w cd n rd ws
      [cap * gen ^ (3 * 2 ^ cd), flags * gen ^ 2 ^ cd, eqw, queries, tabs, gen ^ n] rets)
    (hd : qw * w + cd ≤ 64) (hn : n < ordG) {positions : List ℕ} (hpl : positions.length = n)
    (hp64 : ∀ q ∈ positions, q < 2 ^ 64)
    (hpos : ∀ j (hj : j < positions.length), LoadHolds rd queries j (eOfNat positions[j]))
    {alphas : List E} (hal : alphas.length = folds) (hE : EqwAt rd eqw alphas) :
    ∃ slots : List ℕ, TreeOpens rd queries base alphas (capNode rd cap 1) (qw * w + cd)
      (rowLen base folds) positions
      (phaseOf (capLevel (capNode rd cap) (qw * w) cd) (qw * w) (qw * w + cd) ws slots) := by
  have hok := hcap.capOk (qw * w)
  obtain ⟨slots, hp⟩ := pathsOut_of_queries hm hok
    (fun i hi ↦ capLeaf_of_flag rd cap flags (qw * w) cd i hi) hd hn hpl hp64 hpos hal hE
  exact ⟨slots, treeOpens_of_paths hok (Nat.le_add_right _ _) hp⟩

/-- **A level's tree, its phase read off the marks**, of a level of fewer than `2^34` queries: the
phase is the rebuilt opening, for each sampled query, of the walked path its mark names, as the
witness of an opening reads it (`pcsPhaseOf`). -/
theorem treeOpens_of_cap_queries_marks {rd : Reader} {cap flags eqw queries tabs : E}
    {base folds w cd n : ℕ} {ws : List Walked} {rets : List E}
    (hcap : CapHeap rd cap flags cd (capNode rd cap) (capFlagAt rd flags))
    (hm : MeaningPcsQueries base folds w cd n rd ws
      [cap * gen ^ (3 * 2 ^ cd), flags * gen ^ 2 ^ cd, eqw, queries, tabs, gen ^ n] rets)
    (hd : qw * w + cd ≤ 64) (hn : n < 2 ^ 34) {positions : List ℕ} (hpl : positions.length = n)
    (hp64 : ∀ q ∈ positions, q < 2 ^ 64)
    (hpos : ∀ j (hj : j < positions.length), LoadHolds rd queries j (eOfNat positions[j]))
    {alphas : List E} (hal : alphas.length = folds) (hE : EqwAt rd eqw alphas) :
    TreeOpens rd queries base alphas (capNode rd cap 1) (qw * w + cd) (rowLen base folds) positions
      ((List.range n).map fun q ↦
        (fullOpenings (capLevel (capNode rd cap) (qw * w) cd) (qw * w) (qw * w + cd) ws).getD
          (Main.gLog (memRead rd queries (qMark + q))) default) := by
  have hok := hcap.capOk (qw * w)
  have h := treeOpens_of_paths hok (Nat.le_add_right _ _) (pathsOut_of_queries_marks hm hok
    (fun i hi ↦ capLeaf_of_flag rd cap flags (qw * w) cd i hi) hd hn hpl hp64 hpos hal hE)
  rwa [phaseOf, List.map_map] at h

/-! ## The function -/

/-- **What this module takes of `pcs_queries`**, the paths' package, at a base and `folds` fold
rounds: under a call relation below the program's that unfolds at a frame map, a call of the
specialization at `j + 1` windows on `n_g = g^n`, for a cap of `cd` levels and `n` below the order
of `g`, under that package's precondition `Pre` on the query records and the tables, has
`pcs_queries`' meaning for some walked paths. -/
def PcsQueriesSound (base folds : ℕ) (Pre : Reader → E → E → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (rd : Reader) (C : CallRel) (V : FrameMap), UnfoldsVP coreProgram rd C V →
    CallRel.Le C (coreProgram.Rel rd) →
    ∀ (j cd n : ℕ) (hj : j < (pcsQueriesFns base).length)
      (leaves reached eqw queries tabs : E) (rets : List E),
      pcsCapMin ≤ cd → cd < pcsCapMin + pcsCaps → n < ordG → Pre rd queries tabs (j + 1) cd n →
      C (pcsQueriesFns base)[j] [leaves, reached, eqw, queries, tabs, gen ^ n] rets →
      ∃ ws : List Walked, MeaningPcsQueries base folds (j + 1) cd n rd ws
        [leaves, reached, eqw, queries, tabs, gen ^ n] rets

/-- **`pcs_tree(queries, alphas, tabs, n_g, nodes_g, capsel, wsel)`** of a level of base `base` and
`folds` fold rounds, under the precondition `Pre` of the paths' package: for `n_g = g^n`, `n` below
the order of `g`, a cap of `cd` levels (`nodes_g = g^(2^cd)`), `w` windows below it
(`wsel = g^(w - 1)`), the `folds` fold challenges `as` at `alphas` and the positions `positions` of
the `n` query records at `queries`, each below `2^64`, the three returned words are a root's node
(`digestOdd`) and the level's tree, of `QW · w + cd` levels and leaves of `rowLen base folds` words,
is opened against it by a phase of openings (`TreeOpens`). -/
def MeaningPcsTreeP (base folds : ℕ) (Pre : Reader → E → E → ℕ → ℕ → ℕ → Prop) (rd : Reader) :
    List E → List E → Prop
  | [queries, alphas, tabs, nG, nodesG, _, wsel], rets =>
      ∀ (cd w n : ℕ) (as : List E) (positions : List ℕ),
        pcsCapMin ≤ cd → cd < pcsCapMin + pcsCaps → 1 ≤ w → w ≤ pcsWindows → n < ordG →
        nG = gen ^ n → nodesG = gen ^ 2 ^ cd → wsel = gen ^ (w - 1) →
        Pre rd queries tabs w cd n → as.length = folds → ReadsAt rd alphas as →
        positions.length = n → (∀ q ∈ positions, q < 2 ^ 64) →
        (∀ j (hj : j < positions.length), LoadHolds rd queries j (eOfNat positions[j])) →
        ∃ (root : Digest320) (phase : List LeanPcs.Opening), rets = digestOdd root ∧
          TreeOpens rd queries base as root (qw * w + cd) (rowLen base folds) positions phase
  | _, _ => False

/-- **A call of a deployed `pcs_tree` has its meaning**, under a call relation below the program's
that unfolds at a frame map, given `pcs_queries`' soundness (`PcsQueriesSound`). -/
theorem pcs_tree_sound {p : FnId × ℕ × ℕ} (hp : p ∈ pcsTreeNames)
    {Pre : Reader → E → E → ℕ → ℕ → ℕ → Prop} (hq : PcsQueriesSound p.2.1 p.2.2 Pre)
    {rd : Reader} {C : CallRel} {V : FrameMap} (hV : UnfoldsVP coreProgram rd C V)
    (hC : CallRel.Le C (coreProgram.Rel rd)) {args rets : List E} (h : C p.1 args rets) :
    MeaningPcsTreeP p.2.1 p.2.2 Pre rd args rets := by
  obtain ⟨fn, hfind, hpar, hbody⟩ := hV _ _ _ h
  obtain ⟨fn', hfind', hpar', hbody'⟩ := ptFound hp
  obtain rfl : fn = fn' := Option.some.inj (hfind.symm.trans hfind')
  rw [hbody'] at hbody
  rw [hpar'] at hpar
  have hf : 1 ≤ p.2.2 ∧ 2 ^ p.2.2 - 2 < 64 := by
    simp only [pcsTreeNames, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  generalize V p.1 args rets = σ at hpar hbody
  subst hpar
  intro cd w n as positions hcd1 hcd2 hw1 hw2 hn hnG hnodes hwsel hpre hal has hpl hp64 hpos
  obtain ⟨hE, hheap, ⟨hw, r, hcall⟩, hr⟩ :=
    pt_sound_at hC hf.1 hf.2 hbody hcd1 hcd2 hw1 hw2 hnodes hwsel
  have hnG' : σ (.n 3) = gen ^ n := hnG
  rw [hnG'] at hcall
  obtain ⟨ws, hm⟩ := hq rd C V hV hC (w - 1) cd n hw _ _ _ _ _ _ hcd1 hcd2 hn
    (by rw [Nat.sub_add_cancel hw1]; exact hpre) hcall
  rw [Nat.sub_add_cancel hw1] at hm
  have hd : qw * w + cd ≤ 64 := by
    have h1 : qw * w ≤ qw * pcsWindows := Nat.mul_le_mul_left _ hw2
    have h2 : qw * pcsWindows + (pcsCapMin + pcsCaps) ≤ 64 := by decide
    omega
  obtain ⟨slots, ht⟩ := treeOpens_of_cap_queries hheap hm hd hn hpl hp64 hpos hal (hE as hal has)
  exact ⟨_, _, hr, ht⟩

end
end LeanVM.Guest.B1.Pcs
