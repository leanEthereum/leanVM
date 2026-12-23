/-
  LeanVM.Guest.B1.Pcs.Paths

  What `pcs_queries` establishes of a level's walked paths, and the level's paths from it.
-/

module

public import LeanVM.Guest.B1.Pcs.Roles
public import LeanVM.Guest.B1.Opening.Marks
public import LeanVM.Guest.B1.Opening.Nodes
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.Bits

/-!
# The paths of a leanPCS level's queries

`pcs_queries(cap, flags, eqw, queries, tabs, n_g)` opens a level's `n` queries in the order of their
positions: it hashes each one's row (`pcs_leaf0`, `pcs_leaf1`), marks its record with its place in the
walk, and hashes its path by its tie to the path before (`pcs_path`). Its `cap` and `flags` are the
cap's leaves.

* `nodeOfCells`: a node read off its three cells (`digestOdd`), and the cap's leaves as the walk
  reads them, `capLeafAt` and `capLeafFlag`;
* `PcsPathOpens`: one walked path's query, its position, its mark and its own row's fold;
* **`MeaningPcsQueries`**: the walked paths pass the guest's checks at the cap's leaves
  (`LeanPcs.WalkOk`), each opens a query, and a path at the position of the path before has that
  path's fold;
* **`pathsOut_of_queries`**: with a cap that holds the flagged leaves, the level's paths
  (`PathsOut`), from which `treeOpens_of_paths` opens the level's tree; `pathsOut_of_queries_idx`
  names each query's walk index and its mark.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

/-! ## The cap's leaves -/

/-- A node read off its three cells in the odd layout. -/
def nodeOfCells (c0 c1 c2 : E) : Digest320 :=
  #v[c0.c1.lane, c1.c0.lane, c1.c1.lane, c2.c0.lane, c2.c1.lane]

theorem nodeOfCells_digestOdd (d : Digest320) :
    nodeOfCells ((digestOdd d).getD 0 0) ((digestOdd d).getD 1 0) ((digestOdd d).getD 2 0) =
      d := by
  refine Vector.ext fun i hi ↦ ?_
  rcases i with _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

/-- A node that lies at `p` is read off its cells. -/
theorem NodeAt.nodeOfCells {rd : Reader} {p : E} {d : Digest320} (h : NodeAt rd p d) :
    nodeOfCells (memRead rd p 0) (memRead rd p 1) (memRead rd p 2) = d := by
  rw [memRead_of_load (h 0 (by simp [digestOdd])), memRead_of_load (h 1 (by simp [digestOdd])),
    memRead_of_load (h 2 (by simp [digestOdd]))]
  exact nodeOfCells_digestOdd d

/-- The cap's leaf `i` as the walk reads it at `leaves`: the node off its three cells. -/
def capLeafAt (rd : Reader) (leaves : E) (_k i : ℕ) : Digest320 :=
  nodeOfCells (memRead rd leaves (3 * i)) (memRead rd leaves (3 * i + 1))
    (memRead rd leaves (3 * i + 2))

/-- The cap's leaf `i` is flagged for the walk: its flag's cell holds `1`. -/
def capLeafFlag (rd : Reader) (reached : E) (_k i : ℕ) : Prop := LoadHolds rd reached i 1

/-! ## What `pcs_queries` establishes -/

/-- **The `j`-th walked path opens the query `slot`**, of a level of `n` queries: the query's
record holds the path's position, its mark `g^j` and its own row's fold at any `folds` challenges
whose eq table `eqw` holds, and the row has the level's width. -/
def PcsPathOpens (base folds n : ℕ) (rd : Reader) (queries eqw : E) (j slot : ℕ)
    (p : Walked) : Prop :=
  slot < n ∧ LoadHolds rd queries slot (eOfNat p.leafIndex) ∧
    LoadHolds rd queries (qMark + slot) (gen ^ j) ∧
    (∀ alphas : List E, alphas.length = folds → EqwAt rd eqw alphas →
      LoadHolds rd queries (qFold + slot) (foldRow (lanesOf base p.leaf) alphas)) ∧
    p.leaf.length = rowLen base folds

/-- **`pcs_queries(cap, flags, eqw, queries, tabs, n_g)`** at the base `base`, `folds` fold rounds
and `w` windows below a cap of depth `cd`, the walked paths `ws`: there are `n` of them, they pass
the guest's checks at the cap's leaves (`LeanPcs.WalkOk`), each opens a query of its own, and a
path at the position of the path before has that path's fold. -/
def MeaningPcsQueries (base folds w cd n : ℕ) (rd : Reader) (ws : List Walked) :
    List E → List E → Prop
  | [leaves, reached, eqw, queries, _, nG], rets =>
      rets = [0] ∧ nG = gen ^ n ∧ ws.length = n ∧
        WalkOk treeHash (capLeafAt rd leaves) (capLeafFlag rd reached) (qw * w) (qw * w + cd) ws ∧
        ∃ slots : List ℕ, slots.length = n ∧
          (∀ j < n, PcsPathOpens base folds n rd queries eqw j (slots.getD j 0)
            (ws.getD j default)) ∧
          ∀ j, j + 1 < n → (ws.getD (j + 1) default).tie = .same →
            ∀ alphas : List E, alphas.length = folds → EqwAt rd eqw alphas →
              foldRow (lanesOf base (ws.getD (j + 1) default).leaf) alphas =
                foldRow (lanesOf base (ws.getD j default).leaf) alphas
  | _, _ => False

/-! ## The level's paths -/

/-- **The level's paths from `pcs_queries`, the walk index of each query named**, on a cap `capK`,
`flagK` that passes its checks and holds the leaves the walk flags: there are slots `sl`, the
query each walked path opens, such that query `s` is the walked path `sl.idxOf s`, whose mark
`g^(sl.idxOf s)` lies in the query's record, with the rebuilt opening's position and fold there
(`PathsOut`). -/
theorem pathsOut_of_queries_idx {base folds w cd n : ℕ} {rd : Reader} {ws : List Walked}
    {leaves reached eqw queries tabs nG : E} {rets : List E}
    (hm : MeaningPcsQueries base folds w cd n rd ws [leaves, reached, eqw, queries, tabs, nG] rets)
    {root : Digest320} {capK : ℕ → ℕ → Digest320} {flagK : ℕ → ℕ → Prop}
    (hcap : CapOk treeHash root (qw * w) (qw * w + cd) capK flagK)
    (hleaf : ∀ i, capLeafFlag rd reached (qw * w) i →
      flagK (qw * w) i ∧ capK (qw * w) i = capLeafAt rd leaves (qw * w) i)
    (hd : qw * w + cd ≤ 64) (hn : n < ordG) {positions : List ℕ} (hpl : positions.length = n)
    (hp64 : ∀ q ∈ positions, q < 2 ^ 64)
    (hpos : ∀ j (hj : j < positions.length), LoadHolds rd queries j (eOfNat positions[j]))
    {alphas : List E} (hal : alphas.length = folds) (hE : EqwAt rd eqw alphas) :
    ∃ sl : List ℕ,
      (∀ s < n, sl.idxOf s < n ∧ LoadHolds rd queries (qMark + s) (gen ^ sl.idxOf s)) ∧
      PathsOut rd queries base alphas (qw * w) (qw * w + cd) (rowLen base folds)
        capK flagK positions ws ((List.range n).map sl.idxOf) := by
  obtain ⟨-, -, hlen, hwalk, sl, hsl, hopens, hsame⟩ := hm
  have hwalk' : WalkOk treeHash capK flagK (qw * w) (qw * w + cd) ws := hwalk.congr treeHash hleaf
  have hdle : qw * w ≤ qw * w + cd := Nat.le_add_right _ _
  -- Every query is one path's.
  have hcover := (marks_cover (rd := rd) (Q := queries) (n := n) (slot := fun j ↦ sl.getD j 0)
    (mark := fun j ↦ gen ^ j)
    (fun j hj j' hj' h ↦ gen_pow_inj (by unfold ordG at hn; omega) (by unfold ordG at hn; omega) h)
    (fun j hj ↦ ⟨(hopens j hj).1, (hopens j hj).2.2.1⟩)).2
  have hidx : ∀ s < n, sl.idxOf s < n ∧ sl.getD (sl.idxOf s) 0 = s := fun s hs ↦ by
    obtain ⟨j, hj, hjs⟩ := hcover s hs
    have hmem : s ∈ sl := by
      rw [← hjs]
      show sl.getD j 0 ∈ sl
      rw [List.getD_eq_getElem _ _ (by rw [hsl]; exact hj)]
      exact List.getElem_mem _
    have hlt := List.idxOf_lt_length_of_mem hmem
    refine ⟨by rwa [hsl] at hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_idxOf hlt
  -- The rebuilt opening of the path that opens the query `s`.
  have key : ∀ s (hs : s < n), ∃ f : LeanPcs.Opening,
      (fullOpenings capK (qw * w) (qw * w + cd) ws).getD (sl.idxOf s) default = f ∧
      f.leafIndex = positions[s]'(by rw [hpl]; exact hs) ∧
      LoadHolds rd queries (qFold + s) (foldRow (lanesOf base f.leaf) alphas) := fun s hs ↦ by
    obtain ⟨ht, hts⟩ := hidx s hs
    have hw : ws[sl.idxOf s]? = some (ws.getD (sl.idxOf s) default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact ht),
        Option.getD_some]
    obtain ⟨f, hf, hR, hL⟩ := fullOpenings_rebuilt hcap hdle hwalk' hw
    obtain ⟨-, hq, -, hfold, -⟩ := hopens _ ht
    rw [hts] at hq hfold
    refine ⟨f, by rw [List.getD_eq_getElem?_getD, hf, Option.getD_some], ?_, ?_⟩
    · rw [hR.leafIndex]
      refine eOfNat_inj ?_ (hp64 _ (List.getElem_mem _))
        (loadHolds_unique hq (hpos s (by rw [hpl]; exact hs)))
      exact Nat.lt_of_lt_of_le (hwalk' _ _ hw).lt (Nat.pow_le_pow_right (by omega) hd)
    · have hφ := hL.map_eq (fun l ↦ foldRow (lanesOf base l) alphas) (fun j p q hp hq hs ↦ by
        have hj1 : j + 1 < n := by
          rw [← hlen]
          exact (List.getElem?_eq_some_iff.mp hq).1
        have h := hsame j hj1 (by
          rw [List.getD_eq_getElem?_getD, hq, Option.getD_some]
          exact hs) alphas hal hE
        rw [List.getD_eq_getElem?_getD, hq, Option.getD_some, List.getD_eq_getElem?_getD, hp,
          Option.getD_some] at h
        exact h.symm) _ hw
      rw [hφ]
      exact hfold alphas hal hE
  have hslot : ∀ j < n, ((List.range n).map sl.idxOf).getD j 0 = sl.idxOf j := fun j hj ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]
  refine ⟨sl, fun s hs ↦ ⟨(hidx s hs).1, ?_⟩, hwalk', fun p hp ↦ ?_, by rw [List.length_map,
    List.length_range, hpl], fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have := (hopens _ (hidx s hs).1).2.2.1
    rwa [(hidx s hs).2] at this
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have := (hopens j (by rw [← hlen]; exact hj)).2.2.2.2
    rwa [List.getD_eq_getElem _ _ hj] at this
  · rw [List.length_map, List.length_range] at hj
    rw [List.getElem_map, List.getElem_range, hlen]
    exact (hidx j hj).1
  · have hjn : j < n := by rw [← hpl]; exact hj
    obtain ⟨f, hf, hq, -⟩ := key j hjn
    rw [hslot j hjn, hf]
    exact hq
  · have hjn : j < n := by rw [← hpl]; exact hj
    obtain ⟨f, hf, -, hfold⟩ := key j hjn
    rw [hslot j hjn, hf]
    exact hfold

/-- **The level's paths from `pcs_queries`**, on a cap `capK`, `flagK` that passes its checks and
holds the leaves the walk flags: the walk index of each query, by the marks, with the rebuilt
opening's position and fold in the query's record (`PathsOut`). -/
theorem pathsOut_of_queries {base folds w cd n : ℕ} {rd : Reader} {ws : List Walked}
    {leaves reached eqw queries tabs nG : E} {rets : List E}
    (hm : MeaningPcsQueries base folds w cd n rd ws [leaves, reached, eqw, queries, tabs, nG] rets)
    {root : Digest320} {capK : ℕ → ℕ → Digest320} {flagK : ℕ → ℕ → Prop}
    (hcap : CapOk treeHash root (qw * w) (qw * w + cd) capK flagK)
    (hleaf : ∀ i, capLeafFlag rd reached (qw * w) i →
      flagK (qw * w) i ∧ capK (qw * w) i = capLeafAt rd leaves (qw * w) i)
    (hd : qw * w + cd ≤ 64) (hn : n < ordG) {positions : List ℕ} (hpl : positions.length = n)
    (hp64 : ∀ q ∈ positions, q < 2 ^ 64)
    (hpos : ∀ j (hj : j < positions.length), LoadHolds rd queries j (eOfNat positions[j]))
    {alphas : List E} (hal : alphas.length = folds) (hE : EqwAt rd eqw alphas) :
    ∃ slots : List ℕ, PathsOut rd queries base alphas (qw * w) (qw * w + cd) (rowLen base folds)
      capK flagK positions ws slots :=
  have ⟨_, _, h⟩ := pathsOut_of_queries_idx hm hcap hleaf hd hn hpl hp64 hpos hal hE
  ⟨_, h⟩

end LeanVM.Guest.B1.Pcs

end
