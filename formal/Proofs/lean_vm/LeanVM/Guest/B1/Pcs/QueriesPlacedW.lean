/-
  LeanVM.Guest.B1.Pcs.QueriesPlacedW

  `pcs_queries`' placed lemma in the form `pcs_tree`'s takes it.
-/

module

public import LeanVM.Guest.B1.Pcs.QueriesPlacedFn
public import LeanVM.Guest.B1.Pcs.QueriesPlacedWords
public import LeanVM.Guest.B1.Pcs.TreePlacedDefs
public import LeanVM.Guest.B1.Pcs.LeafPlaced
public import LeanVM.Guest.B1.Pcs.LevelParts
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Tactic.Ring

/-!
# `pcs_queries`, placed as a leaf of the tree's shape

* `queriesPlaced_of`: `PlacedAt` of the function at a level's walk, from its completeness
  (`pcs_queries_placedD`), its words' bound (`queries_words_le`) and pops that agree with the
  walk's stream by stream;
* `lvlOf`: the honest walk of a level's phase, the statement's prover's: the openings sorted by
  position, each one's tie and owner, its query and its row's fold;
* the honest walk's facts: its length, its paths (`lvlOf_path`), its slots, its ties' numbers and
  runs in range; `lvlOf_pops`: its pops are the statement's pushes of the level's queries;
  `lvlOf_leafHyp`: the leaves' placed lemma at it; `lvlOf_queriesIn`: a layout with the level's
  words and the cap's leaves holds what it reads;
* **`queriesPlacedW`**: `QueriesPlacedW` at the level's words `queriesLq`, from `pcs_path`'s placed
  lemma at the honest walk.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-- **`pcs_queries` placed as the leaf of its arm**, at a level's walk `X` of `n` paths: on a
layout that holds what the walk reads of the function's caller, by a tree that pops `ps`, which
the walk's pops agree with stream by stream, and is exact, within the leaf's words. -/
theorem queriesPlaced_of {X : Lvl} {n : ℕ} (hn : X.ws.length = n) (hn0 : 0 < n)
    (hn16 : n ≤ 2 ^ 16) (hw1 : 1 ≤ X.w) (hw4 : X.w ≤ 4)
    {ews : List E} {leafRun : List K → List E} {off : ℕ} {Bp : ℕ → ℕ}
    (hleaf : LeafPlacedHyp cert X ews leafRun off)
    (hnode : ∀ k < X.ws.length,
      digestOdd ((X.path k).nodes.getD 0 default) <+: leafRun (X.path k).leaf)
    (hpath : PathPlacedHyp cert X Bp) (hBp : ∀ k < n, Bp k ≤ pathMaxW LeanVM.Guest.Deployed.fs X.w)
    (hslot : ∀ k < n, X.slots.getD k 0 < n)
    (hcode : ∀ k < X.ws.length, (X.path k).tie.code < 3 + 6 * X.w)
    (hruns : ∀ k < X.ws.length, X.runs k ≤ recWins) (A : Adr) (L : Main.Layout)
    (hL : QueriesIn L X A ews) {ps : List Pop} (hps : SameStreams (X.popsFrom 0) ps) :
    PlacedAt cert (queriesFn X.i X.w) L
      [ptr A.capE, ptr A.flagsE, ptr A.eqwE, ptr A.queriesE, ptr A.sqE * gen ^ winTabAt, gen ^ n]
      (Returns [0])
      (armShp (if X.i = 0 then pcsQueriesArms0 else pcsQueriesArms) (X.w - 1) [(5, n)]) ps := by
  obtain ⟨v, hv, hle⟩ := queries_words_le X.i hw1 hw4 hn0 (by omega)
  have hD := pcs_queries_placedD hn hn0 hn16 hw1 hw4 hleaf hnode hpath hBp
    (iterHonest_of hn16 hw4 hslot fun k hk ↦ by rw [qw_eq]; exact hcode k (hn ▸ hk)) hcode hruns
    A L hL
  refine ⟨v, hv, ?_⟩
  rw [armShp, queriesArm_eq X.i hw1 hw4]
  exact CompleteAtDTBR.placedLeaf (ps := ps)
    (hD.mono hle fun rd t ht ↦ ⟨ht.1.trans hps, ht.2⟩) [(5, n)] fun q hq ↦ by
      rw [List.mem_singleton.mp hq]
      exact gen_pow_eq_ofK n

/-! ## The honest walk -/

/-- **The honest walk of a level's phase**: the openings in the order of their positions, each
one's tie and owner (`walkedOf`), its query and its row's fold at the level's challenges. -/
def lvlOf (i w cd : ℕ) (openings : List Opening) (alphas : List E) : Lvl :=
  ⟨i, w, cd, LeanPcs.walkedOf treeHash (qw * w) ((Prover.pcsOpenedQueries openings).map (·.1)),
    (Prover.pcsOpenedQueries openings).map (·.2),
    (Prover.pcsOpenedQueries openings).map fun p ↦ foldRow (lanesOf (levelBase i) p.1.leaf) alphas⟩

variable {i w cd : ℕ} {openings : List Opening} {alphas : List E}

theorem opened_perm (ops : List Opening) : (Prover.pcsOpenedQueries ops).Perm ops.zipIdx :=
  List.mergeSort_perm _ _

theorem opened_length (ops : List Opening) : (Prover.pcsOpenedQueries ops).length = ops.length := by
  rw [(opened_perm ops).length_eq, List.length_zipIdx]

theorem mem_zipIdx_get {α : Type} : ∀ {l : List α} {k0 : ℕ} {p : α × ℕ}, p ∈ l.zipIdx k0 →
    k0 ≤ p.2 ∧ l[p.2 - k0]? = some p.1
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, k0, p, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨le_rfl, by rw [Nat.sub_self]; rfl⟩
    · obtain ⟨h1, h2⟩ := mem_zipIdx_get h
      refine ⟨by omega, ?_⟩
      rw [show p.2 - k0 = (p.2 - (k0 + 1)) + 1 by omega]
      exact h2

/-- An opened query's opening is the phase's at its index. -/
theorem opened_mem {ops : List Opening} {p : Opening × ℕ} (h : p ∈ Prover.pcsOpenedQueries ops) :
    ops[p.2]? = some p.1 :=
  (mem_zipIdx_get ((opened_perm ops).mem_iff.mp h)).2

theorem lvlOf_length : (lvlOf i w cd openings alphas).ws.length = openings.length := by
  show (LeanPcs.walkedOf treeHash (qw * w) _).length = _
  rw [LeanPcs.walkedOf, List.length_mapIdx, List.length_map, opened_length]

/-- The `k`-th path of the honest walk: the `k`-th opened query's opening, with the walk's tie
and owner. -/
theorem lvlOf_path {k : ℕ} (hk : k < openings.length) :
    (lvlOf i w cd openings alphas).path k =
      LeanPcs.walkedAt treeHash (qw * w)
        (((Prover.pcsOpenedQueries openings).map (·.1)).map (·.leafIndex)) k
        ((Prover.pcsOpenedQueries openings).getD k default).1 := by
  have hk' : k < (Prover.pcsOpenedQueries openings).length := by rw [opened_length]; exact hk
  have ho : ((Prover.pcsOpenedQueries openings).map (·.1))[k]? =
      some ((Prover.pcsOpenedQueries openings).getD k default).1 := by
    rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    rfl
  show (LeanPcs.walkedOf treeHash (qw * w) _).getD k default = _
  rw [List.getD_eq_getElem?_getD, getElem?_walkedOf ho]
  rfl

theorem lvlOf_slot {k : ℕ} (hk : k < openings.length) :
    (lvlOf i w cd openings alphas).slots.getD k 0 =
      ((Prover.pcsOpenedQueries openings).getD k default).2 := by
  have hk' : k < (Prover.pcsOpenedQueries openings).length := by rw [opened_length]; exact hk
  show ((Prover.pcsOpenedQueries openings).map (·.2)).getD k 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk']
  rfl

/-- The honest walk's `k`-th query is one of the phase's, whose opening is the path's. -/
theorem lvlOf_opening {k : ℕ} (hk : k < openings.length) :
    openings[(lvlOf i w cd openings alphas).slots.getD k 0]? =
      some ((Prover.pcsOpenedQueries openings).getD k default).1 := by
  have hk' : k < (Prover.pcsOpenedQueries openings).length := by rw [opened_length]; exact hk
  rw [lvlOf_slot hk]
  exact opened_mem (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    exact List.getElem_mem hk')

theorem lvlOf_slot_lt {k : ℕ} (hk : k < openings.length) :
    (lvlOf i w cd openings alphas).slots.getD k 0 < openings.length := by
  have h := lvlOf_opening (i := i) (w := w) (cd := cd) (alphas := alphas) hk
  exact (List.getElem?_eq_some_iff.mp h).1

/-! ## The honest walk's pops -/

theorem flatMap_zipIdx {α β : Type} [Inhabited α] (f : α × ℕ → List β) : ∀ (l : List α) (k0 : ℕ),
    (l.zipIdx k0).flatMap f =
      (List.range' k0 l.length).flatMap fun k ↦ f (l.getD (k - k0) default, k)
  | [], _ => rfl
  | a :: l, k0 => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_cons, List.range'_succ,
      List.flatMap_cons, flatMap_zipIdx f l (k0 + 1), Nat.sub_self]
    refine congrArg (f (a, k0) ++ ·) (flatMap_congr_mem fun k hk ↦ ?_)
    have : k0 + 1 ≤ k := (List.mem_range'_1.mp hk).1
    rw [show k - k0 = (k - (k0 + 1)) + 1 by omega]
    rfl

/-- **An iteration's pops are the statement's pushes of its query**, at the honest walk. -/
theorem lvlOf_iterPops {k : ℕ} (hk : k < openings.length) :
    iterPops (decide (i = 0)) ((lvlOf i w cd openings alphas).slots.getD k 0)
        ((lvlOf i w cd openings alphas).path k) =
      Prover.pcsQueryPushes (decide (i = 0)) (qw * w)
        ((Prover.pcsOpenedQueries openings).map (·.1.leafIndex)) k
        ((Prover.pcsOpenedQueries openings).getD k default) := by
  have e : (Prover.pcsOpenedQueries openings).map (·.1.leafIndex) =
      ((Prover.pcsOpenedQueries openings).map (·.1)).map (·.leafIndex) := by
    rw [List.map_map]
    rfl
  rw [lvlOf_path hk, lvlOf_slot hk, e, LeanPcs.walkedAt, ← ofSpec_pcsTieAt]
  unfold iterPops pathPops LeanPcs.walkedBy Prover.pcsQueryPushes
  simp only [Tie.ofSpec_code, Tie.ofSpec_hashed, ← pcsOwnerAt_eq]
  generalize Prover.pcsTieAt _ _ k = t
  cases t <;> rfl

/-- **The honest walk's pops are the statement's pushes of the level's queries.** -/
theorem lvlOf_pops (depth : ℕ) (hd : depth - Prover.pcsCapDepth depth = qw * w) :
    (lvlOf i w cd openings alphas).popsFrom 0 =
      (Prover.pcsOpenedQueries openings).zipIdx.flatMap fun x ↦
        Prover.pcsQueryPushes (decide (i = 0)) (depth - Prover.pcsCapDepth depth)
          ((Prover.pcsOpenedQueries openings).map (·.1.leafIndex)) x.2 x.1 := by
  rw [flatMap_zipIdx, opened_length, hd, Lvl.popsFrom, lvlOf_length, Nat.sub_zero]
  refine flatMap_congr_mem fun k hk ↦ ?_
  have hk' : k < openings.length := by simpa using (List.mem_range'_1.mp hk).2
  rw [Nat.sub_zero]
  exact lvlOf_iterPops hk'

/-! ## The honest walk's side conditions -/

theorem getElem?_getD_of_lt {α : Type} [Inhabited α] {l : List α} {k : ℕ} (hk : k < l.length) :
    l[k]? = some (l.getD k default) := by
  rw [List.getD_eq_getElem _ _ hk, List.getElem?_eq_getElem hk]

/-- **The honest walk's paths pass the guest's checks**, on the labelling its openings give. -/
theorem lvlOf_ok {root : Digest320}
    (hwalk : Walk treeHash root (qw * w + cd) ((Prover.pcsOpenedQueries openings).map (·.1)))
    {k : ℕ} (hk : k < openings.length) :
    ((lvlOf i w cd openings alphas).path k).Ok treeHash
      (labelOf treeHash root (qw * w + cd) ((Prover.pcsOpenedQueries openings).map (·.1)))
      (capFlag ((Prover.pcsOpenedQueries openings).map (·.1))) (qw * w) (qw * w + cd)
      (lvlOf i w cd openings alphas).ws k :=
  Walk.walkOk (h := hwalk) (hd := Nat.le_add_right _ _) k _
    (getElem?_getD_of_lt (lt_of_lt_of_eq hk (lvlOf_length (i := i) (w := w) (cd := cd)
      (openings := openings) (alphas := alphas)).symm))

theorem lvlOf_code {root : Digest320}
    (hwalk : Walk treeHash root (qw * w + cd) ((Prover.pcsOpenedQueries openings).map (·.1)))
    {k : ℕ} (hk : k < openings.length) :
    ((lvlOf i w cd openings alphas).path k).tie.code < 3 + 6 * w := by
  have := (lvlOf_ok (i := i) (alphas := alphas) hwalk hk).code_lt
  rwa [qw_eq] at this

theorem lvlOf_runs (hw4 : w ≤ 4) (k : ℕ) : (lvlOf i w cd openings alphas).runs k ≤ recWins := by
  have h := Tie.hashed_le (qw * w) ((lvlOf i w cd openings alphas).path k).tie
  have h4 : recWins = 4 := rfl
  show (((lvlOf i w cd openings alphas).path k).tie.hashed (qw * w) + (qw - 1)) / qw ≤ recWins
  rw [h4]
  rw [qw_eq] at h ⊢
  omega

/-! ## The honest layout -/

theorem single_prefix_drop {l : List E} {s : ℕ} {x : E} (h : l[s]? = some x) :
    [x] <+: l.drop s := by
  obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hs]
  exact ⟨_, rfl⟩

/-- Word `s` of an entry lies in the layout. -/
theorem subRun_at {L : Main.Layout} {e : ℕ} {l : List E} (hm : (e, l) ∈ L) {s : ℕ} {x : E}
    (h : l[s]? = some x) : SubRun L (e + s) [x] :=
  ⟨_, hm, s, rfl, single_prefix_drop h⟩

theorem length_flatMap3 {f : ℕ → List E} (h3 : ∀ x, (f x).length = 3) :
    ∀ n, ((List.range n).flatMap f).length = 3 * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap3 h3 n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h3]
    omega

/-- Blocks of three words one after another: block `x` lies at `3 x`. -/
theorem flatMap3_drop {f : ℕ → List E} (h3 : ∀ x, (f x).length = 3) :
    ∀ {n x : ℕ}, x < n → f x <+: ((List.range n).flatMap f).drop (3 * x)
  | n + 1, x, hx => by
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | rfl
    · rw [List.drop_append_of_le_length (by rw [length_flatMap3 h3]; omega)]
      exact (flatMap3_drop h3 h).trans (List.prefix_append _ _)
    · rw [List.drop_left' (length_flatMap3 h3 x)]

theorem map_range_getD0 (l : List E) : ((List.range l.length).map fun r ↦ l.getD r 0) = l := by
  refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ h2]

theorem prefix_of_getD {l m : List E} (hl : l.length ≤ m.length)
    (h : ∀ j < l.length, m.getD j 0 = l.getD j 0) : l <+: m := by
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [hl]) fun j h1 h2 ↦ ?_
  have := h j h1
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h1] at this
  rw [List.getElem_take]
  exact this.symm

theorem lvlOf_fold {k : ℕ} (hk : k < openings.length) :
    (lvlOf i w cd openings alphas).folds.getD k 0 =
      foldRow (lanesOf (levelBase i) ((Prover.pcsOpenedQueries openings).getD k default).1.leaf)
        alphas := by
  have hk' : k < (Prover.pcsOpenedQueries openings).length := by rw [opened_length]; exact hk
  show ((Prover.pcsOpenedQueries openings).map _).getD k 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk']
  rfl

/-- A query's place in the walk is its path's. -/
theorem placeOf_slot {k : ℕ} (hk : k < openings.length) :
    placeOf openings ((lvlOf i w cd openings alphas).slots.getD k 0) = k := by
  have hk' : k < ((Prover.pcsOpenedQueries openings).map (·.2)).length := by
    rw [List.length_map, opened_length]
    exact hk
  have hnd : ((Prover.pcsOpenedQueries openings).map (·.2)).Nodup := by
    have hp := (opened_perm openings).map (·.2)
    rw [List.zipIdx_map_snd] at hp
    exact hp.nodup_iff.mpr List.nodup_range'
  show ((Prover.pcsOpenedQueries openings).map (·.2)).idxOf
    (((Prover.pcsOpenedQueries openings).map (·.2)).getD k 0) = k
  rw [List.getD_eq_getElem _ _ hk']
  have hlt : ((Prover.pcsOpenedQueries openings).map (·.2)).idxOf
      ((Prover.pcsOpenedQueries openings).map (·.2))[k] <
      ((Prover.pcsOpenedQueries openings).map (·.2)).length :=
    List.idxOf_lt_length_of_mem (List.getElem_mem hk')
  exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)

theorem lvlOf_leafIndex {k : ℕ} (hk : k < openings.length) :
    ((lvlOf i w cd openings alphas).path k).leafIndex =
      (openings.getD ((lvlOf i w cd openings alphas).slots.getD k 0) default).leafIndex := by
  have h := lvlOf_opening (i := i) (w := w) (cd := cd) (alphas := alphas) hk
  have e : openings.getD ((lvlOf i w cd openings alphas).slots.getD k 0) default =
      ((Prover.pcsOpenedQueries openings).getD k default).1 := by
    rw [List.getD_eq_getElem?_getD, h]
    rfl
  rw [lvlOf_path hk, e]
  rfl

theorem lvlOf_leaf_eq {k : ℕ} (hk : k < openings.length) :
    ((lvlOf i w cd openings alphas).path k).leaf =
      ((Prover.pcsOpenedQueries openings).getD k default).1.leaf := by
  rw [lvlOf_path hk]
  rfl

theorem lvlOf_row (hrows : ∀ o ∈ openings, o.leaf.length = rowLen (levelBase i) (levelFolds i))
    {k : ℕ} (hk : k < openings.length) :
    ((lvlOf i w cd openings alphas).path k).leaf.length = rowLen (levelBase i) (levelFolds i) := by
  have h := lvlOf_opening (i := i) (w := w) (cd := cd) (alphas := alphas) hk
  rw [lvlOf_leaf_eq hk]
  exact hrows _ (List.mem_of_getElem? h)

/-- **The honest walk's leaves' nodes lie first in their runs.** -/
theorem lvlOf_node (hrows : ∀ o ∈ openings, o.leaf.length = rowLen (levelBase i) (levelFolds i))
    {k : ℕ} (hk : k < openings.length) :
    digestOdd (((lvlOf i w cd openings alphas).path k).nodes.getD 0 default) <+:
      leafRunW i ((lvlOf i w cd openings alphas).path k).leaf := by
  have hrow := lvlOf_row (w := w) (cd := cd) (alphas := alphas) hrows hk
  have hn0 : ((lvlOf i w cd openings alphas).path k).nodes.getD 0 default =
      leafDigest ((lvlOf i w cd openings alphas).path k).leaf := by
    rw [lvlOf_path hk, LeanPcs.walkedAt, walkedBy_nodes_getD _ _ _ (Nat.zero_le _)]
    rfl
  rw [hn0]
  exact prefix_of_getD (by simp [digestOdd, leafRunW]) fun j hj ↦
    leafRunW_node hrow (by simpa [digestOdd] using hj)

/-- **The leaves' placed lemma at the honest walk**, on the eq table of the level's challenges and
each row's fold. -/
theorem lvlOf_leafHyp (hR : B1.VerifySub.DeployedRuns cert) (hal : alphas.length = levelFolds i)
    (hrows : ∀ o ∈ openings, o.leaf.length = rowLen (levelBase i) (levelFolds i)) :
    LeafPlacedHyp cert (lvlOf i w cd openings alphas) (eqKernel alphas) (leafRunW i)
      (cert (leafFn i) (.n (leafOut i))) := by
  intro j eqwE queryE Lin hj heqw hq
  have hj' : j < openings.length := lt_of_lt_of_eq hj lvlOf_length
  have hrow := lvlOf_row (w := w) (cd := cd) (alphas := alphas) hrows hj'
  have hws : (eqKernel alphas).length = 2 ^ levelFolds i := by rw [eqKernel_length, hal]
  have hfold : (lvlOf i w cd openings alphas).folds.getD j 0 =
      leafFoldW i ((lvlOf i w cd openings alphas).path j).leaf (eqKernel alphas) := by
    have h := leafFoldW_eqw (i := i) hrow hal
    rw [← hws, map_range_getD0] at h
    rw [h, lvlOf_fold hj', lvlOf_leaf_eq hj']
  rw [hfold] at hq
  exact pcs_leaf_placedF hR i hrow hws eqwE queryE Lin heqw hq

/-- **A layout that holds the level's words and the cap's leaves holds what the honest walk reads
of `pcs_queries`' caller.** -/
theorem lvlOf_queriesIn {root : Digest320} (hcd : 1 ≤ cd)
    (hwalk : Walk treeHash root (qw * w + cd) ((Prover.pcsOpenedQueries openings).map (·.1)))
    {sqE queriesE capE flagsE eqwE : ℕ} {winsE : ℕ → ℕ} {Lin : Main.Layout}
    (hLq : ∀ e ∈ queriesLq i w cd openings alphas sqE queriesE winsE, e ∈ Lin)
    (hcap : (capE, (List.range (2 ^ cd)).flatMap fun x ↦ Prover.pcsNodeCells
      (Prover.pcsCapNode (qw * w + cd) ((Prover.pcsOpenedQueries openings).map (·.1)) (qw * w) x)) ∈
        Lin)
    (hflags : (flagsE, (List.range (2 ^ cd)).map fun x ↦
      if Prover.pcsCapFlag ((Prover.pcsOpenedQueries openings).map (·.1)) (qw * w) x then (1 : E)
      else 0) ∈ Lin)
    (heqw : (eqwE, eqKernel alphas) ∈ Lin) :
    QueriesIn Lin (lvlOf i w cd openings alphas)
      ⟨sqE, 0, capE, flagsE, eqwE, queriesE,
        fun k ↦ winsE ((lvlOf i w cd openings alphas).slots.getD k 0)⟩ (eqKernel alphas) := by
  have hlen : ∀ {k}, k < (lvlOf i w cd openings alphas).ws.length → k < openings.length :=
    fun h ↦ lt_of_lt_of_eq h lvlOf_length
  refine ⟨hLq _ (List.mem_append_left _ (List.mem_cons_self ..)), heqw, fun k hk ↦ ?_,
    fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk hr ↦ ?_⟩
  · have hs := lvlOf_slot_lt (i := i) (w := w) (cd := cd) (alphas := alphas) (hlen hk)
    have := subRun_at (hLq _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (s := (lvlOf i w cd openings alphas).slots.getD k 0)
      (x := ptr (winsE ((lvlOf i w cd openings alphas).slots.getD k 0)))
      (by rw [List.getElem?_map, List.getElem?_range hs]; rfl)
    rwa [Nat.add_right_comm] at this
  · have hs := lvlOf_slot_lt (i := i) (w := w) (cd := cd) (alphas := alphas) (hlen hk)
    have := subRun_at (hLq _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
      (s := (lvlOf i w cd openings alphas).slots.getD k 0) (x := gen ^ k)
      (by rw [List.getElem?_map, List.getElem?_range hs, Option.map_some, placeOf_slot (hlen hk)])
    rwa [Nat.add_right_comm] at this
  · have ho := lvlOf_opening (i := i) (w := w) (cd := cd) (alphas := alphas) (hlen hk)
    have := subRun_at (hLq _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_singleton_self _))))))
      (s := (lvlOf i w cd openings alphas).slots.getD k 0)
      (x := (lvlOf i w cd openings alphas).folds.getD k 0)
      (by rw [List.getElem?_map, ho, Option.map_some, lvlOf_fold (hlen hk)])
    rwa [Nat.add_right_comm] at this
  · have hs := lvlOf_slot_lt (i := i) (w := w) (cd := cd) (alphas := alphas) (hlen hk)
    rw [lvlOf_leafIndex (hlen hk)]
    exact SubRun.of_mem (hLq _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, List.mem_range.mpr hs, rfl⟩)))
  · show SubRun Lin (capE + 3 * capIdx w ((lvlOf i w cd openings alphas).path k).leafIndex)
        (digestOdd (((lvlOf i w cd openings alphas).path k).nodes.getD (qw * w) default)) ∧
      SubRun Lin (flagsE + capIdx w ((lvlOf i w cd openings alphas).path k).leafIndex) [1]
    have hok := lvlOf_ok (i := i) (alphas := alphas) hwalk (hlen hk)
    obtain ⟨hfl, hnd⟩ : ((lvlOf i w cd openings alphas).path k).Reaches
        (labelOf treeHash root (qw * w + cd) ((Prover.pcsOpenedQueries openings).map (·.1)))
        (capFlag ((Prover.pcsOpenedQueries openings).map (·.1))) (qw * w) := by
      have ht := hok.tie
      cases hp : ((lvlOf i w cd openings alphas).path k).tie with
      | first => rw [hp] at ht; exact ht.2
      | cap => rw [hp] at ht; exact ht.2
      | same => rw [hp] at hr; exact hr.elim
      | level d => rw [hp] at hr; exact hr.elim
    have hidx : capIdx w ((lvlOf i w cd openings alphas).path k).leafIndex < 2 ^ cd :=
      Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hok.lt)
    refine ⟨⟨_, hcap, 3 * capIdx w ((lvlOf i w cd openings alphas).path k).leafIndex, rfl, ?_⟩,
      subRun_at hflags (by
        rw [List.getElem?_map, List.getElem?_range hidx, Option.map_some, capIdx,
          (pcsCapFlag_iff _ _ _).mpr hfl]
        rfl)⟩
    have h3 := flatMap3_drop (f := fun x ↦ Prover.pcsNodeCells (Prover.pcsCapNode (qw * w + cd)
      ((Prover.pcsOpenedQueries openings).map (·.1)) (qw * w) x)) (fun _ ↦ rfl) hidx
    rw [pcsCapNode_eq root _ (by omega), capIdx] at h3
    rw [← hnd]
    exact h3

/-! ## The statement `pcs_tree` takes -/

theorem levelFolds_eq_fold (i : ℕ) : levelFolds i = levelFold i := by
  unfold levelFolds levelFold
  split <;> rfl

/-- **`pcs_queries`' placed lemma, in the form `pcs_tree`'s takes it** (`QueriesPlacedW`): at level
`i` of `2^n` words, on a phase of the level's count of openings whose rows have the level's width
and whose openings, sorted by position, are in the order of the walk, on the eq table of the
level's challenges, with the level's words `queriesLq`. It takes `pcs_path`'s placed lemma at the
honest walk, within the most words of a path. -/
theorem queriesPlacedW (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i < levelCount n)
    {openings : List Opening} {alphas : List E} {root : Digest320}
    (hlen : openings.length = levelQueries n i) (hal : alphas.length = levelFold i)
    (hrows : ∀ o ∈ openings, o.leaf.length = rowLen (levelBase i) (levelFolds i))
    (hwalk : Walk treeHash root (levelDepth n i) ((Prover.pcsOpenedQueries openings).map (·.1)))
    {Bp : ℕ → ℕ}
    (hpath : PathPlacedHyp cert (lvlOf i (levelWindows n i) (levelCapDepth n i) openings alphas) Bp)
    (hBp : ∀ k, Bp k ≤ pathMaxW LeanVM.Guest.Deployed.fs (levelWindows n i))
    (sqE queriesE : ℕ) (winsE : ℕ → ℕ) :
    QueriesPlacedW cert n i openings alphas (ptr queriesE) (ptr sqE * gen ^ winTabAt)
      (queriesLq i (levelWindows n i) (levelCapDepth n i) openings alphas sqE queriesE winsE) := by
  obtain ⟨-, hq9, -, -, -, -, -, -, hcmin, -, -, hw1, hw4, hdep, -⟩ := levelTables h16 h32 hi
  have hdep' : qw * levelWindows n i + levelCapDepth n i = levelDepth n i := by omega
  have hcd : 1 ≤ levelCapDepth n i := le_trans (by decide) hcmin
  have hn0 := levelQueries_pos h16 h32 hi
  have hn16 : levelQueries n i ≤ 2 ^ 16 := le_trans (le_of_lt hq9) (by decide)
  have hcapd : levelDepth n i - Prover.pcsCapDepth (levelDepth n i) = qw * levelWindows n i := by
    have e : Prover.pcsCapDepth (levelDepth n i) = levelCapDepth n i := rfl
    rw [e]
    omega
  intro capE flagsE eqwE Lin hLq hcap hflags heqw
  have hcap' : (capE, (List.range (2 ^ levelCapDepth n i)).flatMap fun x ↦ Prover.pcsNodeCells
      (Prover.pcsCapNode (qw * levelWindows n i + levelCapDepth n i)
        ((Prover.pcsOpenedQueries openings).map (·.1)) (qw * levelWindows n i) x)) ∈ Lin := by
    have := hcap
    rw [capLeafCells, ← hdep', Nat.add_sub_cancel] at this
    exact this
  have hflags' : (flagsE, (List.range (2 ^ levelCapDepth n i)).map fun x ↦
      if Prover.pcsCapFlag ((Prover.pcsOpenedQueries openings).map (·.1))
        (qw * levelWindows n i) x then (1 : E) else 0) ∈ Lin := by
    have := hflags
    rw [capLeafFlags, ← hdep', Nat.add_sub_cancel] at this
    exact this
  rw [← hdep'] at hwalk
  have hXl : (lvlOf i (levelWindows n i) (levelCapDepth n i) openings alphas).ws.length =
      levelQueries n i := lvlOf_length.trans hlen
  have hlt : ∀ {k}, k < (lvlOf i (levelWindows n i) (levelCapDepth n i) openings alphas).ws.length →
      k < openings.length := fun h ↦ lt_of_lt_of_eq h lvlOf_length
  exact queriesPlaced_of (X := lvlOf i (levelWindows n i) (levelCapDepth n i) openings alphas) hXl
    hn0 hn16 hw1 hw4 (lvlOf_leafHyp hR (hal.trans (levelFolds_eq_fold i).symm) hrows)
    (fun k hk ↦ lvlOf_node hrows (hlt hk)) hpath (fun k _ ↦ hBp k)
    (fun k hk ↦ by
      rw [← hlen] at hk ⊢
      exact lvlOf_slot_lt hk)
    (fun k hk ↦ lvlOf_code hwalk (hlt hk)) (fun k _ ↦ lvlOf_runs hw4 k)
    ⟨sqE, 0, capE, flagsE, eqwE, queriesE, fun k ↦ winsE
      ((lvlOf i (levelWindows n i) (levelCapDepth n i) openings alphas).slots.getD k 0)⟩ Lin
    (lvlOf_queriesIn hcd hwalk hLq hcap' hflags' heqw)
    (ps := queryPushes (decide (i = 0)) (levelDepth n i) openings)
    (SameStreams.of_eq (lvlOf_pops (levelDepth n i) hcapd))

end
end LeanVM.Guest.B1.Pcs
