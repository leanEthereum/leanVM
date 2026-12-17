module

public import LeanVM.Privacy.Paths
import LeanVM.Protocol.WithHashBridge

/-!
# Expanding a native opening into consistent full paths

The native decoder in `Spec.Verifier.Transcript` retains a unique pair of
children at each used parent. Following the returned siblings recovers those
very pairs, even if distinct inputs have the same digest. This proves the
converse to `openWith_restore` for query positions in the stated tree.
-/

@[expose] public section

namespace LeanVM.Privacy.Paths

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

private abbrev Node := ℕ × Digest256
private abbrev Pair := ℕ × Digest256 × Digest256

variable {H : Bytes → Digest256} {root : Digest256} {height width row : ℕ}
  {ps : List ℕ} {bytes rest : Bytes} {phase : List Opening}

private theorem children_mem {nodes : List Node} {pairs : List Pair}
    {o : Opening} {k : ℕ} (hp : Paired nodes pairs)
    (ho : (o.leafIndex / 2 ^ k, ownAt H o k) ∈ nodes)
    (hs : o.path.getD k default = siblingIn pairs (o.leafIndex / 2 ^ k)) :
    (o.leafIndex / 2 ^ (k + 1), leftAt H o k, rightAt H o k) ∈ pairs := by
  obtain ⟨l, r, hm, hd⟩ := hp.holds _ _ ho
  unfold leftAt rightAt
  rw [hs, hp.siblingIn_eq hm, ← hd, pow_succ, ← Nat.div_div_eq_div_mul]
  split <;> exact hm

private def childrenAt (levels : List (List Pair)) (k parent : ℕ) : Option Pair :=
  levels[k]?.bind fun pairs ↦ pairs.find? (·.1 = parent)

/-- Starting at level `j`, every pair on the remaining path can be found in
the corresponding list returned by the native climb. -/
private theorem climb_children {nodes top : List Node} {levels : List (List Pair)}
    {o : Opening} {j : ℕ} (hs : (nodes.map Prod.fst).Pairwise (· < ·))
    (hr : climbLevelsWithHash (m := Id) H height nodes bytes = some (levels, top, rest))
    (ho : (o.leafIndex / 2 ^ j, ownAt H o j) ∈ nodes)
    (hp : o.path.drop j = siblingsOf levels (o.leafIndex / 2 ^ j)) :
    ∀ k < height, childrenAt levels k (o.leafIndex / 2 ^ (j + k + 1)) =
      some (o.leafIndex / 2 ^ (j + k + 1), leftAt H o (j + k), rightAt H o (j + k)) := by
  induction height generalizing nodes levels bytes j with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ height ih =>
    rw [climbLevelsWithHash_succ_id] at hr
    rcases he : pairUp nodes bytes with _ | ⟨pairs, remaining⟩ <;> rw [he] at hr
    · cases hr
    dsimp only at hr
    split at hr
    · cases hr
    next above top' rest' hnext =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      have paired := pairUp_paired nodes bytes hs he
      rw [siblingsOf_cons] at hp
      have hsib : o.path.getD j default = siblingIn pairs (o.leafIndex / 2 ^ j) := by
        have hget : o.path[j]? = some (siblingIn pairs (o.leafIndex / 2 ^ j)) := by
          have h := congrArg (fun xs : List Digest256 ↦ xs[0]?) hp
          simpa [List.getElem?_drop] using h
        rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
      have hm := children_mem paired ho hsib
      intro k hk
      cases k with
      | zero => exact find?_of_pairwise paired.ascending hm
      | succ k =>
        let up := pairs.map fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2))
        have ha : (up.map Prod.fst).Pairwise (· < ·) := by
          rw [show up.map Prod.fst = pairs.map Prod.fst by rw [List.map_map]; rfl]
          exact paired.ascending
        have hn : (o.leafIndex / 2 ^ (j + 1), ownAt H o (j + 1)) ∈ up := by
          rw [ownAt_succ]
          exact List.mem_map.mpr ⟨_, hm, rfl⟩
        have hd : o.path.drop (j + 1) = siblingsOf above (o.leafIndex / 2 ^ (j + 1)) := by
          rw [← List.drop_drop, hp, pow_succ, ← Nat.div_div_eq_div_mul]
          rfl
        have h := ih ha hnext hn hd k (Nat.lt_of_succ_lt_succ hk)
        simpa only [childrenAt, List.getElem?_cons_succ, Nat.succ_add, Nat.add_succ] using h

private def expanded (leaves : List (ℕ × List K)) (levels : List (List Pair))
    (q : ℕ) : Opening :=
  ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩

private theorem expanded_children {leaves : List (ℕ × List K)}
    {levels : List (List Pair)} {top : List Node} {q : ℕ}
    (hs : (leaves.map Prod.fst).Pairwise (· < ·))
    (hr : climbLevelsWithHash (m := Id) H height
      (leaves.map fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) bytes = some (levels, top, rest))
    (hq : q ∈ leaves.map Prod.fst) (k : ℕ) (hk : k < height) :
    childrenAt levels k (q / 2 ^ (k + 1)) =
      some (q / 2 ^ (k + 1), leftAt H (expanded leaves levels q) k,
        rightAt H (expanded leaves levels q) k) := by
  let nodes := leaves.map fun p ↦ (p.1, H (p.2.flatMap K.toBytes))
  have ha : (nodes.map Prod.fst).Pairwise (· < ·) := by
    rw [show nodes.map Prod.fst = leaves.map Prod.fst by rw [List.map_map]; rfl]
    exact hs
  let o := expanded leaves levels q
  have hn : (o.leafIndex / 2 ^ 0, ownAt H o 0) ∈ nodes := by
    obtain ⟨⟨q', leaf⟩, hm, rfl⟩ := List.mem_map.mp hq
    simp only [o, expanded, pow_zero, Nat.div_one, ownAt,
      show leaves.find? (·.1 = q') = some (q', leaf) from find?_of_pairwise hs hm,
      Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  have hp : o.path.drop 0 = siblingsOf levels (o.leafIndex / 2 ^ 0) := by
    rw [List.drop_zero, pow_zero, Nat.div_one]
    rfl
  have h := climb_children ha hr hn hp k hk
  rw [Nat.zero_add] at h
  exact h

/-- The native decoder supplies the same ordered children on both paths at
every common parent. The strict order of the `pairUp` output gives uniqueness. -/
theorem openWithHash_agrees
    (hr : openWithHash (m := Id) H root height width row ps bytes = some (phase, rest)) :
    ∀ a ∈ phase, ∀ b ∈ phase, PairAgrees H height a b := by
  rw [openWithHash_id_eq] at hr
  rcases he : readLeaves width row (distinctPositions ps) [] bytes with
    _ | ⟨leaves, remaining⟩ <;> rw [he] at hr
  · cases hr
  dsimp only at hr
  split at hr
  · cases hr
  next levels top rest' hcl =>
    split at hr
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      obtain ⟨new, hnew, hpos, -⟩ := readLeaves_eq_some _ he
      rw [List.nil_append] at hnew
      subst new
      have hs : (leaves.map Prod.fst).Pairwise (· < ·) := hpos ▸ distinctPositions_pairwise ps
      have hm (q : ℕ) (hq : q ∈ ps) : q ∈ leaves.map Prod.fst := by
        rw [hpos]
        exact mem_distinctPositions.mpr hq
      intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      change PairAgrees H height (expanded leaves levels p) (expanded leaves levels q)
      refine ⟨fun h ↦ ?_, fun k hk h ↦ ?_⟩
      · change p = q at h
        rw [h]
      · change p / 2 ^ (k + 1) = q / 2 ^ (k + 1) at h
        have hp' := expanded_children hs hcl (hm p hp) k hk
        have hq' := expanded_children hs hcl (hm q hq) k hk
        rw [h] at hp'
        exact Prod.mk.inj (Prod.mk.inj (Option.some.inj (hp'.symm.trans hq'))).2
    · cases hr

/-- Sorting an accepted opening yields a passing full-path witness. The index
bound is the verifier's query range and makes the comparison an exact bit test. -/
theorem checked_of_openWithHash (hb : ∀ q ∈ ps, q < 2 ^ height)
    (hr : openWithHash (m := Id) H root height width row ps bytes = some (phase, rest)) :
    ∃ paths, ps.Perm (paths.map Opening.leafIndex) ∧
      Checked H root height width row paths ∧ restore paths ps = phase := by
  obtain ⟨⟨leaf, path, he⟩, -, hok⟩ := openWithHash_id H hr
  have hi : phase.map Opening.leafIndex = ps := by
    rw [he, List.map_map]
    exact List.map_id _
  let paths := phase.mergeSort (fun a b ↦ a.leafIndex ≤ b.leafIndex)
  have hperm : paths.Perm phase := List.mergeSort_perm _ _
  have hs : paths.Pairwise fun a b ↦ a.leafIndex ≤ b.leafIndex := by
    have h : paths.Pairwise fun a b ↦ decide (a.leafIndex ≤ b.leafIndex) = true :=
      List.pairwise_mergeSort (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
        (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
    simpa only [decide_eq_true_eq] using h
  have hcheck : Checked H root height width row paths := by
    refine ⟨fun o ho ↦ hb _ ?_, fun o ho ↦ (hok o (hperm.mem_iff.mp ho)).1,
      fun o ho ↦ ?_, fun o ho ↦ ?_, hs.isChain.imp_of_mem_imp ?_⟩
    · rw [← hi]
      exact List.mem_map_of_mem (hperm.mem_iff.mp ho)
    · exact ((openOneWithHash_id_iff H).mp (hok o (hperm.mem_iff.mp ho)).2).2.1
    · exact ((openOneWithHash_id_iff H).mp (hok o (hperm.mem_iff.mp ho)).2).2.2
    · intro a b ha hb' hab
      refine ⟨openWithHash_agrees hr a (hperm.mem_iff.mp ha) b (hperm.mem_iff.mp hb'),
        fun k _ h ↦ ?_⟩
      have hle := Nat.div_le_div_right (c := 2 ^ k) hab
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
      omega
  refine ⟨paths, hi ▸ hperm.symm.map Opening.leafIndex, hcheck, ?_⟩
  have heq : phase.map (atIndex paths ∘ Opening.leafIndex) = phase.map id :=
    List.map_congr_left fun _ ho ↦ hcheck.atIndex_eq (hperm.mem_iff.mpr ho)
  rw [restore, ← hi, List.map_map, heq, List.map_id]

/-- Equivalence for the native parser. A successful suffix exists exactly when
the checks pass on full paths whose routed positions are the requested multiset.
The statement specifies the returned openings and the untouched prefix. -/
theorem openWith_iff (F : KeccakState → KeccakState) (hb : ∀ q ∈ ps, q < 2 ^ height) :
    (∃ suffix, openWith (m := Id) F root height width row ps (rest ++ suffix) =
        some (phase, rest)) ↔
      ∃ paths, ps.Perm (paths.map Opening.leafIndex) ∧
        Checked (keccak256With (m := Id) F) root height width row paths ∧
        restore paths ps = phase := by
  constructor
  · rintro ⟨suffix, h⟩
    rw [openWith_eq_withHash] at h
    exact checked_of_openWithHash hb h
  · rintro ⟨paths, hp, hc, rfl⟩
    exact ⟨_, openWith_restore F hc hp rest⟩

end LeanVM.Privacy.Paths

end
