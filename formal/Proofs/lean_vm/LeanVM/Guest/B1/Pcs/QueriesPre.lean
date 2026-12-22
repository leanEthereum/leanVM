/-
  LeanVM.Guest.B1.Pcs.QueriesPre

  What an iteration of `pcs_queries`' loop hands `pcs_path`, and the record its path leaves.
-/

module

public import LeanVM.Guest.B1.Pcs.QueriesSound
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# An iteration of `pcs_queries`' loop, around its path

* `pqIter_pre`: the `j`-th iteration's block gives `PathPre` at the words it passes `pcs_path`, the
  row off its leaf's call's frame: the first half of `pqIter_sound`, before `pcs_path`'s soundness.
* `pqIter_rec`: the iteration's walked path is in the tree and its record lies at the `j`-th place
  of `links` (`pqIter_sound`).
* `pqIter_tie`: the arm the iteration's dispatch enters, and under an arm other than the first's a
  path before (`tieOk_pos`).
* `walkRecs_snoc`: the records of the paths walked so far, with one more.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

public section

variable {κ : ℕ} {L : MemoryImage κ} {rd : Reader}

/-- **What an iteration hands `pcs_path`**, the `j`-th, at its frame `τ`: with `n_last = g^(n - 1)`,
the records naming positions, the split tables, the record before the first, and the records of the
`j` paths `ws` before it in `links`, `PathPre` holds at the path's arguments, at the position its
query's record names and the row off its leaf's call's frame. -/
theorem pqIter_pre (hleaf : LeafSound) (hκ : κ ≤ 32) (hrd : rd = L.read) {C : CallRel}
    {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V) (hCle : CallRel.Le C (coreProgram.Rel rd))
    {i w cd n : ℕ} (hn1 : 1 ≤ n) (hn : n < 512) {τ : Val}
    (hA : BlockOkC C rd τ (pqLoopA (levelBase i) w)) (hnl : τ pqNLast = gen ^ (n - 1))
    (hrecs : QueryRecsOk rd (τ pqQueries) n (qw * w + cd) cd) (hT : SplitTabs rd (τ pqTabs)) {j : ℕ}
    (hx : τ pqXi = gen ^ j) (hj : j < n) (hfirst : LoadHolds rd (τ pqLinks) recWins 0)
    {ws : List Walked} {folds : List E} (hlen : ws.length = j)
    (hws : WalkRecs rd w cd (τ pqLinks) ws folds)
    (hin : ∀ p ∈ ws, p.leafIndex < 2 ^ (qw * w + cd)) :
    ∃ q, PathPre w cd rd (τ pqLeaf) (τ pqRec) (τ pqPrev) (τ pqLinks) (τ pqXi)
    (τ pqTabs) j ws folds q
      (leafRow i (V (leafFn i) [τ pqEqw, τ pqQuery] [τ pqLeaf])) (τ (.n pqW)) (τ pqFold) := by
  -- the record before the path's, and the path's
  have m0 : τ (.n pqT) = τ pqXi * τ pqXi := hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m1 : τ (.n (pqT + 1)) = τ (.n pqT) * τ (.n pqT) :=
      hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m2 : τ (.n (pqT + 2)) = τ (.n (pqT + 1)) * τ (.n (pqT + 1)) :=
    hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m3 : τ pqPrev = τ pqLinks * τ (.n (pqT + 2)) :=
      hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have hprev : τ pqPrev = τ pqLinks * gen ^ (pcsRec * j) := by
    rw [m3, m2, m1, m0, hx, show pcsRec * j = j * 8 from Nat.mul_comm _ _, pow_mul]
    generalize gen ^ j = y
    ring
  have c6 : τ (.n (pqW + 6)) = word (2 ^ pcsRec) 0 :=
    hA.atom (a := .const _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have m7 : τ pqRec = τ pqPrev * τ (.n (pqW + 6)) :=
    hA.atom (a := .mul _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have hrecP : τ pqRec = τ pqPrev * gen ^ pcsRec := by rw [m7, c6, word_two_pow (by decide)]
  have hrec : τ pqRec = pathRecPtr (τ pqLinks) j := by
    rw [hrecP, hprev, pathRecPtr, mul_assoc, ← pow_add, Nat.mul_add, Nat.mul_one]
  -- the slot
  obtain ⟨slot, hslot, hq, -⟩ :=
      oqSlot_sound hκ hrd hn1 (lt_trans hn (by decide)) (queries := pqQueries)
    (nLast := pqNLast) (mark := pqXi) (k := pqSlot) (fun a ha ↦ hA.atom (pqLoopA_mem_slot ha)) hnl
  have hq' : τ pqQuery = τ pqQueries * gen ^ slot := hq
  -- the leaf
  have hcl : C (pqLeafName (levelBase i)) [τ pqEqw, τ pqQuery] [τ pqLeaf] :=
    hA (.call (pqLeafName (levelBase i)) [pqEqw, pqQuery] [pqLeaf]) (by unfold pqLoopA; simp)
  rw [leafFn_eq] at hcl
  obtain ⟨-, hnode, -⟩ := hleaf i L hκ rd hrd C V hU hCle _ _ _ hcl
  -- the record's cells
  have l1 : LoadHolds rd (τ pqQuery) qWins (τ (.n pqW)) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l2 : LoadHolds rd (τ pqPrev) (pcsRec + recWins) (τ (.n pqW)) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l4 : LoadHolds rd (τ pqPrev) (pcsRec + recFold) (τ pqFold) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l5 : LoadHolds rd (τ pqPrev) (pcsRec + recLeaf) (τ pqLeaf) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  rw [← loadHolds_mul_gen_pow, ← hrecP] at l2 l4 l5
  -- the query's position and windows
  rw [hq', loadHolds_mul_gen_pow, Nat.add_comm slot] at l1
  obtain ⟨q, hq2, -, hrun⟩ := hrecs slot hslot _ l1
  rw [qwN_windows] at hrun
  exact ⟨q, hlen, hx, lt_trans hj hn, hrec, hprev, hfirst, hws, hin, hq2, hT, hnode,
      l2, hrun, l4, l5⟩

/-- **An iteration's walked path and its record**, the `j`-th, at its frame `τ`, under
`pqIter_sound`'s hypotheses: a walked path in the tree whose record lies at the `j`-th place of
`links`, with the fold of the iteration. -/
theorem pqIter_rec {pw : PathWitness} (hpw : PathBodySound pw) (hleaf : LeafSound) (hκ : κ ≤ 32)
    (hrd : rd = L.read) {C : CallRel} {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V)
    (hCle : CallRel.Le C (coreProgram.Rel rd)) {i w cd n : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    (hcd : 2 ≤ cd) (hcd8 : cd ≤ 8) (hn1 : 1 ≤ n) (hn : n < 512) {τ : Val}
    (hA : BlockOkC C rd τ (pqLoopA (levelBase i) w)) (hnl : τ pqNLast = gen ^ (n - 1))
    (hrecs : QueryRecsOk rd (τ pqQueries) n (qw * w + cd) cd) (hT : SplitTabs rd (τ pqTabs)) {j : ℕ}
    (hx : τ pqXi = gen ^ j) (hj : j < n) (hfirst : LoadHolds rd (τ pqLinks) recWins 0)
    {ws : List Walked} {folds : List E} (hlen : ws.length = j)
    (hws : WalkRecs rd w cd (τ pqLinks) ws folds)
    (hin : ∀ p ∈ ws, p.leafIndex < 2 ^ (qw * w + cd)) :
    ∃ p : Walked, p.leafIndex < 2 ^ (qw * w + cd) ∧
      PathRecOf rd w cd (pathRecPtr (τ pqLinks) j) p (τ pqFold) := by
  obtain ⟨-, hlt, -, hat, -⟩ :=
      pqIter_sound hpw hleaf hκ hrd hU hCle hw1 hw4 hcd hcd8 hn1 hn hA hnl hrecs hT hx
    hj hfirst hlen hws hin
  exact ⟨_, hlt, hat.2.1⟩

/-- A path before the `j`-th: `0 < j`. -/
theorem pos_of_walkedBefore {ws : List Walked} {p : Walked} :
    ∀ {j : ℕ}, walkedBefore ws j = some p → 0 < j
  | 0, h => by cases h
  | j + 1, _ => Nat.succ_pos j

/-- **A tie other than the first's has a path before**: its check names one. -/
theorem tieOk_pos {cap : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop} {depth : ℕ} {ws : List Walked}
    {j : ℕ} {p : Walked} {c : ℕ} (h0 : 0 < c) (ht : p.TieOk cap flag depth ws j (Tie.ofCode c)) :
    0 < j := by
  match c, h0, ht with
  | 0, h0, _ => exact absurd h0 (lt_irrefl 0)
  | 1, _, ht =>
    obtain ⟨⟨_, hp, -⟩, -⟩ := ht
    exact pos_of_walkedBefore hp
  | 2, _, ht =>
    obtain ⟨_, hp, -⟩ := ht
    exact pos_of_walkedBefore hp
  | _ + 3, _, ht =>
    obtain ⟨-, _, _, hp, -⟩ := ht
    exact pos_of_walkedBefore hp

/-- **An iteration's tie**, the `j`-th, at its frame `τ`, under `pqIter_sound`'s hypotheses: its
dispatch enters the arm `c < 3 + QW · w` of the hinted tie, and under an arm other than the first's
there is a path before. -/
theorem pqIter_tie {pw : PathWitness} (hpw : PathBodySound pw) (hleaf : LeafSound) (hκ : κ ≤ 32)
    (hrd : rd = L.read) {C : CallRel} {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V)
    (hCle : CallRel.Le C (coreProgram.Rel rd)) {i w cd n : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    (hcd : 2 ≤ cd) (hcd8 : cd ≤ 8) (hn1 : 1 ≤ n) (hn : n < 512) {τ : Val}
    (hA : BlockOkC C rd τ (pqLoopA (levelBase i) w)) (hnl : τ pqNLast = gen ^ (n - 1))
    (hrecs : QueryRecsOk rd (τ pqQueries) n (qw * w + cd) cd) (hT : SplitTabs rd (τ pqTabs)) {j : ℕ}
    (hx : τ pqXi = gen ^ j) (hj : j < n) (hfirst : LoadHolds rd (τ pqLinks) recWins 0)
    {ws : List Walked} {folds : List E} (hlen : ws.length = j)
    (hws : WalkRecs rd w cd (τ pqLinks) ws folds)
    (hin : ∀ p ∈ ws, p.leafIndex < 2 ^ (qw * w + cd)) :
    ∃ c < 3 + 6 * w, τ pqTie = ofK (addressOfIndex c) ∧ (0 < c → 0 < j) := by
  obtain ⟨q, hP⟩ := pqIter_pre hleaf hκ hrd hU hCle hn1 hn hA hnl hrecs hT hx hj hfirst hlen hws hin
  -- the tie's specialisation of `pcs_path`, at its frame
  obtain ⟨c, hc, hxc, hcall⟩ := hA.dispatch (x := pqTie) (fs := pqPathNames w) (args := pqPathArgs)
    (rets := [pqTied]) (by unfold pqLoopA; simp)
  have hc' : c < 3 + 6 * w := by
    rw [pqPathNames, List.length_map, List.length_range, qw_eq] at hc
    exact hc
  have hname : (pqPathNames w)[c]'hc = pcsPathName c w := by
    simp only [pqPathNames, List.getElem_map, List.getElem_range]
  rw [hname] at hcall
  simp only [pqPathArgs, List.map_cons, List.map_nil] at hcall
  obtain ⟨fp, hfp, hpp, hbp⟩ := pcsPath_shape hw1 hw4 hc'
  obtain ⟨fn, hfn, hpar, hbody⟩ := hU _ _ _ hcall
  rw [hfp] at hfn
  cases hfn
  rw [hbp] at hbody
  rw [hpp] at hpar
  simp only [ppParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, p1, p2, p3, p4, p5, -, -⟩ := hpar
  -- its walked path's tie is the arm's, and its check names a path before
  obtain ⟨-, hPa⟩ := hpw c w cd hw1 hw4 hc' hcd hcd8 L hκ rd hrd C V hU hCle _ _ hbody
  obtain ⟨-, -, htie, hat⟩ := hPa j ws folds q _ _ _ (by rw [p0, p1, p2, p3, p4, p5]; exact hP)
  refine ⟨c, hc', hxc, fun h0 ↦ ?_⟩
  have ht := hat.1.tie
  rw [htie] at ht
  exact tieOk_pos h0 ht

/-- A level's base is its level's. -/
theorem levelBase_one_sub {base : ℕ} (hb : base ≤ 1) : levelBase (1 - base) = base := by
  unfold levelBase
  split <;> omega

/-- **The records of the paths walked so far, with one more**: the next path's record at the next
place of `links`, its fold after the folds read so far. -/
theorem walkRecs_snoc {w cd : ℕ} {links : E} {ws : List Walked} {folds : List E} {p : Walked}
    {fold : E} (hws : WalkRecs rd w cd links ws folds)
    (hp : PathRecOf rd w cd (pathRecPtr links ws.length) p fold) :
    WalkRecs rd w cd links (ws ++ [p])
    ((List.range ws.length).map (fun k ↦ folds.getD k 0) ++ [fold]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k ws.length with h | h
  · have e : ((List.range ws.length).map (fun k ↦ folds.getD k 0) ++ [fold]).getD k 0 =
      folds.getD k 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
    rw [e, List.getElem_append_left h]
    exact hws k h
  · obtain rfl : k = ws.length := by omega
    have e :
        ((List.range ws.length).map (fun k ↦ folds.getD k 0) ++ [fold]).getD ws.length 0 =
          fold := by
      simp [List.getD_eq_getElem?_getD]
    have e2 : (ws ++ [p])[ws.length]'(by simp) = p := by simp
    rw [e, e2]
    exact hp

end

end LeanVM.Guest.B1.Pcs
