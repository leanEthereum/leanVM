/-
  LeanVM.Guest.B1.LeanPcs.QueriesPre

  An iteration of `lean_pcs_queries`' loop: its walked path's record and the arm its dispatch enters.
-/

module

public import LeanVM.Guest.B1.LeanPcs.QueriesSound

/-!
# An iteration of `lean_pcs_queries`' loop, as the core route reads it

* `pqIter_rec`: the iteration's walked path is in the tree and its record lies at the `j`-th place
  of `links` (`pqIter_sound`).
* `pqIter_tie`: the arm the iteration's dispatch enters, and under an arm other than the first's a
  path before (`tieOk_pos`).
* `walkRecs_snoc`: the records of the paths walked so far, with one more.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

public section

variable {κ : ℕ} {L : MemoryImage κ} {rd : Reader}

/-- **An iteration's walked path and its record**, the `j`-th, at its frame `τ` (`PqIterAt`): a
walked path in the tree whose record lies at the `j`-th place of `links`, with the fold of the
iteration. -/
theorem pqIter_rec (hκ : κ ≤ 32) (hrd : rd = L.read) {C : CallRel} {V : FrameMap}
    (hU : UnfoldsVP coreProgram rd C V) (hCle : CallRel.Le C (coreProgram.Rel rd))
    {i w cd n : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hcd : 2 ≤ cd) (hcd8 : cd ≤ 8) {τ : Val} {j : ℕ}
    {ws : List Walked} {folds : List E} (h : PqIterAt C rd i w cd n τ j ws folds) :
    ∃ p : Walked, p.leafIndex < 2 ^ (qw * w + cd) ∧
      PathRecOf rd w cd (pathRecPtr (τ pqLinks) j) p (τ pqFold) := by
  obtain ⟨-, -, hlt, -, hat, -⟩ := pqIter_sound hκ hrd hU hCle hw1 hw4 hcd hcd8 h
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

/-- **An iteration's tie**, the `j`-th, at its frame `τ` (`PqIterAt`): its dispatch enters the arm
`c < 3 + QW · w` of the hinted tie, and under an arm other than the first's there is a path
before. -/
theorem pqIter_tie (hκ : κ ≤ 32) (hrd : rd = L.read) {C : CallRel} {V : FrameMap}
    (hU : UnfoldsVP coreProgram rd C V) (hCle : CallRel.Le C (coreProgram.Rel rd))
    {i w cd n : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hcd : 2 ≤ cd) (hcd8 : cd ≤ 8) {τ : Val} {j : ℕ}
    {ws : List Walked} {folds : List E} (h : PqIterAt C rd i w cd n τ j ws folds) :
    ∃ c < 3 + 6 * w, τ pqTie = ofK (addressOfIndex c) ∧ (0 < c → 0 < j) := by
  obtain ⟨-, c, -, -, hat, -, hc, hxc, htie⟩ := pqIter_sound hκ hrd hU hCle hw1 hw4 hcd hcd8 h
  refine ⟨c, hc, hxc, fun h0 ↦ ?_⟩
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

end LeanVM.Guest.B1.LeanPcs
