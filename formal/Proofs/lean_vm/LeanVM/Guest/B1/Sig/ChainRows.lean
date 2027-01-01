/-
  LeanVM.Guest.B1.Sig.ChainRows

  Either scheme's chain, from its rows: each word it writes is a step further of the walk from its
  hinted start.
-/

module

public import LeanVM.Guest.B1.Sig.ThRow
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# A chain's rows

`wotsChain_iff`: chain `i`'s rows from a digit `d` below the top hold exactly when its start holds a
value, the words between the steps hold the walk's values (`kWalk`), and the key's stream holds the
walk's end, cut where the stream cuts value `i`. Soundness reads one direction at any digit (`wotsChain_sound`), the
honest words satisfy the other (`wotsChain_complete`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value.Keccak

@[expose] public section

variable {X : Type} {rd : Reader} {ρ : X → E}

theorem length_kWalk {pre : ℕ → List UInt8} {x : List UInt8} (hx : x.length = 20) :
    ∀ n j : ℕ, (kWalk pre j n x).length = 20
  | 0, _ => hx
  | n + 1, j => length_kWalk (length_kstep _ _) n (j + 1)

theorem length_streamCells {α : Type} (st : ℕ → α) (i : ℕ) :
    (streamCells st i).length = if streamCut i = 0 then 1 else 2 := by
  unfold streamCells
  split <;> rfl

theorem streamCells_map {α β : Type} (f : α → β) (st : ℕ → α) (i : ℕ) :
    (streamCells st i).map f = streamCells (fun k ↦ f (st k)) i := by
  unfold streamCells
  split <;> rfl

/-- **A chain, from its rows**: from a digit `d < steps`, over the prefixes `pre j` of its steps. -/
theorem wotsChain_iff {c0 tc : Tm X} {val st : ℕ → Tm X} {i d steps : ℕ} (hd : d < steps)
    {pre : ℕ → List UInt8}
    (hH : ∀ j < steps, ThHolds (c0.eval ρ) (tc.eval ρ) (wordN (adrsW i j)))
    (hpre : ∀ j < steps, thPre (c0.eval ρ) (tc.eval ρ) (wordN (adrsW i j)) = pre j) :
    Cmd.SatList rd ρ (wotsChain c0 tc val st i d steps) ↔
      WordHolds 20 ((val 0).eval ρ) ∧
      (∀ k, 0 < k → k < steps - d →
        (val k).eval ρ = valueWord (kWalk pre d k (wordValue ((val 0).eval ρ)))) ∧
      (streamCells st i).map (Tm.eval ρ) =
        cutWords (streamCut i) (kWalk pre d (steps - d) (wordValue ((val 0).eval ρ))) := by
  obtain ⟨n, rfl⟩ : ∃ n, steps = d + n + 1 := ⟨steps - d - 1, by omega⟩
  have hn : d + n + 1 - d = n + 1 := by omega
  rw [hn]
  set v0 := wordValue ((val 0).eval ρ) with hv0
  have hlen : ∀ k, (kWalk pre d k v0).length = 20 := fun k ↦ length_kWalk (length_wordValue _) k d
  -- step `d + k`'s row, below the top and at it
  have mid : ∀ k < n, (thValue c0 tc (cn (adrsW i (d + k))) (val k) [val (k + 1)] 0).Sat rd ρ ↔
      WordHolds 20 ((val k).eval ρ) ∧
        (val (k + 1)).eval ρ = valueWord (kstep (pre (d + k)) (wordValue ((val k).eval ρ))) := by
    intro k hk
    have hj : d + k < d + n + 1 := by omega
    rw [thValue_iff (.inl rfl) rfl, show (cn _ : Tm X).eval ρ = wordN _ from rfl, and_iff_right (hH _ hj), hpre _ hj]
    simp only [List.map_cons, List.map_nil, cutWords, ↓reduceIte, List.cons.injEq, and_true]
  have top : (thValue c0 tc (cn (adrsW i (d + n))) (val n) (streamCells st i) (streamCut i)).Sat rd ρ ↔
      WordHolds 20 ((val n).eval ρ) ∧ (streamCells st i).map (Tm.eval ρ) =
        cutWords (streamCut i) (kstep (pre (d + n)) (wordValue ((val n).eval ρ))) := by
    have hj : d + n < d + n + 1 := by omega
    rw [thValue_iff (streamCut_eq i) (length_streamCells st i), show (cn _ : Tm X).eval ρ = wordN _ from rfl,
      and_iff_right (hH _ hj), hpre _ hj]
  have rows : Cmd.SatList rd ρ (wotsChain c0 tc val st i d (d + n + 1)) ↔
      (∀ k < n, (thValue c0 tc (cn (adrsW i (d + k))) (val k) [val (k + 1)] 0).Sat rd ρ) ∧
        (thValue c0 tc (cn (adrsW i (d + n))) (val n) (streamCells st i) (streamCut i)).Sat rd ρ := by
    rw [wotsChain, hn, List.range'_eq_map_range, List.map_map, satList_map]
    simp only [List.mem_range, Function.comp, Nat.add_sub_cancel_left]
    constructor
    · refine fun h ↦ ⟨fun k hk ↦ ?_, by simpa using h n (by omega)⟩
      have := h k (by omega)
      rwa [ite_eq_right (by omega)] at this
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [ite_eq_right (by omega)]
        exact h1 k hk
      · rwa [ite_eq_left rfl]
  rw [rows, top]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hmid := fun k hk ↦ (mid k hk).mp (h1 k hk)
    have walk : ∀ k ≤ n, wordValue ((val k).eval ρ) = kWalk pre d k v0 ∧
        (0 < k → (val k).eval ρ = valueWord (kWalk pre d k v0)) := by
      intro k
      induction k with
      | zero => exact fun _ ↦ ⟨rfl, fun h ↦ absurd h (Nat.lt_irrefl _)⟩
      | succ k ih =>
        intro hk
        have hw := (hmid k (by omega)).2
        rw [(ih (by omega)).1, ← kWalk_succ] at hw
        exact ⟨((eq_valueWord_iff (hlen _)).mp hw).2, fun _ ↦ hw⟩
    refine ⟨?_, fun k h0 hk ↦ (walk k (by omega)).2 h0, by rw [h3, (walk n (Nat.le_refl n)).1, ← kWalk_succ]⟩
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact h2
    · exact (hmid 0 h0).1
  · rintro ⟨h0, hw, he⟩
    have hval : ∀ k ≤ n, WordHolds 20 ((val k).eval ρ) ∧ wordValue ((val k).eval ρ) = kWalk pre d k v0 := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨h0, rfl⟩
      · exact (eq_valueWord_iff (hlen _)).mp (hw k hk0 (by omega))
    refine ⟨fun k hk ↦ (mid k hk).mpr ⟨(hval k (Nat.le_of_lt hk)).1, ?_⟩, (hval n (Nat.le_refl n)).1, ?_⟩
    · rw [(hval k (Nat.le_of_lt hk)).2, ← kWalk_succ]
      exact hw _ (by omega) (by omega)
    · rw [he, (hval n (Nat.le_refl n)).2, kWalk_succ]

/-- **A chain, sound**: value `i` of the key's stream is the walk from the digit to the end, from the chain's value in
the signature, its hinted start, or, at the top digit, which has no row, the end itself. -/
theorem wotsChain_sound {c0 tc : Tm X} {val st : ℕ → Tm X} {i d steps : ℕ} (hd : d ≤ steps) {pre : ℕ → List UInt8}
    (hpre : ∀ j, ThHolds (c0.eval ρ) (tc.eval ρ) (wordN (adrsW i j)) ∧
      thPre (c0.eval ρ) (tc.eval ρ) (wordN (adrsW i j)) = pre j)
    (h : Cmd.SatList rd ρ (wotsChain c0 tc val st i d steps)) :
    streamValue (fun k ↦ (st k).eval ρ) i = kWalk pre d (steps - d)
      (if d = steps then streamValue (fun k ↦ (st k).eval ρ) i else wordValue ((val 0).eval ρ)) := by
  split_ifs with h0
  · rw [h0, Nat.sub_self]
    rfl
  · have := ((wotsChain_iff (by omega) (fun j _ ↦ (hpre j).1) fun j _ ↦ (hpre j).2).mp h).2.2
    rw [streamCells_map] at this
    conv_lhs => rw [streamValue, this, cutValue_cutWords (streamCut_le i) (length_kWalk (length_wordValue _) _ _)]

/-- **A chain, complete**: its rows hold when its words are its walk's values from `v` and the key's stream holds its
end. -/
theorem wotsChain_complete {c0 tc : Tm X} {val st : ℕ → Tm X} {i d steps : ℕ} {pre : ℕ → List UInt8}
    (hpre : ∀ j, ThHolds (c0.eval ρ) (tc.eval ρ) (wordN (adrsW i j)) ∧
      thPre (c0.eval ρ) (tc.eval ρ) (wordN (adrsW i j)) = pre j)
    {v : List UInt8} (hv : v.length = 20) (hval : ∀ k, (val k).eval ρ = valueWord (kWalk pre d k v))
    (hend : (streamCells st i).map (Tm.eval ρ) = cutWords (streamCut i) (kWalk pre d (steps - d) v)) :
    Cmd.SatList rd ρ (wotsChain c0 tc val st i d steps) := by
  by_cases hd : d < steps
  · have h0 : (val 0).eval ρ = valueWord v := hval 0
    refine (wotsChain_iff hd (fun j _ ↦ (hpre j).1) fun j _ ↦ (hpre j).2).mpr ?_
    rw [h0, wordValue_valueWord hv]
    exact ⟨wordHolds_valueWord hv, fun k _ _ ↦ hval k, hend⟩
  · rw [wotsChain, Nat.sub_eq_zero_of_le (not_lt.mp hd)]
    trivial

end
end LeanVM.Guest.B1.Sig
