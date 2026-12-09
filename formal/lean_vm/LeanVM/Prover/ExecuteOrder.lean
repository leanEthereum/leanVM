module

public import Statement.Prover.Execute
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Infix
import Mathlib.Order.Basic

/-!
# The `KECCAK` table's order

`keccakOrder ks` lists the run's `KECCAK` steps chain by chain. When every step continues an
earlier one (`ChainOk.lt`), at most once (`ChainOk.uniq`), the order is a permutation of the steps
(`keccakOrder_perm`) and a continued step sits right after the step it continues
(`keccakOrder_adj`). `positionsOf` gives each step its index in the order (`positionsOf_getD`).
-/

namespace LeanVM.Prover.Exec

@[expose] public section

/-- The step that step `j` continues, if any. -/
def kPred (ks : Array KStep) (j : ℕ) : Option ℕ := (ks.toList[j]?).bind (·.continues)

/-- Each step continues an earlier step, and no two continue the same one. -/
structure ChainOk (ks : Array KStep) : Prop where
  lt : ∀ j w, kPred ks j = some w → w < j
  uniq : ∀ j j' w, kPred ks j = some w → kPred ks j' = some w → j = j'

/-- The successor table `keccakOrder` builds. -/
def kNext (ks : Array KStep) : Array (Option ℕ) :=
  ks.toList.zipIdx.foldl (fun next (p : KStep × ℕ) ↦ match p.1.continues with
    | some w => next.set! w (some p.2)
    | none => next) (Array.replicate ks.size none)

theorem keccakOrder_eq (ks : Array KStep) : keccakOrder ks =
    (ks.toList.zipIdx.filter (·.1.continues.isNone)).flatMap
      fun (p : KStep × ℕ) ↦ chainFrom (kNext ks) ks.size p.2 := rfl

theorem kPred_some {ks : Array KStep} {j w : ℕ} (h : kPred ks j = some w) : j < ks.size := by
  unfold kPred at h
  cases hj : ks.toList[j]? with
  | none => rw [hj] at h; cases h
  | some k => exact by simpa using (List.getElem?_eq_some_iff.mp hj).1

/-- The fold's step. -/
def nextStep (next : Array (Option ℕ)) (p : KStep × ℕ) : Array (Option ℕ) :=
  match p.1.continues with
  | some w => next.set! w (some p.2)
  | none => next

theorem nextStep_size (next : Array (Option ℕ)) (p : KStep × ℕ) :
    (nextStep next p).size = next.size := by
  unfold nextStep; split <;> simp

theorem nextStep_ne {next : Array (Option ℕ)} {p : KStep × ℕ} {w : ℕ}
    (h : p.1.continues ≠ some w) : (nextStep next p)[w]? = next[w]? := by
  unfold nextStep
  split
  · rename_i w' hw'
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne]
    rintro rfl; exact h hw'
  · rfl

/-- The successor table's entries, read through a fold over any list of pairs. -/
theorem foldl_next_spec (w : ℕ) : ∀ (l : List (KStep × ℕ)) (acc : Array (Option ℕ)) (j : ℕ),
    (l.foldl nextStep acc)[w]?.join = some j →
      (∃ k, (k, j) ∈ l ∧ k.continues = some w) ∨ (acc[w]?).join = some j
  | [], acc, j, h => Or.inr h
  | (k, i) :: l, acc, j, h => by
    rw [List.foldl_cons] at h
    rcases foldl_next_spec w l _ j h with ⟨k', hk', h'⟩ | h2
    · exact Or.inl ⟨k', List.mem_cons_of_mem _ hk', h'⟩
    · unfold nextStep at h2
      dsimp only at h2
      cases hc : k.continues with
      | none => rw [hc] at h2; exact Or.inr h2
      | some w' =>
        simp only [hc] at h2
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h2
        split_ifs at h2 with hw hlt
        · subst hw
          have hij : i = j := by simpa using h2
          subst hij
          exact Or.inl ⟨k, List.mem_cons_self .., hc⟩
        · simp at h2
        · exact Or.inr h2

theorem foldl_next_set (w j : ℕ) : ∀ (l : List (KStep × ℕ)) (acc : Array (Option ℕ)),
    w < acc.size → (∀ p ∈ l, p.1.continues = some w → p.2 = j) →
    ((acc[w]?).join = some j ∨ ∃ p ∈ l, p.1.continues = some w) →
    (l.foldl nextStep acc)[w]?.join = some j
  | [], acc, _, _, h => by
    rcases h with h | ⟨_, hp, _⟩
    · exact h
    · cases hp
  | p :: l, acc, hw, hu, h => by
    rw [List.foldl_cons]
    refine foldl_next_set w j l _ (by rw [nextStep_size]; exact hw)
      (fun q hq ↦ hu q (List.mem_cons_of_mem _ hq)) ?_
    by_cases hp : p.1.continues = some w
    · left
      have hj := hu p (List.mem_cons_self ..) hp
      unfold nextStep
      simp only [hp]
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hw, hj]
      rfl
    · rw [nextStep_ne hp]
      rcases h with h | ⟨q, hq, hqw⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd hqw hp
        · exact Or.inr ⟨q, hq, hqw⟩

theorem kNext_eq (ks : Array KStep) :
    kNext ks = ks.toList.zipIdx.foldl nextStep (Array.replicate ks.size none) := rfl

theorem mem_zipIdx_pred {ks : Array KStep} {k : KStep} {j : ℕ} (h : (k, j) ∈ ks.toList.zipIdx) :
    kPred ks j = k.continues := by
  have := List.mem_zipIdx_iff_getElem?.mp h
  unfold kPred; rw [this]; rfl

/-- The successor table names, at `w`, the step continuing `w`. -/
theorem kNext_iff {ks : Array KStep} (h : ChainOk ks) {w j : ℕ} :
    ((kNext ks)[w]?).join = some j ↔ kPred ks j = some w := by
  constructor
  · intro hn
    rw [kNext_eq] at hn
    rcases foldl_next_spec w _ _ j hn with ⟨k, hk, hkw⟩ | hn
    · rw [mem_zipIdx_pred hk, hkw]
    · simp only [Array.getElem?_replicate] at hn
      split_ifs at hn <;> simp at hn
  · intro hp
    have hj := kPred_some hp
    rw [kNext_eq]
    refine foldl_next_set w j _ _ (by simp; exact lt_trans (h.lt j w hp) hj) (fun q hq hqw ↦ ?_)
      (Or.inr ⟨(ks.toList[j]'(by simpa using hj), j), ?_, ?_⟩)
    · exact h.uniq _ _ w (by rw [mem_zipIdx_pred hq, hqw]) hp
    · exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem _)
    · have : kPred ks j = (ks.toList[j]'(by simpa using hj)).continues := by
        unfold kPred; rw [List.getElem?_eq_getElem (by simpa using hj)]; rfl
      rw [← this, hp]

/-! ## Chains -/

/-- A successor table whose successors increase and stay below `n`. -/
def NextInc (next : Array (Option ℕ)) (n : ℕ) : Prop :=
  ∀ x y, (next[x]?).join = some y → x < y ∧ y < n

theorem chainFrom_succ (next : Array (Option ℕ)) (f x : ℕ) :
    chainFrom next (f + 1) x = x :: match (next[x]?).join with
      | some k => chainFrom next f k
      | none => [] := rfl

theorem chainFrom_ge {next : Array (Option ℕ)} {n : ℕ} (hn : NextInc next n) :
    ∀ f x0 x, x ∈ chainFrom next f x0 → x0 ≤ x
  | 0, _, _, h => by simp [chainFrom] at h
  | f + 1, x0, x, h => by
    rw [chainFrom_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact le_rfl
    · split at h
      · rename_i y hy
        exact le_of_lt (lt_of_lt_of_le (hn x0 y hy).1 (chainFrom_ge hn f y x h))
      · cases h

theorem chainFrom_lt {next : Array (Option ℕ)} {n : ℕ} (hn : NextInc next n) :
    ∀ f x0 x, x0 < n → x ∈ chainFrom next f x0 → x < n
  | 0, _, _, _, h => by simp [chainFrom] at h
  | f + 1, x0, x, h0, h => by
    rw [chainFrom_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact h0
    · split at h
      · rename_i y hy; exact chainFrom_lt hn f y x (hn x0 y hy).2 h
      · cases h

theorem chainFrom_pairwise {next : Array (Option ℕ)} {n : ℕ} (hn : NextInc next n) :
    ∀ f x0, (chainFrom next f x0).Pairwise (· < ·)
  | 0, _ => by simp [chainFrom]
  | f + 1, x0 => by
    rw [chainFrom_succ]
    refine List.Pairwise.cons (fun x hx ↦ ?_) ?_
    · split at hx
      · rename_i y hy; exact lt_of_lt_of_le (hn x0 y hy).1 (chainFrom_ge hn f y x hx)
      · cases hx
    · split
      · exact chainFrom_pairwise hn f _
      · exact List.Pairwise.nil

/-- With enough fuel, a chain holds each element's successor right after it. -/
theorem chainFrom_adj {next : Array (Option ℕ)} {n : ℕ} (hn : NextInc next n) :
    ∀ f x0, x0 < n → n - x0 ≤ f → ∀ x y, x ∈ chainFrom next f x0 → (next[x]?).join = some y →
      [x, y] <:+: chainFrom next f x0
  | 0, x0, h0, hf, _, _, _, _ => by omega
  | f + 1, x0, h0, hf, x, y, hx, hxy => by
    rw [chainFrom_succ] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [hxy]
      obtain ⟨hlt, hy⟩ := hn x y hxy
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [chainFrom_succ]
      exact ⟨[], _, rfl⟩
    · split at hx
      · rename_i z hz
        obtain ⟨hlt, hz'⟩ := hn x0 z hz
        have h1 := chainFrom_adj hn f z hz' (by omega) x y hx hxy
        exact h1.trans (List.suffix_cons _ _).isInfix
      · cases hx

theorem chainFrom_self {next : Array (Option ℕ)} (f x0 : ℕ) : x0 ∈ chainFrom next (f + 1) x0 := by
  rw [chainFrom_succ]; exact List.mem_cons_self ..

/-! ## Roots -/

/-- The first step of step `j`'s chain. -/
def kRoot (ks : Array KStep) (j : ℕ) : ℕ :=
  match kPred ks j with
  | some w => if _hw : w < j then kRoot ks w else j
  | none => j
termination_by j

theorem kRoot_of_none {ks : Array KStep} {j : ℕ} (h : kPred ks j = none) : kRoot ks j = j := by
  rw [kRoot, h]

theorem kRoot_of_some {ks : Array KStep} (hc : ChainOk ks) {j w : ℕ} (h : kPred ks j = some w) :
    kRoot ks j = kRoot ks w := by
  rw [kRoot, h]; simp [hc.lt j w h]

theorem kRoot_pred {ks : Array KStep} (hc : ChainOk ks) (j : ℕ) : kPred ks (kRoot ks j) = none := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases hp : kPred ks j with
    | none => rw [kRoot_of_none hp, hp]
    | some w => rw [kRoot_of_some hc hp]; exact ih w (hc.lt j w hp)

theorem kNext_inc {ks : Array KStep} (hc : ChainOk ks) : NextInc (kNext ks) ks.size := by
  intro x y h
  rw [kNext_iff hc] at h
  exact ⟨hc.lt y x h, kPred_some h⟩

theorem kRoot_of_mem {ks : Array KStep} (hc : ChainOk ks) :
    ∀ f x0 x, x ∈ chainFrom (kNext ks) f x0 → kRoot ks x = kRoot ks x0
  | 0, _, _, h => by simp [chainFrom] at h
  | f + 1, x0, x, h => by
    rw [chainFrom_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · split at h
      · rename_i y hy
        rw [kRoot_of_mem hc f y x h, kRoot_of_some hc ((kNext_iff hc).mp hy)]
      · cases h

/-- Each step is in its root's chain. -/
theorem mem_chain_root {ks : Array KStep} (hc : ChainOk ks) {j : ℕ} (hj : j < ks.size) :
    j ∈ chainFrom (kNext ks) ks.size (kRoot ks j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases hp : kPred ks j with
    | none =>
      rw [kRoot_of_none hp]
      obtain ⟨f, hf⟩ : ∃ f, ks.size = f + 1 := ⟨ks.size - 1, by omega⟩
      rw [hf]; exact chainFrom_self f j
    | some w =>
      have hw := hc.lt j w hp
      have hroot : kRoot ks j = kRoot ks w := kRoot_of_some hc hp
      have hmem := ih w hw (by omega)
      have hrl : kRoot ks w < ks.size := lt_of_le_of_lt
        (chainFrom_ge (kNext_inc hc) _ _ _ hmem) (by omega)
      rw [hroot]
      exact (chainFrom_adj (kNext_inc hc) _ _ hrl (by omega) w j hmem
        ((kNext_iff hc).mpr hp)).subset (by simp)

/-! ## The order -/

theorem pairwise_zipIdx {α : Type} : ∀ (l : List α) (k : ℕ), (l.zipIdx k).Pairwise (·.2 < ·.2)
  | [], _ => List.Pairwise.nil
  | a :: l, k => by
    rw [List.zipIdx_cons]
    refine List.Pairwise.cons (fun p hp ↦ ?_) (pairwise_zipIdx l (k + 1))
    obtain ⟨x, i⟩ := p
    have := List.mem_zipIdx hp
    simp only; omega

theorem keccakOrder_mem {ks : Array KStep} (hc : ChainOk ks) {j : ℕ} :
    j ∈ keccakOrder ks ↔ j < ks.size := by
  rw [keccakOrder_eq]
  constructor
  · intro h
    obtain ⟨⟨k, x0⟩, hp, hx⟩ := List.mem_flatMap.mp h
    have hx0 := (List.mem_zipIdx (List.mem_filter.mp hp).1).2.1
    simp at hx0
    exact chainFrom_lt (kNext_inc hc) _ x0 j (by simpa using hx0) hx
  · intro hj
    refine List.mem_flatMap.mpr ⟨(ks.toList[kRoot ks j]'?_, kRoot ks j), ?_, mem_chain_root hc hj⟩
    · simpa using lt_of_le_of_lt (chainFrom_ge (kNext_inc hc) _ _ _ (mem_chain_root hc hj)) hj
    · refine List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem _), ?_⟩
      have h0 := kRoot_pred hc j
      unfold kPred at h0
      rw [List.getElem?_eq_getElem] at h0
      simp only [Option.bind_some] at h0
      simp only [Option.isNone_iff_eq_none]
      exact h0

theorem keccakOrder_nodup {ks : Array KStep} (hc : ChainOk ks) : (keccakOrder ks).Nodup := by
  rw [keccakOrder_eq]
  refine List.nodup_flatMap.mpr ⟨fun p _ ↦ (chainFrom_pairwise (kNext_inc hc) _ _).nodup, ?_⟩
  refine ((pairwise_zipIdx ks.toList 0).filter _).imp_of_mem fun {a b} ha hb hab ↦ ?_
  have head : ∀ p ∈ ks.toList.zipIdx.filter (·.1.continues.isNone), kPred ks p.2 = none := by
    intro p hp
    obtain ⟨hz, hn⟩ := List.mem_filter.mp hp
    rw [mem_zipIdx_pred hz]
    simpa using hn
  refine List.disjoint_left.mpr fun x hxa hxb ↦ ?_
  have h1 := kRoot_of_mem hc _ _ _ hxa
  have h2 := kRoot_of_mem hc _ _ _ hxb
  rw [kRoot_of_none (head a ha)] at h1
  rw [kRoot_of_none (head b hb)] at h2
  omega

/-- **The order is a permutation of the steps.** -/
theorem keccakOrder_perm {ks : Array KStep} (hc : ChainOk ks) :
    (keccakOrder ks).Perm (List.range ks.size) :=
  (List.perm_ext_iff_of_nodup (keccakOrder_nodup hc) List.nodup_range).mpr fun a ↦ by
    rw [keccakOrder_mem hc, List.mem_range]

theorem infix_flatMap {α β : Type} (f : α → List β) {a : α} :
    ∀ {l : List α}, a ∈ l → f a <:+: l.flatMap f
  | x :: l, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact (List.prefix_append _ _).isInfix
    · exact (infix_flatMap f h).trans (List.suffix_append _ _).isInfix

/-- **A continued step comes right after the step it continues.** -/
theorem keccakOrder_adj {ks : Array KStep} (hc : ChainOk ks) {j w : ℕ} (hp : kPred ks j = some w) :
    [w, j] <:+: keccakOrder ks := by
  have hj := kPred_some hp
  have hw : w < ks.size := lt_trans (hc.lt j w hp) hj
  have hmem := mem_chain_root hc hw
  have hrl : kRoot ks w < ks.size :=
    lt_of_le_of_lt (chainFrom_ge (kNext_inc hc) _ _ _ hmem) hw
  have hadj := chainFrom_adj (kNext_inc hc) _ _ hrl (by omega) w j hmem ((kNext_iff hc).mpr hp)
  refine hadj.trans ?_
  rw [keccakOrder_eq]
  refine infix_flatMap (fun p : KStep × ℕ ↦ chainFrom (kNext ks) ks.size p.2)
    (a := (ks.toList[kRoot ks w]'(by simpa using hrl), kRoot ks w)) ?_
  refine List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem _), ?_⟩
  have h0 := kRoot_pred hc w
  unfold kPred at h0
  rw [List.getElem?_eq_getElem] at h0
  simp only [Option.bind_some] at h0
  simp only [Option.isNone_iff_eq_none]
  exact h0

/-! ## Positions -/

theorem foldl_set_notMem {x : ℕ} : ∀ (l : List ℕ) (k : ℕ) (acc : Array ℕ), x ∉ l →
    ((l.zipIdx k).foldl (fun a (p : ℕ × ℕ) ↦ a.set! p.1 p.2) acc)[x]? = acc[x]?
  | [], _, _, _ => rfl
  | y :: l, k, acc, hx => by
    rw [List.zipIdx_cons, List.foldl_cons,
      foldl_set_notMem l (k + 1) _ (fun h ↦ hx (List.mem_cons_of_mem _ h))]
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne]
    rintro rfl; exact hx (List.mem_cons_self ..)

theorem foldl_set_at {n : ℕ} : ∀ (l : List ℕ) (k : ℕ) (acc : Array ℕ) (i x : ℕ), acc.size = n →
    l.Nodup → (∀ y ∈ l, y < n) → l[i]? = some x →
    ((l.zipIdx k).foldl (fun a (p : ℕ × ℕ) ↦ a.set! p.1 p.2) acc)[x]? = some (k + i)
  | [], _, _, _, _, _, _, _, h => by simp at h
  | y :: l, k, acc, i, x, hs, hnd, hl, h => by
    rw [List.zipIdx_cons, List.foldl_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [foldl_set_notMem l (k + 1) _ (List.nodup_cons.mp hnd).1, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt (by rw [hs]; exact hl y (List.mem_cons_self ..))]
      rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      rw [foldl_set_at l (k + 1) _ i x (by simp [hs]) (List.nodup_cons.mp hnd).2
        (fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)) h]
      congr 1; omega

/-- **Each step's position is its index in the order.** -/
theorem positionsOf_getD {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hl : ∀ y ∈ l, y < n) {i x : ℕ}
    (h : l[i]? = some x) : (positionsOf n l).getD x 0 = i := by
  have := foldl_set_at (n := n) l 0 (Array.replicate n 0) i x (by simp) hnd hl h
  rw [Array.getD_eq_getD_getElem?]
  unfold positionsOf
  rw [this]; simp

/-- In a list without duplicates holding `[a, b]`, the positions of `a` and `b` follow. -/
theorem infix_getElem? {l : List ℕ} {a b : ℕ} (h : [a, b] <:+: l) :
    ∃ i, l[i]? = some a ∧ l[i + 1]? = some b := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s.length, ?_, ?_⟩
  · simp
  · rw [List.append_assoc, List.getElem?_append_right (by omega)]
    simp

end

end LeanVM.Prover.Exec
