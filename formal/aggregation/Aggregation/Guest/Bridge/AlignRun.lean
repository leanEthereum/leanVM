/-
  Aggregation.Guest.Bridge.AlignRun

  Zippers that are their cursors' (`ZOk`), and the states of the pairing's pass: its hints a suffix of the advice's, a state its name rebuilt.
-/

module

public import Aggregation.Guest.Bridge.AlignDefs

/-!
# Zippers and the pass's states

`ZOk body z`: the zipper is its cursor's, `zipOf body` of its key, kept past the head (`ZOk.next`) and into a sub-block (`ZOk.enter`); two zippers so with one cursor are one (`ZOk.eq_of_key`). The pairing's steps keep it (`CoreMode/PairRun.lean`), so each state of its pass has it (`StOk`), and a state is its name rebuilt (`stOfK_keyOfSt`), by which the pairing's windows compose (`CoreMode/PairSlice.lean`).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (natSeq natSeq_eq)

public section

/-! ## Zippers -/

/-- The cursors of a zipper's enclosing levels. -/
abbrev upKeys (up : List (ℕ × ℕ × List Stmt)) : List (ℕ × ℕ) := up.map fun e ↦ (e.1, e.2.1)

/-- **The zipper is its cursor's.** -/
def ZOk (body : List Stmt) (z : Zip) : Prop := z = zipOf body (upKeys z.up) z.k

theorem zOk_iff {body : List Stmt} {z : Zip} :
    ZOk body z ↔ z.up = zUp body (upKeys z.up) ∧ z.cur = (blockAt body (upKeys z.up)).drop z.k := by
  obtain ⟨up, k, cur⟩ := z
  simp only [ZOk, zipOf, Zip.mk.injEq, true_and]

theorem zOk_init (body : List Stmt) : ZOk body (Zip.init body) := by
  simp [ZOk, Zip.init, zipOf, zUp, blockAt]

theorem zOk_zipOf (body : List Stmt) (up : List (ℕ × ℕ)) (k : ℕ) : ZOk body (zipOf body up k) := by
  have h : upKeys (zUp body up) = up := by
    induction up with
    | nil => rfl
    | cons a up ih => obtain ⟨k', c⟩ := a; simp [zUp, ih]
  simp [ZOk, zipOf, h]

theorem Zip.next_eq (z : Zip) (ss : List Stmt) : z.next ss = ⟨z.up, z.k + 1, ss⟩ := by
  simp [Zip.next, natSeq_eq]

theorem ZOk.next {body : List Stmt} {z : Zip} (h : ZOk body z) {s : Stmt} {ss : List Stmt}
    (hc : z.cur = s :: ss) : ZOk body (z.next ss) := by
  rw [zOk_iff] at h ⊢
  rw [Zip.next_eq]
  refine ⟨h.1, ?_⟩
  simp only
  rw [← List.drop_drop, ← h.2, hc]
  rfl

theorem ZOk.enter {body : List Stmt} {z : Zip} (h : ZOk body z) {s : Stmt} {ss : List Stmt}
    (hc : z.cur = s :: ss) (c : ℕ) : ZOk body (z.enter s ss c) := by
  rw [zOk_iff] at h ⊢
  have hd : (blockAt body (upKeys z.up)).drop z.k = s :: ss := h.2 ▸ hc
  have hg : (blockAt body (upKeys z.up)).getD z.k default = s := by
    rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hd]; rfl
  have hs : (blockAt body (upKeys z.up)).drop (z.k + 1) = ss := by
    rw [← List.drop_drop, hd]; rfl
  simp only [Zip.enter, List.map_cons, zUp, blockAt, hg, hs, List.drop_zero, and_true]
  exact congrArg _ h.1

/-- **One cursor, one zipper.** -/
theorem ZOk.eq_of_key {body : List Stmt} {a b : Zip} (ha : ZOk body a) (hb : ZOk body b)
    (h : a.key = b.key) : a = b := by
  simp only [Zip.key, Prod.mk.injEq] at h
  calc a = zipOf body (upKeys a.up) a.k := ha
    _ = zipOf body (upKeys b.up) b.k := by simp only [upKeys]; rw [h.1, h.2]
    _ = b := hb.symm

theorem upEq_iff : ∀ {a b : List (ℕ × ℕ × List Stmt)}, Zip.upEq a b = true ↔ upKeys a = upKeys b
  | [], [] => by simp [Zip.upEq]
  | [], _ :: _ => by simp [Zip.upEq]
  | _ :: _, [] => by simp [Zip.upEq]
  | x :: a, y :: b => by
    simp only [Zip.upEq, Bool.and_eq_true, Nat.beq_eq, upEq_iff, List.map_cons, List.cons.injEq,
      Prod.mk.injEq]

theorem keyEq_iff {a b : Zip} : Zip.keyEq a b = true ↔ a.key = b.key := by
  simp [Zip.keyEq, Zip.key, upEq_iff, and_comm]

/-! ## The steps -/

/-- What a step hands on keeps the zippers their cursors'. -/
@[expose] def OutOk (body : List Stmt) (r : Option Zip × List (ℕ × Zip)) : Prop :=
  (∀ c ∈ r.1, ZOk body c) ∧ ∀ p ∈ r.2, ZOk body p.2

/-! ## The pass's states -/

/-- **A state of the pass from the advice's hints `hs`**: its hints a suffix of them, its zippers
their cursors'. -/
structure StOk (body : List Stmt) (hs : List (ℕ × List Prover.Exec.Hint)) (st : St) : Prop where
  hs : ∃ n, st.hs = hs.drop n
  cur : ∀ z ∈ st.cur, ZOk body z
  pend : ∀ p ∈ st.pend, ZOk body p.2
  tabs : ∀ t ∈ st.tabs, ZOk body t.2.1

theorem mergeP_mem_iff : ∀ (as l : List (ℕ × Zip)) {p : ℕ × Zip}, p ∈ mergeP as l ↔ p ∈ as ∨ p ∈ l
  | [], _, _ => by simp [mergeP]
  | a :: as, l, p => by
    induction l with
    | nil => simp [mergeP]
    | cons b l ih =>
      change p ∈ (bif Nat.blt b.1 a.1 then b :: mergeP (a :: as) l else a :: mergeP as (b :: l)) ↔ _
      cases Nat.blt b.1 a.1
      · simp only [Bool.cond_false, List.mem_cons, mergeP_mem_iff as (b :: l)]
        tauto
      · simp only [Bool.cond_true, List.mem_cons, ih]
        tauto

theorem mergeP_mem (as l : List (ℕ × Zip)) {p : ℕ × Zip} (h : p ∈ mergeP as l) : p ∈ as ∨ p ∈ l :=
  (mergeP_mem_iff as l).mp h

theorem spanP_mem (i : ℕ) : ∀ (l : List (ℕ × Zip)) {p : ℕ × Zip},
    (p ∈ (spanP i l).1 → p ∈ l) ∧ (p ∈ (spanP i l).2 → p ∈ l)
  | [], _ => by simp [spanP]
  | a :: l, p => by
    change (p ∈ (bif Nat.beq a.1 i then (match spanP i l with | (h, t) => (a :: h, t)) else ([], a :: l)).1 → _) ∧
      (p ∈ (bif Nat.beq a.1 i then (match spanP i l with | (h, t) => (a :: h, t)) else ([], a :: l)).2 → _)
    have ih := spanP_mem i l (p := p)
    cases hb : Nat.beq a.1 i <;> simp only [Bool.cond_true, Bool.cond_false]
    · simp
    · generalize spanP i l = S at ih ⊢
      obtain ⟨h, t⟩ := S
      simp only [List.mem_cons] at ih ⊢
      exact ⟨fun h' ↦ h'.elim Or.inl fun h' ↦ Or.inr (ih.1 h'), fun h' ↦ Or.inr (ih.2 h')⟩

theorem hintsAt_suffix (pc : ℕ) (hs : List (ℕ × List Prover.Exec.Hint)) {n : ℕ} {l : List (ℕ × List Prover.Exec.Hint)}
    (h : l = hs.drop n) : ∃ m, (hintsAt pc l).2 = hs.drop m := by
  subst h
  cases hd : hs.drop n with
  | nil => exact ⟨n, by simp [hintsAt, hd]⟩
  | cons a t =>
    obtain ⟨p, q⟩ := a
    change ∃ m, (bif Nat.beq p pc then (q, t) else ([], (p, q) :: t)).2 = hs.drop m
    cases Nat.beq p pc
    · exact ⟨n, by simp [hd]⟩
    · refine ⟨n + 1, ?_⟩
      simp only [Bool.cond_true]
      rw [← List.drop_drop, hd]; rfl

theorem tabReg_ok {body : List Stmt} (X : AlignCtx) (i : ℕ) (ins : OffsetInstruction) {z : Zip} (hz : ZOk body z)
    (tg : List (ℕ × Zip)) {tabs : List (ℕ × Zip × ℕ)} (ht : ∀ t ∈ tabs, ZOk body t.2.1) :
    ∀ t ∈ tabReg X i ins z tg tabs, ZOk body t.2.1 := by
  simp only [tabReg, Bool.cond_eq_ite]
  split
  · split
    · exact ht
    split
    · intro t ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact hz
      · exact ht t ht'
    · exact ht
  · exact ht

/-! ## Windows -/

theorem lenTR_eq {α : Type} : ∀ (l : List α) (n : ℕ), lenTR l n = l.length + n
  | [], n => by simp [lenTR]
  | _ :: l, n => by simp only [lenTR, natSeq_eq, lenTR_eq l, List.length_cons]; omega

theorem zipOf_key {body : List Stmt} {z : Zip} (h : ZOk body z) : zipOf body z.key.1 z.key.2 = z := h.symm

/-- **A state is its name rebuilt**, with its hints. -/
theorem dropC_eq {α : Type} (l : List α) : ∀ n, dropC l n = l.drop n
  | 0 => rfl
  | n + 1 => by
    show List.rec (motive := fun _ ↦ List α) [] (fun _ t _ ↦ t) (dropC l n) = _
    rw [dropC_eq l n, ← List.tail_drop]
    cases l.drop n <;> rfl

theorem getR_eq {α : Type} (l : List α) (n : ℕ) (d : α) : getR l n d = l.getD n d := by
  show List.rec (motive := fun _ ↦ α) d (fun a _ _ ↦ a) (dropC l n) = _
  rw [dropC_eq, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases l.drop n <;> rfl

theorem blockAtR_eq (body : List Stmt) : ∀ up, blockAtR body up = blockAt body up
  | [] => rfl
  | (k, c) :: up => by
    show (match (blockAtR body up).getD k default with
      | .ite _ z n => bif Nat.beq c 0 then z else n
      | .match_ _ arms => getR arms c []
      | _ => []) = _
    rw [blockAtR_eq body up, blockAt]
    generalize (blockAt body up).getD k default = s
    cases s <;> simp [subBlock, getR_eq]

theorem zipOfR_eq (body : List Stmt) (up : List (ℕ × ℕ)) (k : ℕ) : zipOfR body up k = zipOf body up k := by
  have hz : ∀ up, (List.rec (motive := fun _ ↦ List (ℕ × ℕ × List Stmt)) [] (fun e up r ↦ (e.1, e.2,
      (blockAtR body up).drop (Nat.succ e.1)) :: r) up : List (ℕ × ℕ × List Stmt)) = zUp body up := by
    intro up
    induction up with
    | nil => rfl
    | cons e up ih =>
      obtain ⟨k', c⟩ := e
      show (k', c, (blockAtR body up).drop (Nat.succ k')) :: _ = _
      rw [ih, blockAtR_eq, zUp]
  rw [zipOfR, zipOf, hz, blockAtR_eq]

theorem stOfK_keyOfSt {body : List Stmt} {hs : List (ℕ × List Prover.Exec.Hint)} {st : St}
    (h : StOk body hs st) : stOfK body st.hs (keyOfSt st) = st := by
  obtain ⟨i, shs, cur, pend, tabs⟩ := st
  obtain ⟨-, hcur, hpend, htabs⟩ := h
  simp only at hcur hpend htabs
  simp only [stOfK, keyOfSt, zipOfR_eq, St.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · cases cur with
    | none => rfl
    | some z => simp only [Option.map_some, Option.some.injEq]; exact zipOf_key (hcur z rfl)
  · rw [List.map_map]
    conv_rhs => rw [← List.map_id pend]
    exact List.map_congr_left fun p hp ↦ by simp only [Function.comp_apply, id]; rw [zipOf_key (hpend p hp)]
  · rw [List.map_map]
    conv_rhs => rw [← List.map_id tabs]
    exact List.map_congr_left fun t ht ↦ by simp only [Function.comp_apply, id]; rw [zipOf_key (htabs t ht)]

theorem AlignCtx.seq_eq {β : Type} (X : AlignCtx) (k : AlignCtx → β) : X.seq k = k X := by
  obtain ⟨loc, locOk, extra, entry, main, stat, sites, arms, pows, jt, ents, halt, len, fuel⟩ := X
  simp only [AlignCtx.seq, Exec.Trie.seq_eq, natSeq_eq]

end

end LeanVM.Guest.Bridge
