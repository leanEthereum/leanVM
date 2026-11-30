/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailOkModel

  What the success tail of `build_layout` (function 45) reads of the Model to lay out its result: the six tables'
  opcodes, paddings and flushes (`tables_facts`, by evaluation), every bus block's words bounded and its coordinates
  nonempty (`blocks_good`), the three sides nonempty when some row is announced (`blocks_pos`), and the placements
  as many as the kappas, at least one (`mapM_length`, `ksOf_pos`). The nonempty vectors are what lets a buffer
  whose capacity the code does not bound be read as live.

  ## Main definitions

  * `Good`

  ## Main results

  * `tables_facts`, `opcode_getD`, `blocks_good`, `blocks_pos`, `mapM_length`, `ksOf_pos`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.Model

namespace Rv64mc.Proof.Layout.BuildLayoutF

open Rv64mc.Model LeanVM.Protocol.Verifier

/-- **The six tables**: opcodes below `6`, paddings nonempty, every pushed and pulled tuple nonempty. -/
theorem tables_facts : ∀ t ∈ tablesRust, t.opcode < 6 ∧ 0 < t.padding.length ∧
    (∀ c ∈ t.flushes.push, 0 < c.length) ∧ ∀ c ∈ t.flushes.pull, 0 < c.length := by
  decide

/-- Table `k`'s opcode is `k`. -/
theorem opcode_getD {k : Nat} (hk : k < 6) : (tablesRust.getD k default).opcode = k := by
  interval_cases k <;> rfl

/-- Table `k` is one of the tables. -/
theorem getD_mem {k : Nat} (hk : k < 6) : tablesRust.getD k default ∈ tablesRust := by
  rw [List.getD_eq_getElem _ _ (by rw [tablesRust_length]; exact hk)]
  exact List.getElem_mem _

/-- **A block the bus can read**: its log rows at most `30`, its rows a word, its owner a table, its coordinates
    nonempty. -/
def Good (b : BusBlock) : Prop := b.logRows ≤ 30 ∧ b.rows < 2 ^ 64 ∧ b.owner < 6 ∧ 0 < b.coordinates.length

theorem busBlocks_eq (ts : List TableRust) (hs : List ℕ) (rs : List (BitVec 64)) :
    busBlocksRust ts hs rs = ((ts.zip hs).zip rs).foldl (fun acc x ↦ blkStep acc x.1.1 x.1.2 x.2) ([], [], []) :=
  rfl

theorem fold_good (l : List ((TableRust × ℕ) × BitVec 64)) (hl : ∀ x ∈ l, x.1.1 ∈ tablesRust ∧ x.1.2 ≤ 30) :
    ∀ acc : List BusBlock × List BusBlock × List BusBlock,
      (∀ b ∈ acc.1, Good b) → (∀ b ∈ acc.2.1, Good b) → (∀ b ∈ acc.2.2, Good b) →
      (∀ b ∈ (l.foldl (fun acc x ↦ blkStep acc x.1.1 x.1.2 x.2) acc).1, Good b) ∧
        (∀ b ∈ (l.foldl (fun acc x ↦ blkStep acc x.1.1 x.1.2 x.2) acc).2.1, Good b) ∧
        ∀ b ∈ (l.foldl (fun acc x ↦ blkStep acc x.1.1 x.1.2 x.2) acc).2.2, Good b := by
  induction l with
  | nil => intro acc h1 h2 h3; exact ⟨h1, h2, h3⟩
  | cons x l ih =>
    intro acc h1 h2 h3
    obtain ⟨ht, hh⟩ := hl x (List.mem_cons_self ..)
    obtain ⟨ho, -, hpu, hpl⟩ := tables_facts _ ht
    refine ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ ?_ ?_ ?_
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact h1 b hb
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        exact ⟨hh, x.2.isLt, ho, hpu c hc⟩
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact h2 b hb
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        exact ⟨hh, x.2.isLt, ho, hpl c hc⟩
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact h3 b hb
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
        exact ⟨hh, x.2.isLt, ho, by simp [blkOf]⟩

/-- **Every block of the Model's layout is `Good`**, past the guard. -/
theorem blocks_good {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} (hg : Guard len lm rows) :
    (∀ b ∈ (busBlocksRust tablesRust (hsOf rows) rows).1, Good b) ∧
      (∀ b ∈ (busBlocksRust tablesRust (hsOf rows) rows).2.1, Good b) ∧
      ∀ b ∈ (busBlocksRust tablesRust (hsOf rows) rows).2.2, Good b := by
  have hH := hsOf_le hg
  rw [busBlocks_eq]
  refine fold_good _ (fun x hx => ?_) _ (by simp) (by simp) (by simp)
  obtain ⟨h1, -⟩ := List.of_mem_zip hx
  obtain ⟨h2, h3⟩ := List.of_mem_zip h1
  exact ⟨h2, hH _ h3⟩

theorem blkFold_len (l : List ((TableRust × ℕ) × BitVec 64)) :
    ∀ acc : List BusBlock × List BusBlock × List BusBlock,
      acc.1.length ≤ (l.foldl (fun acc x ↦ blkStep acc x.1.1 x.1.2 x.2) acc).1.length ∧
        acc.2.1.length ≤ (l.foldl (fun acc x ↦ blkStep acc x.1.1 x.1.2 x.2) acc).2.1.length ∧
        acc.2.2.length ≤ (l.foldl (fun acc x ↦ blkStep acc x.1.1 x.1.2 x.2) acc).2.2.length := by
  induction l with
  | nil => intro acc; exact ⟨le_refl _, le_refl _, le_refl _⟩
  | cons x l ih =>
    intro acc
    obtain ⟨h1, h2, h3⟩ := ih (blkStep acc x.1.1 x.1.2 x.2)
    simp only [List.foldl_cons, blkStep, List.length_append] at h1 h2 h3 ⊢
    omega

/-- **With a row announced, each side has a block.** -/
theorem blocks_pos {rows : List (BitVec 64)} (hr : rows ≠ []) :
    0 < (busBlocksRust tablesRust (hsOf rows) rows).1.length ∧
      0 < (busBlocksRust tablesRust (hsOf rows) rows).2.1.length ∧
      0 < (busBlocksRust tablesRust (hsOf rows) rows).2.2.length := by
  obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hr
  obtain ⟨t, ts, ht, h1, h2, h3⟩ : ∃ t ts, tablesRust = t :: ts ∧ 0 < t.flushes.push.length ∧
      0 < t.flushes.pull.length ∧ 0 < t.countColumns.length := ⟨_, _, rfl, by decide, by decide, by decide⟩
  obtain ⟨f, fs, hf⟩ : ∃ f fs, tableLogFloorsRust = f :: fs := ⟨_, _, rfl⟩
  have hh : hsOf (r :: rs) = max (log2CeilRust r) f :: (rs.zip fs).map fun (r, f) ↦ max (log2CeilRust r) f := by
    simp [hsOf, hf]
  rw [busBlocks_eq, ht, hh, List.zip_cons_cons, List.zip_cons_cons, List.foldl_cons]
  refine ⟨lt_of_lt_of_le ?_ (blkFold_len _ _).1, lt_of_lt_of_le ?_ (blkFold_len _ _).2.1,
    lt_of_lt_of_le ?_ (blkFold_len _ _).2.2⟩ <;> simpa [blkStep]

/-- **`mapM` keeps the length.** -/
theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ps : List β}, l.mapM f = some ps → ps.length = l.length
  | [], ps, h => by simp at h; subst h; rfl
  | a :: l, ps, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        simp [mapM_length hl]

theorem fold_kappas (ts : List TableRust) (hs : List ℕ) :
    ∀ acc : List ℕ, acc.length ≤
      (ts.foldl (fun kappas t ↦ kappas ++ List.replicate t.width (hs.getD t.opcode 0)) acc).length := by
  induction ts with
  | nil => intro acc; exact le_refl _
  | cons t ts ih =>
    intro acc
    have := ih (acc ++ List.replicate t.width (hs.getD t.opcode 0))
    simp only [List.foldl_cons, List.length_append] at this ⊢
    omega

/-- **There is a kappa**, hence a placement. -/
theorem ksOf_pos (len : ℕ) (lm : BitVec 64) (rows : List (BitVec 64)) : 0 < (ksOf len lm rows).length := by
  have := fold_kappas tablesRust (hsOf rows) [lm.toNat, lm.toNat, lm.toNat, lbOf len,
    (keccakShapeOf (hsOf rows)).logSteps + (keccakShapeOf (hsOf rows)).slotBits]
  unfold ksOf columnKappasRust
  dsimp only
  simp only [List.length_cons, List.length_nil] at this
  omega

end Rv64mc.Proof.Layout.BuildLayoutF
