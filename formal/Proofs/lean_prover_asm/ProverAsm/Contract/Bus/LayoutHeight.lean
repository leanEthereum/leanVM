module

public import ProverAsm.Contract.Bus.LayoutDrop
import ProverAsm.Heavy

/-!
# The coordinates of `layout_of`'s layout have height at most `2`

`drop_glue::<Vec<Coord>>` calls itself once for each level of `Coord::Sum`, so the stack of the layout's drop depends on
the height of the coordinates. `layoutHeight_layoutOf`: for every size, a coordinate of the layout is no sum, or the sum
of terms (`coordOf`), so `2` levels are enough. (A term of degree `3` or more, which no flush has, is `Sum([])` in the
model: without it the bound is `1`.)
-/

namespace ProverAsm.Contract.Bus.LayoutDrop

open ProverAsm.Model.Layout LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier

public section

theorem coordsHeight_le {n : Nat} : ∀ {cs : List Coord}, (∀ c ∈ cs, coordHeight c ≤ n) → coordsHeight cs ≤ n
  | [], _ => by unfold coordsHeight; exact Nat.zero_le _
  | c :: cs, h => by
    unfold coordsHeight
    exact Nat.max_le.mpr ⟨h c List.mem_cons_self, coordsHeight_le fun d hd ↦ h d (List.mem_cons_of_mem _ hd)⟩

theorem blocksHeight_le {n : Nat} : ∀ {bs : List Block}, (∀ b ∈ bs, ∀ c ∈ b.coords, coordHeight c ≤ n) →
    blocksHeight bs ≤ n
  | [], _ => by unfold blocksHeight; exact Nat.zero_le _
  | b :: bs, h => by
    unfold blocksHeight
    exact Nat.max_le.mpr ⟨coordsHeight_le (h b List.mem_cons_self),
      blocksHeight_le fun d hd ↦ h d (List.mem_cons_of_mem _ hd)⟩

theorem coordHeight_coordTerm (t : List Nat × E) : coordHeight (coordTerm t) ≤ 1 := by
  unfold coordTerm
  split
  · simp [coordHeight]
  · dsimp only
    split <;> simp [coordHeight]
  · simp [coordHeight]
  · simp [coordHeight, coordsHeight]

/-- A form's coordinate is a term, or a sum of terms. -/
theorem coordHeight_coordOf (f : Form) : coordHeight (coordOf f) ≤ 2 := by
  have h : ∀ c ∈ (f.terms.filter fun t ↦ t.2 != 0).map coordTerm, coordHeight c ≤ 1 := fun c hc ↦ by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    exact coordHeight_coordTerm t
  unfold coordOf
  split
  · next heq => exact (h _ (by rw [heq]; exact List.mem_singleton_self _)).trans (by decide)
  · unfold coordHeight
    exact Nat.succ_le_succ (coordsHeight_le h)

mutual

theorem coordHeight_offset (base : Nat) : ∀ c : Coord, coordHeight (offsetCoord base c) = coordHeight c
  | .sum cs => by
    unfold offsetCoord coordHeight
    rw [coordsHeight_offset base cs]
  | .const _ => by simp [offsetCoord]
  | .col _ => by simp [offsetCoord, coordHeight]
  | .scaled _ _ => by simp [offsetCoord, coordHeight]
  | .prod _ _ _ => by simp [offsetCoord, coordHeight]
  | .index => by simp [offsetCoord]
  | .pub _ => by simp [offsetCoord]

theorem coordsHeight_offset (base : Nat) : ∀ cs : List Coord,
    coordsHeight (cs.map fun c ↦ offsetCoord base c) = coordsHeight cs
  | [] => rfl
  | c :: cs => by
    rw [List.map_cons]
    unfold coordsHeight
    rw [coordHeight_offset base c, coordsHeight_offset base cs]

end

/-- The blocks `bs` have coordinates of height at most `2`. -/
def Low (bs : List Block) : Prop := ∀ b ∈ bs, ∀ c ∈ b.coords, coordHeight c ≤ 2

theorem Low.append {bs bs' : List Block} (h : Low bs) (h' : Low bs') : Low (bs ++ bs') := fun b hb ↦
  (List.mem_append.mp hb).elim (h b) (h' b)

theorem bytecodeBlock_low (logB : Nat) {count : Coord} (h : coordHeight count ≤ 2) : Low [bytecodeBlock logB count] :=
    by
  intro b hb c hc
  obtain rfl := List.mem_singleton.mp hb
  simp only [bytecodeBlock, Block.full, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hc
  rcases hc with (rfl | rfl | rfl) | ⟨s, -, rfl⟩
  · simp [coordHeight]
  · simp [coordHeight]
  · exact h
  · simp [coordHeight]

theorem frameworkPush_low (logB logM : Nat) : Low (frameworkPush logB logM) := by
  refine Low.append (bs := [_, _]) (fun b hb c hc ↦ ?_) (bytecodeBlock_low logB (by simp [coordHeight]))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> simp only [Block.full, List.mem_cons, List.not_mem_nil, or_false] at hc
  · rcases hc with rfl | rfl | rfl <;> simp [coordHeight]
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [coordHeight]

theorem frameworkPull_low (logB logM : Nat) : Low (frameworkPull logB logM) := by
  refine Low.append (bs := [_, _]) (fun b hb c hc ↦ ?_) (bytecodeBlock_low logB (by simp [coordHeight]))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> simp only [Block.full, List.mem_cons, List.not_mem_nil, or_false] at hc
  · rcases hc with rfl | rfl | rfl <;> simp [coordHeight]
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [coordHeight]

theorem flushesRs_low : ∀ x ∈ flushesRs, ∀ cs ∈ x.1 ++ x.2, ∀ c ∈ cs, coordHeight c ≤ 2 := by
  intro x hx cs hcs c hc
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hcs with h | h <;> obtain ⟨fs, -, rfl⟩ := List.mem_map.mp h <;>
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hc <;> exact coordHeight_coordOf _

/-- **The layout of every size has coordinates of height at most `2`.** -/
theorem layoutHeight_layoutOf (logB logM : Nat) (rows : Vector Nat 6) : layoutHeight (layoutOf logB logM rows) ≤ 2 := by
  have h : Low (layoutOf logB logM rows).push ∧ Low (layoutOf logB logM rows).pull ∧
      Low (layoutOf logB logM rows).count := by
    unfold layoutOf
    dsimp only
    refine List.foldlRecOn (motive := fun acc : List Block × List Block × List Block ↦
      Low acc.1 ∧ Low acc.2.1 ∧ Low acc.2.2) _ _
      ⟨frameworkPush_low logB logM, frameworkPull_low logB logM, fun _ hb ↦ by cases hb⟩ fun acc h x hx ↦ ?_
    have hf := flushesRs_low _ (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hx)).2
    refine ⟨h.1.append fun b hb c hc ↦ ?_, h.2.1.append fun b hb c hc ↦ ?_, h.2.2.append fun b hb c hc ↦ ?_⟩
    · obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      rw [coordHeight_offset]
      exact hf cs (List.mem_append_left _ hcs) c' hc'
    · obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      rw [coordHeight_offset]
      exact hf cs (List.mem_append_right _ hcs) c' hc'
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      rw [coordHeight_offset, List.mem_singleton.mp hc']
      simp [coordHeight]
  exact Nat.max_le.mpr ⟨blocksHeight_le h.1, Nat.max_le.mpr ⟨blocksHeight_le h.2.1, blocksHeight_le h.2.2⟩⟩

end

#guard_axioms layoutHeight_layoutOf

end ProverAsm.Contract.Bus.LayoutDrop
