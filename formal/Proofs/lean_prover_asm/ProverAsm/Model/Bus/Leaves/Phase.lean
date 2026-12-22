module

public import ProverAsm.Model.Bus.Leaves.Tasks
public import ProverAsm.Model.Bus.Leaves.Arith

/-!
# The parallel pass, run in order

The tasks of `build_leaves`, run one after the other: each one only sets slots to their targets
(`runTask_upd`), and every chunk of every block of height `2^CHUNKED` or more is in a task
(`tasks_cover`), so after all of them each such block's cells, fours and sixteens hold their
targets. The order of the tasks does not matter: the pool contract's obligation at this site is
that the tasks write disjoint slots, which the tiling gives.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters

theorem mem_dedupAdj : ∀ (l : List (Nat × Nat)) (x : Nat × Nat), x ∈ dedupAdj l ↔ x ∈ l
  | [], _ => by simp [dedupAdj]
  | [_], _ => by simp [dedupAdj]
  | a :: b :: l, x => by
    unfold dedupAdj
    split
    · rename_i h
      subst h
      rw [mem_dedupAdj (a :: l) x]
      simp
    · rw [List.mem_cons, mem_dedupAdj (b :: l) x]
      simp only [List.mem_cons]

theorem mem_shapes {blocks : List LeafBlock} {sh : Nat × Nat} :
    sh ∈ shapes blocks ↔ ∃ b ∈ blocks, chunked ≤ b.kappa ∧ (b.kappa, b.rows) = sh := by
  unfold shapes
  rw [mem_dedupAdj, List.mem_mergeSort, List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [List.mem_filter, decide_eq_true_iff] at hb
    exact ⟨b, hb.1, hb.2, rfl⟩
  · rintro ⟨b, hb, hk, rfl⟩
    exact ⟨b, List.mem_filter.mpr ⟨hb, decide_eq_true hk⟩, rfl⟩

/-- A list of steps each of which updates to targets: the fold updates, and keeps whatever a step
makes true that updates keep. -/
theorem foldl_upd {T : Nat → Nat → E} {α : Type} (f : Levels → α → Levels) :
    ∀ (l : List α), (∀ t ∈ l, ∀ lv, LUpd T lv (f lv t)) → ∀ lv, LUpd T lv (l.foldl f lv) ∧
      ∀ t ∈ l, ∀ Q : Levels → Prop, (∀ a a', Q a → LUpd T a a' → Q a') → (∀ lv, Q (f lv t)) →
        Q (l.foldl f lv)
  | [], _, lv => ⟨LUpd.refl lv, fun _ h ↦ absurd h List.not_mem_nil⟩
  | t :: l, hf, lv => by
    obtain ⟨hu, hq⟩ := foldl_upd f l (fun t' ht' ↦ hf t' (List.mem_cons_of_mem _ ht')) (f lv t)
    refine ⟨(hf t List.mem_cons_self lv).trans hu, fun t' ht' Q hQ hQt ↦ ?_⟩
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact hQ _ _ (hQt lv) hu
    · exact hq t' ht' Q hQ hQt

section

variable {blocks : List LeafBlock} {lens : Nat → Nat} {cols : Array (Array K)}

/-- A task's shape, group and rows. -/
theorem mem_tasks {t : Nat × Nat × Nat} (ht : t ∈ tasks (shapes blocks) ((shapes blocks).map (group blocks))) :
    ∃ g, ∃ hg : g < (shapes blocks).length, ∃ i < (2 ^ (shapes blocks)[g].1 +
        taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1 - 1) /
        taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1,
      t = (g, taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1 * i,
        taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1 * i +
          taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1) := by
  unfold tasks at ht
  obtain ⟨⟨⟨sh, grp⟩, g⟩, hm, ht⟩ := List.mem_flatMap.mp ht
  have hm' := List.mem_zipIdx_iff_getElem?.mp hm
  obtain ⟨hgz, hm'⟩ := List.getElem?_eq_some_iff.mp hm'
  have hg : g < (shapes blocks).length := by simp only [List.length_zip, List.length_map] at hgz; omega
  rw [List.getElem_zip] at hm'
  simp only [List.getElem_map, Prod.mk.injEq] at hm'
  obtain ⟨h1, h2⟩ := hm'
  rw [← h1, ← h2] at ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hz
  exact ⟨g, hg, i, hi, by simp⟩

theorem tasks_mem {g : Nat} (hg : g < (shapes blocks).length) {i : Nat}
    (hi : i < (2 ^ (shapes blocks)[g].1 +
        taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1 - 1) /
        taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1) :
    (g, taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1 * i,
      taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1 * i +
        taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1) ∈
      tasks (shapes blocks) ((shapes blocks).map (group blocks)) := by
  unfold tasks
  refine List.mem_flatMap.mpr ⟨(((shapes blocks)[g], group blocks (shapes blocks)[g]), g),
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨by simp [hg], by
      simp only [List.getElem_zip, List.getElem_map]⟩), ?_⟩
  exact List.mem_map.mpr ⟨_, List.mem_range'.mpr ⟨i, hi, by simp⟩, rfl⟩

/-- A task runs `fold_chunks` over its group. -/
theorem runTask_eq (groups : List (List LeafBlock)) (lv : Levels) (g start stop : Nat) :
    runTask cols groups lv (g, start, stop) =
      ((List.range' start ((stop - start + chunk - 1) / chunk) chunk).foldl
        (fun st z0 ↦ (groups.getD g []).foldl (chunkBlock cols z0 (min chunk (stop - start))) st)
        (lv, (Array.replicate chunk none, Array.replicate (chunk / 4) none,
          Array.replicate (chunk / 16) none))).1 := rfl

theorem shape_kappa {sh : Nat × Nat} (h : sh ∈ shapes blocks) : chunked ≤ sh.1 := by
  obtain ⟨b, _, hk, rfl⟩ := mem_shapes.mp h; exact hk

/-- **A task**: it updates to targets, and does every chunk of every block of its group. -/
theorem runTask_spec (ht : Tiling blocks lens) {g : Nat} (hg : g < (shapes blocks).length) {i : Nat}
    (hi : i < (2 ^ (shapes blocks)[g].1 +
        taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1 - 1) /
        taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1) (lv : Levels) {R : Nat}
    (hRd : R = taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1) :
    LUpd (target blocks cols) lv (runTask cols ((shapes blocks).map (group blocks)) lv (g, R * i, R * i + R)) ∧
      ∀ k < (R + chunk - 1) / chunk, ∀ b ∈ sortedOf blocks (shapes blocks)[g],
        ChunkDone (target blocks cols) (R * i + chunk * k) (min chunk R) b
          (runTask cols ((shapes blocks).map (group blocks)) lv (g, R * i, R * i + R)) := by
  rw [← hRd] at hi
  have hκ := shape_kappa (List.getElem_mem hg)
  obtain ⟨ρ, hR, hρ, hρκ⟩ := taskRows_pow (group blocks (shapes blocks)[g]).length _ hκ
  rw [← hRd] at hR
  have hsub : R * i + R - R * i = R := by omega
  have hlen : 16 ∣ min chunk R := by
    rw [show R = 2 ^ ρ from hR, show chunk = 2 ^ 11 from rfl, min_pow]
    exact dvd16_pow (by omega)
  have hst : StageOk (min chunk R) (Array.replicate chunk none, Array.replicate (chunk / 4) none,
      Array.replicate (chunk / 16) none) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Array.size_replicate]
    · exact Nat.min_le_left _ _
    · exact Nat.div_le_div_right (Nat.min_le_left _ _)
    · exact Nat.div_le_div_right (Nat.min_le_left _ _)
  have hgrp : ((shapes blocks).map (group blocks)).getD g [] = match sortedOf blocks (shapes blocks)[g] with
      | [] => []
      | b :: bs => b :: members b bs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hg]
    exact group_eq _ _
  have hz : ∀ z0 ∈ List.range' (R * i) ((R * i + R - R * i + chunk - 1) / chunk) chunk,
      16 ∣ z0 ∧ ∀ b ∈ sortedOf blocks (shapes blocks)[g],
        GoodB (target blocks cols) cols z0 (min chunk (R * i + R - R * i)) (shapes blocks)[g].2 b := by
    intro z0 hz0
    rw [hsub] at hz0 ⊢
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hz0
    rw [show R = 2 ^ ρ from hR] at hi hk ⊢
    obtain ⟨h16, hin⟩ := chunk_in hρ hρκ hi hk
    refine ⟨h16, fun b hb ↦ ?_⟩
    obtain ⟨hbm, hsh⟩ := mem_sortedOf.mp hb
    have hbk : b.kappa = (shapes blocks)[g].1 := by rw [← hsh]
    have hbr : b.rows = (shapes blocks)[g].2 := by rw [← hsh]
    refine ⟨ht.notOnto b hbm, hbr, by rw [hbk]; exact hin, ?_, fun z hz ↦ target_eq cols ht hbm hz⟩
    exact Nat.dvd_trans (dvd16_pow (show 4 ≤ b.kappa by rw [hbk]; exact hκ)) (ht.aligned b hbm)
  have h := fold_chunks (T := target blocks cols) (cols := cols) (by rw [hsub]; exact hlen)
    (sortedOf blocks (shapes blocks)[g]) _ hgrp _ lv _ (by rw [hsub]; exact hst) hz
  rw [runTask_eq]
  refine ⟨h.1, fun k hk b hb ↦ ?_⟩
  have := h.2 (R * i + chunk * k) (List.mem_range'.mpr ⟨k, by rw [hsub]; exact hk, rfl⟩) b hb
  simpa only [hsub] using this

/-- The levels after the parallel pass. -/
abbrev afterTasks (blocks : List LeafBlock) (cols : Array (Array K)) (lv0 : Levels) : Levels :=
  (tasks (shapes blocks) ((shapes blocks).map (group blocks))).foldl
    (runTask cols ((shapes blocks).map (group blocks))) lv0

/-- **The parallel pass**: it updates to targets, and every row of a block of height `2^CHUNKED` or
more is in a chunk it did. -/
theorem tasks_cover (ht : Tiling blocks lens) (lv0 : Levels) :
    LUpd (target blocks cols) lv0 (afterTasks blocks cols lv0) ∧
      ∀ b ∈ blocks, chunked ≤ b.kappa → ∀ y < 2 ^ b.kappa, ∃ z0 len, z0 ≤ y ∧ y < z0 + len ∧
        16 ∣ z0 ∧ 16 ∣ len ∧ z0 + len ≤ 2 ^ b.kappa ∧
          ChunkDone (target blocks cols) z0 len b (afterTasks blocks cols lv0) := by
  have hall := foldl_upd (T := target blocks cols) (runTask cols ((shapes blocks).map (group blocks)))
    (tasks (shapes blocks) ((shapes blocks).map (group blocks))) (fun t htm lv ↦ by
      obtain ⟨g, hg, i, hi, rfl⟩ := mem_tasks htm
      exact (runTask_spec ht hg hi lv rfl).1) lv0
  refine ⟨hall.1, fun b hb hk y hy ↦ ?_⟩
  have hsh : (b.kappa, b.rows) ∈ shapes blocks := mem_shapes.mpr ⟨b, hb, hk, rfl⟩
  obtain ⟨g, hg, hgeq⟩ := List.getElem_of_mem hsh
  have hκ := shape_kappa (List.getElem_mem hg)
  obtain ⟨ρ, hR, hρ, hρκ⟩ := taskRows_pow (group blocks (shapes blocks)[g]).length _ hκ
  have hbk : (shapes blocks)[g].1 = b.kappa := by rw [hgeq]
  rw [← hbk] at hy
  obtain ⟨i, hi, k, hk', hlo, hhi⟩ := chunk_cover hρκ hy
  obtain ⟨h16, hin⟩ := chunk_in hρ hρκ hi hk'
  rw [← hR] at hi hk' hlo hhi h16 hin
  have hbs : b ∈ sortedOf blocks (shapes blocks)[g] := mem_sortedOf.mpr ⟨hb, hgeq.symm⟩
  refine ⟨_, _, hlo, hhi, h16, ?_, by rw [← hbk]; exact hin, ?_⟩
  · rw [hR, show chunk = 2 ^ 11 from rfl, min_pow]; exact dvd16_pow (by omega)
  · exact hall.2 _ (tasks_mem hg hi) _ (fun a a' hq hu ↦ hq.mono hu)
      (fun lv ↦ (runTask_spec ht hg hi lv rfl).2 k hk' b hbs)

end

end ProverAsm.Model.Bus.Leaves

end
