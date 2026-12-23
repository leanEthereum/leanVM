module

public import ProverAsm.Model.Bus.Leaves.Phase
public import ProverAsm.Model.Bus.Leaves.Filled

/-!
# `build_leaves`' tasks stay in their blocks and write apart

A group's blocks keep the place (side, offset, height, rows) of the blocks they come from (`mem_group`): a delta is
`..*other`. A task's chunk of a block of its group starts at a multiple of sixteen, inside the task's rows and the
block's height (`task_chunk`), so its copy into the side's leaves stays below the side's length (`tasksFit`). A task
writes a slot of a level only in a chunk of a block of its group (`runTask_get`), and on a tiling two tasks never
write the same slot (`tasks_apart`): the blocks of a side are apart, a block is in one group (the shapes are
distinct), and a group's tasks' rows are apart.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## A group's blocks -/

/-- `b` has `a`'s place: its side, offset, height and rows. -/
def SamePlace (b a : LeafBlock) : Prop :=
  b.side = a.side ∧ b.offset = a.offset ∧ b.kappa = a.kappa ∧ b.rows = a.rows

theorem samePlace_pick (prev b : LeafBlock) : SamePlace (pick prev b) b := by
  unfold pick; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem mem_members : ∀ {prev : LeafBlock} {bs : List LeafBlock} {x : LeafBlock}, x ∈ members prev bs →
    ∃ b ∈ bs, SamePlace x b
  | _, [], _, h => absurd h List.not_mem_nil
  | prev, b :: bs, x, h => by
    rw [members, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, List.mem_cons_self, samePlace_pick prev b⟩
    · obtain ⟨c, hc, hx⟩ := mem_members h
      exact ⟨c, List.mem_cons_of_mem _ hc, hx⟩

/-- **A group's block has the place of a block of its shape.** -/
theorem mem_group {blocks : List LeafBlock} {sh : Nat × Nat} {x : LeafBlock} (h : x ∈ group blocks sh) :
    ∃ a ∈ sortedOf blocks sh, SamePlace x a := by
  rw [group_eq] at h
  split at h
  · exact absurd h List.not_mem_nil
  · rename_i b bs hs
    rw [hs]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨x, List.mem_cons_self, rfl, rfl, rfl, rfl⟩
    · obtain ⟨c, hc, hx⟩ := mem_members h
      exact ⟨c, List.mem_cons_of_mem _ hc, hx⟩

/-- **A group's block has the rows of one of the blocks.** -/
theorem group_rows {blocks : List LeafBlock} {grp : List LeafBlock}
    (hg : grp ∈ (shapes blocks).map (group blocks)) {b : LeafBlock} (hb : b ∈ grp) : ∃ a ∈ blocks, b.rows = a.rows := by
  obtain ⟨sh, -, rfl⟩ := List.mem_map.mp hg
  obtain ⟨a, ha, -, -, -, hr⟩ := mem_group hb
  exact ⟨a, (mem_sortedOf.mp ha).1, hr⟩

/-! ## A task's chunks -/

section

variable {blocks : List LeafBlock} {lens : Nat → Nat}

/-- **A task's chunk of a block of its group**: the block has the place of a block `a` of the group's shape; the
chunk starts at a multiple of sixteen, is sixteen times some length, lies in the task's rows and in `a`'s
height. -/
theorem task_chunk {t : Nat × Nat × Nat} (ht : t ∈ tasks (shapes blocks) ((shapes blocks).map (group blocks)))
    {b : LeafBlock} (hb : b ∈ ((shapes blocks).map (group blocks)).getD t.1 [])
    {z0 : Nat} (hz : z0 ∈ List.range' t.2.1 ((t.2.2 - t.2.1 + chunk - 1) / chunk) chunk) :
    ∃ a ∈ blocks, SamePlace b a ∧ chunked ≤ a.kappa ∧
      (∃ hg : t.1 < (shapes blocks).length, (shapes blocks)[t.1] = (a.kappa, a.rows)) ∧
      t.2.1 ≤ z0 ∧ z0 + min chunk (t.2.2 - t.2.1) ≤ t.2.2 ∧ 16 ∣ z0 ∧ 16 ∣ min chunk (t.2.2 - t.2.1) ∧
      z0 + min chunk (t.2.2 - t.2.1) ≤ 2 ^ a.kappa := by
  obtain ⟨g, hg, i, hi, rfl⟩ := mem_tasks ht
  have hκ := shape_kappa (List.getElem_mem hg)
  obtain ⟨ρ, hR, hρ, hρκ⟩ := taskRows_pow (group blocks (shapes blocks)[g]).length _ hκ
  simp only at hb hz ⊢
  rw [hR] at hi hz ⊢
  rw [show 2 ^ ρ * i + 2 ^ ρ - 2 ^ ρ * i = 2 ^ ρ by omega] at hz ⊢
  obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hz
  obtain ⟨h16, hin⟩ := chunk_in hρ hρκ hi hk
  obtain ⟨-, hin'⟩ := chunk_in (κ := ρ) (i := 0) hρ le_rfl
    (by rw [div_ceil_pow _ _ le_rfl, Nat.sub_self, Nat.pow_zero]; exact Nat.one_pos) hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hg, Option.map_some,
    Option.getD_some] at hb
  obtain ⟨a, ha, hba⟩ := mem_group hb
  obtain ⟨ham, hsh⟩ := mem_sortedOf.mp ha
  have hak : a.kappa = (shapes blocks)[g].1 := by rw [← hsh]
  refine ⟨a, ham, hba, hak ▸ hκ, ⟨hg, hsh.symm⟩, by omega, by omega, h16, ?_, by rw [hak]; exact hin⟩
  rw [show chunk = 2 ^ 11 from rfl, min_pow]
  exact dvd16_pow (by omega)

/-- Every chunk that a task copies of a block of its group stays below the length of the block's side. -/
def TasksFit (ts : List (Nat × Nat × Nat)) (groups : List (List LeafBlock)) (lens : Nat → Nat) : Prop :=
  ∀ t (ht : t < ts.length), ∀ blk ∈ groups.getD ts[t].1 [],
    ∀ z0 ∈ List.range' ts[t].2.1 ((ts[t].2.2 - ts[t].2.1 + chunk - 1) / chunk) chunk,
      blk.offset + z0 + min chunk (ts[t].2.2 - ts[t].2.1) ≤ lens blk.side

/-- **The tasks of a tiling fit.** -/
theorem tasksFit (ht : Tiling blocks lens) :
    TasksFit (tasks (shapes blocks) ((shapes blocks).map (group blocks))) ((shapes blocks).map (group blocks)) lens := by
  intro t htl blk hb z0 hz
  obtain ⟨a, ha, ⟨hs, ho, -, -⟩, -, -, -, -, -, -, hin⟩ := task_chunk (List.getElem_mem htl) hb hz
  have := ht.inside a ha
  rw [hs, ho]
  omega

end

/-- **`build_leaves`' tasks fit** in their sides, on sides laid out by `layout`. -/
theorem buildLeaves_tasksFit (sides : List Side) (pub : Nat)
    (hlay : ∀ (s : Nat) (hs : s < sides.length), sides[s].2.1.offsets = (stackOffsets (kappas sides[s])).1) :
    TasksFit (tasks (shapes (leafBlocks sides pub)) ((shapes (leafBlocks sides pub)).map (group (leafBlocks sides pub))))
      ((shapes (leafBlocks sides pub)).map (group (leafBlocks sides pub))) (fun s ↦ sideLen (sides.getD s default)) :=
  tasksFit (tiling_leafBlocks sides pub hlay)

/-! ## The slots a task writes -/

/-- Level `l` of side `s`: the leaves (`0`), the products of four (`1`), of sixteen. -/
def Levels.get (lv : Levels) : Nat → Nat → Array (Option E)
  | 0 => lv.values
  | 1 => lv.fours
  | _ => lv.sixteens

/-- The leaves a slot of level `l` covers. -/
def scale : Nat → Nat
  | 0 => 1
  | 1 => 4
  | _ => 16

/-- Slot `i` of level `l` of side `s` is in a chunk `z0 ∈ zs` of `len` rows of a block of `grp`. -/
def InChunk (grp : List LeafBlock) (zs : List Nat) (len l s i : Nat) : Prop :=
  ∃ blk ∈ grp, blk.side = s ∧ ∃ z0 ∈ zs,
    (blk.offset + z0) / scale l ≤ i ∧ i < (blk.offset + z0) / scale l + len / scale l

theorem writeAt_out {d src : Array (Option E)} {pos w i : Nat} (hw : src.size ≤ w) (hi : ¬ (pos ≤ i ∧ i < pos + w)) :
    (writeAt d pos src)[i]? = d[i]? := by
  rw [getElem?_writeAt]
  cases d[i]? <;> simp only [Option.map_none, Option.map_some]
  rw [ite_f (by omega)]

theorem chunkBlock_get (cols : Array (Array K)) (z0 len : Nat) (st : Levels × Stages) (blk : LeafBlock)
    (l s i : Nat) :
    ((chunkBlock cols z0 len st blk).1.get l s)[i]? = (st.1.get l s)[i]? ∨
      blk.side = s ∧ (blk.offset + z0) / scale l ≤ i ∧ i < (blk.offset + z0) / scale l + len / scale l := by
  rw [chunkBlock_eq_parts]
  obtain ⟨lv, sv, s4, s16⟩ := st
  by_cases hw : blk.side = s ∧ (blk.offset + z0) / scale l ≤ i ∧ i < (blk.offset + z0) / scale l + len / scale l
  · exact Or.inr hw
  left
  by_cases hs : blk.side = s
  · subst hs
    have hw' : ¬ ((blk.offset + z0) / scale l ≤ i ∧ i < (blk.offset + z0) / scale l + len / scale l) :=
      fun h ↦ hw ⟨rfl, h⟩
    rcases l with _ | _ | l <;> simp only [Levels.get, scale, Nat.div_one, ↓reduceIte, chunkParts] at hw' ⊢
    · refine writeAt_out ?_ hw'
      rw [LeafBlock.size_fill, Array.size_extract]; omega
    · refine writeAt_out ?_ hw'
      rw [size_fillOnes, size_productsInto, Array.size_extract]; omega
    · refine writeAt_out ?_ hw'
      rw [size_fillOnes, size_productsInto, Array.size_extract]; omega
  · rcases l with _ | _ | l <;> simp only [Levels.get, Ne.symm hs, ↓reduceIte]

theorem group_get (cols : Array (Array K)) (z0 len l s i : Nat) :
    ∀ (grp : List LeafBlock) (st : Levels × Stages),
      ((grp.foldl (chunkBlock cols z0 len) st).1.get l s)[i]? = (st.1.get l s)[i]? ∨ InChunk grp [z0] len l s i
  | [], _ => Or.inl rfl
  | b :: bs, st => by
    rw [List.foldl_cons]
    rcases group_get cols z0 len l s i bs (chunkBlock cols z0 len st b) with h | ⟨blk, hb, rest⟩
    · rw [h]
      rcases chunkBlock_get cols z0 len st b l s i with h' | ⟨hs, hw⟩
      · exact Or.inl h'
      · exact Or.inr ⟨b, List.mem_cons_self, hs, z0, List.mem_singleton_self _, hw⟩
    · exact Or.inr ⟨blk, List.mem_cons_of_mem _ hb, rest⟩

theorem chunks_get (cols : Array (Array K)) (grp : List LeafBlock) (len l s i : Nat) :
    ∀ (zs : List Nat) (st : Levels × Stages),
      ((zs.foldl (fun st z0 ↦ grp.foldl (chunkBlock cols z0 len) st) st).1.get l s)[i]? = (st.1.get l s)[i]? ∨
        InChunk grp zs len l s i
  | [], _ => Or.inl rfl
  | z :: zs, st => by
    rw [List.foldl_cons]
    rcases chunks_get cols grp len l s i zs (grp.foldl (chunkBlock cols z len) st) with h | ⟨blk, hb, hs, z0, hz, hw⟩
    · rw [h]
      rcases group_get cols z len l s i grp st with h' | ⟨blk, hb, hs, z0, hz, hw⟩
      · exact Or.inl h'
      · exact Or.inr ⟨blk, hb, hs, z0, by rw [List.mem_singleton.mp hz]; exact List.mem_cons_self, hw⟩
    · exact Or.inr ⟨blk, hb, hs, z0, List.mem_cons_of_mem _ hz, hw⟩

/-- **A task writes a slot only in a chunk of a block of its group.** -/
theorem runTask_get (cols : Array (Array K)) (groups : List (List LeafBlock)) (lv : Levels) (t : Nat × Nat × Nat)
    (l s i : Nat) :
    ((runTask cols groups lv t).get l s)[i]? = (lv.get l s)[i]? ∨
      InChunk (groups.getD t.1 []) (List.range' t.2.1 ((t.2.2 - t.2.1 + chunk - 1) / chunk) chunk)
        (min chunk (t.2.2 - t.2.1)) l s i := by
  obtain ⟨g, a, b⟩ := t
  rw [runTask_eq]
  exact chunks_get cols _ _ l s i _ _

/-! ## Distinct shapes, distinct tasks -/

theorem dedupAdj_nodup (r : Nat × Nat → Nat × Nat → Prop) (hr : ∀ a b, r a b → r b a → a = b) :
    ∀ l : List (Nat × Nat), l.Pairwise r → (dedupAdj l).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: l, h => by
    unfold dedupAdj
    split
    · exact dedupAdj_nodup r hr (b :: l) h.of_cons
    · rename_i hab
      refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, dedupAdj_nodup r hr (b :: l) h.of_cons⟩
      rw [mem_dedupAdj] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hab rfl
      · exact hab (hr a b (List.rel_of_pairwise_cons h List.mem_cons_self) (List.rel_of_pairwise_cons h.of_cons hm))

/-- **The shapes are distinct.** -/
theorem shapes_nodup (blocks : List LeafBlock) : (shapes blocks).Nodup := by
  unfold shapes
  refine dedupAdj_nodup (fun a b ↦ (decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))) = true)
    (fun a b h1 h2 ↦ ?_) _ ?_
  · simp only [decide_eq_true_eq] at h1 h2
    exact Prod.ext (by omega) (by omega)
  · exact List.pairwise_mergeSort
      (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _

theorem taskRows_pos (n κ : Nat) : 0 < taskRows n κ := by
  unfold taskRows
  have := Nat.two_pow_pos κ
  omega

/-- **The tasks are distinct.** -/
theorem tasks_nodup (shs : List (Nat × Nat)) (groups : List (List LeafBlock)) : (tasks shs groups).Nodup := by
  unfold tasks
  refine List.nodup_flatMap.mpr ⟨fun sgi _ ↦ ?_, ?_⟩
  · refine (List.nodup_range' (taskRows sgi.1.2.length sgi.1.1.1) (taskRows_pos _ _)).map (fun z z' h ↦ ?_)
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ List.disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, h⟩ := List.mem_map.mp hx'
    simp only [List.getElem_zipIdx, Prod.mk.injEq] at h
    omega

/-! ## Two tasks write apart -/

section

variable {blocks : List LeafBlock} {lens : Nat → Nat}

/-- The point of a slot's chunk: a written slot `i` of level `l` covers leaf `scale l * i` of a chunk. -/
theorem point_in {o z len l i : Nat} (hl : l < 3) (h16 : 16 ∣ o + z) (hl16 : 16 ∣ len)
    (hw : (o + z) / scale l ≤ i ∧ i < (o + z) / scale l + len / scale l) :
    o + z ≤ scale l * i ∧ scale l * i < o + z + len := by
  obtain ⟨u, hu⟩ := h16
  obtain ⟨v, hv⟩ := hl16
  rw [hu, hv] at hw
  rw [hu, hv]
  rcases l with _ | _ | _ | l
  · simp only [scale] at hw ⊢; omega
  · simp only [scale] at hw ⊢
    rw [show 16 * u = 4 * (4 * u) by omega, show 16 * v = 4 * (4 * v) by omega, Nat.mul_div_cancel_left _ (by omega),
      Nat.mul_div_cancel_left _ (by omega)] at hw
    omega
  · simp only [scale] at hw ⊢
    rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)] at hw
    omega
  · omega

/-- Two tasks of one group whose rows meet are one task. -/
theorem task_eq {t t' : Nat × Nat × Nat} (ht : t ∈ tasks (shapes blocks) ((shapes blocks).map (group blocks)))
    (ht' : t' ∈ tasks (shapes blocks) ((shapes blocks).map (group blocks))) (hg : t.1 = t'.1) {q : Nat}
    (hq : t.2.1 ≤ q ∧ q < t.2.2) (hq' : t'.2.1 ≤ q ∧ q < t'.2.2) : t = t' := by
  obtain ⟨g, hg1, i, -, rfl⟩ := mem_tasks ht
  obtain ⟨g', hg2, i', -, rfl⟩ := mem_tasks ht'
  simp only at hg hq hq'
  subst hg
  have hR := taskRows_pos (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1
  have e1 : q / taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1 = i :=
    Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hq.1) (by rw [Nat.add_one_mul, Nat.mul_comm]; omega)
  have e2 : q / taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1 = i' :=
    Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hq'.1) (by rw [Nat.add_one_mul, Nat.mul_comm]; omega)
  rw [← e1, ← e2]

/-- What a task's write of slot `i` of level `l` of side `s` pins down: a block `a` of the tiling on side `s`
holding the slot's point, the task's group of `a`'s shape, the point in the task's rows. -/
theorem written_at (ht : Tiling blocks lens) {t : Nat × Nat × Nat}
    (htm : t ∈ tasks (shapes blocks) ((shapes blocks).map (group blocks))) {l s i : Nat} (hl : l < 3)
    (h : InChunk (((shapes blocks).map (group blocks)).getD t.1 [])
      (List.range' t.2.1 ((t.2.2 - t.2.1 + chunk - 1) / chunk) chunk) (min chunk (t.2.2 - t.2.1)) l s i) :
    ∃ a ∈ blocks, a.holds s (scale l * i) ∧
      (∃ hg : t.1 < (shapes blocks).length, (shapes blocks)[t.1] = (a.kappa, a.rows)) ∧
      t.2.1 ≤ scale l * i - a.offset ∧ scale l * i - a.offset < t.2.2 := by
  obtain ⟨blk, hb, hs, z0, hz, hw⟩ := h
  obtain ⟨a, ha, ⟨hbs, hbo, -, -⟩, hκ, hsh, hlo, hhi, h16, hl16, hin⟩ := task_chunk htm hb hz
  have hal : 16 ∣ a.offset := Nat.dvd_trans (dvd16_pow hκ) (ht.aligned a ha)
  rw [hbo] at hw
  have hp := point_in hl (Nat.dvd_add hal h16) hl16 hw
  refine ⟨a, ha, (LeafBlock.holds_iff _ _ _).mpr ⟨hbs ▸ hs, by omega, by omega⟩, hsh, by omega, by omega⟩

/-- **Two tasks of a tiling write apart**: from levels with no slot written, no slot of any level is written by
two distinct tasks. -/
theorem tasks_apart (ht : Tiling blocks lens) (cols : Array (Array K)) {lv : Levels}
    (hlv : ∀ (l s i : Nat) (v : E), (lv.get l s)[i]? ≠ some (some v)) {t t' : Nat}
    (htl : t < (tasks (shapes blocks) ((shapes blocks).map (group blocks))).length)
    (htl' : t' < (tasks (shapes blocks) ((shapes blocks).map (group blocks))).length) (hne : t ≠ t')
    {l s i : Nat} (hl : l < 3) {v v' : E}
    (h : ((runTask cols ((shapes blocks).map (group blocks)) lv
      (tasks (shapes blocks) ((shapes blocks).map (group blocks)))[t]).get l s)[i]? = some (some v))
    (h' : ((runTask cols ((shapes blocks).map (group blocks)) lv
      (tasks (shapes blocks) ((shapes blocks).map (group blocks)))[t']).get l s)[i]? = some (some v')) : False := by
  have hx : (tasks (shapes blocks) ((shapes blocks).map (group blocks)))[t] ≠
      (tasks (shapes blocks) ((shapes blocks).map (group blocks)))[t'] :=
    fun he ↦ hne ((tasks_nodup _ _).getElem_inj_iff.mp he)
  have hm := List.getElem_mem htl
  have hm' := List.getElem_mem htl'
  generalize (tasks (shapes blocks) ((shapes blocks).map (group blocks)))[t] = x at h hx hm
  generalize (tasks (shapes blocks) ((shapes blocks).map (group blocks)))[t'] = x' at h' hx hm'
  have w := (runTask_get cols _ lv x l s i).resolve_left (fun e ↦ hlv l s i v (e ▸ h))
  have w' := (runTask_get cols _ lv x' l s i).resolve_left (fun e ↦ hlv l s i v' (e ▸ h'))
  obtain ⟨a, ha, hh, ⟨hg, hsh⟩, hq⟩ := written_at ht hm hl w
  obtain ⟨a', ha', hh', ⟨hg', hsh'⟩, hq'⟩ := written_at ht hm' hl w'
  obtain rfl := ht.disjoint a ha a' ha' (scale l * i)
    (by rw [LeafBlock.holds_iff] at hh ⊢; exact ⟨rfl, hh.2⟩) (by rw [LeafBlock.holds_iff] at hh hh' ⊢; exact ⟨hh.1 ▸ hh'.1, hh'.2⟩)
  have hgg : x.1 = x'.1 := (shapes_nodup blocks).getElem_inj_iff.mp (hsh.trans hsh'.symm)
  exact hx (task_eq hm hm' hgg hq hq')

end

/-- **`build_leaves`' tasks write apart**, on sides laid out by `layout`. -/
theorem buildLeaves_tasksApart (sides : List Side) (pub : Nat)
    (hlay : ∀ (s : Nat) (hs : s < sides.length), sides[s].2.1.offsets = (stackOffsets (kappas sides[s])).1)
    (cols : Array (Array K)) {lv : Levels} (hlv : ∀ (l s i : Nat) (v : E), (lv.get l s)[i]? ≠ some (some v)) {t t' : Nat}
    (htl : t < (tasks (shapes (leafBlocks sides pub)) ((shapes (leafBlocks sides pub)).map
      (group (leafBlocks sides pub)))).length)
    (htl' : t' < (tasks (shapes (leafBlocks sides pub)) ((shapes (leafBlocks sides pub)).map
      (group (leafBlocks sides pub)))).length) (hne : t ≠ t') {l s i : Nat} (hl : l < 3) {v v' : E}
    (h : ((runTask cols ((shapes (leafBlocks sides pub)).map (group (leafBlocks sides pub))) lv
      (tasks (shapes (leafBlocks sides pub)) ((shapes (leafBlocks sides pub)).map
        (group (leafBlocks sides pub))))[t]).get l s)[i]? = some (some v))
    (h' : ((runTask cols ((shapes (leafBlocks sides pub)).map (group (leafBlocks sides pub))) lv
      (tasks (shapes (leafBlocks sides pub)) ((shapes (leafBlocks sides pub)).map
        (group (leafBlocks sides pub))))[t']).get l s)[i]? = some (some v')) : False :=
  tasks_apart (tiling_leafBlocks sides pub hlay) cols hlv htl htl' hne hl h h'

end ProverAsm.Model.Bus.Leaves

end
