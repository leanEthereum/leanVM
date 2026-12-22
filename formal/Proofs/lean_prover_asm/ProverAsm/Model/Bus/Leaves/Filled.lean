module

public import ProverAsm.Model.Bus.Leaves.Tasks

/-!
# Every slot a task copies out of its stages is written

`build_leaves`' task copies, per block of its group and per chunk, the stage's `len` leaves, `len / 4` products of
four and `len / 16` of sixteen into the side's levels (`chunkParts`, the arrays `chunkBlock` writes with `writeAt`).
The Rust reads them with `assume_init_ref`; the model's `none` is a slot not yet written. Every one of them is
written (`parts_written`) when the block is not `onto` (its `fill` writes the whole chunk) or the stage's `len`
leaves are (an `onto` block adds onto them). A group whose first block is not `onto` (`GroupFilled`) meets this at
every block of every chunk (`group_written`): the first block writes the stage, and each block leaves it written.
`build_leaves`' groups are such (`buildLeaves_groupsFilled`): every `LeafBlock` of a layout is not `onto`, and a
group starts with one of them.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters

/-- The first `n` slots of `a` are written. -/
def Written (a : Array (Option E)) (n : Nat) : Prop := ∀ p < n, ∃ v, a[p]? = some (some v)

/-- A group's first block is not `onto`. -/
def GroupFilled (grp : List LeafBlock) : Prop := ∀ b ∈ grp.head?, b.onto = false

/-- What `chunkBlock` copies into the side's levels: the leaves, the products of four and of sixteen. -/
def chunkParts (cols : Array (Array K)) (z0 len : Nat) (st : Levels × Stages) (blk : LeafBlock) :
    Array (Option E) × Array (Option E) × Array (Option E) :=
  let (_, s, s4, s16) := st
  let leaves := blk.fill z0 (s.extract 0 len) cols
  let live := min (roundUp16 (blk.rows - z0)) len
  let f4 := productsInto (leaves.extract 0 live) (s4.extract 0 (len / 4))
  let f16 := productsInto (f4.extract 0 (live / 4)) (s16.extract 0 (len / 16))
  (leaves, fillOnes f4 (live / 4) (len / 4), fillOnes f16 (live / 16) (len / 16))

/-- The three parts of a chunk written. -/
def PartsWritten (len : Nat) (p : Array (Option E) × Array (Option E) × Array (Option E)) : Prop :=
  Written p.1 len ∧ Written p.2.1 (len / 4) ∧ Written p.2.2 (len / 16)

/-- **`chunkBlock` writes its parts** into the side's levels and into the stages. -/
theorem chunkBlock_eq_parts (cols : Array (Array K)) (z0 len : Nat) (st : Levels × Stages) (blk : LeafBlock) :
    chunkBlock cols z0 len st blk =
      ({ values := fun t ↦ if t = blk.side then
            writeAt (st.1.values blk.side) (blk.offset + z0) (chunkParts cols z0 len st blk).1 else st.1.values t
         fours := fun t ↦ if t = blk.side then
            writeAt (st.1.fours blk.side) ((blk.offset + z0) / 4) (chunkParts cols z0 len st blk).2.1
            else st.1.fours t
         sixteens := fun t ↦ if t = blk.side then
            writeAt (st.1.sixteens blk.side) ((blk.offset + z0) / 16) (chunkParts cols z0 len st blk).2.2
            else st.1.sixteens t },
        writeAt st.2.1 0 (chunkParts cols z0 len st blk).1, writeAt st.2.2.1 0 (chunkParts cols z0 len st blk).2.1,
        writeAt st.2.2.2 0 (chunkParts cols z0 len st blk).2.2) := by
  obtain ⟨lv, s, s4, s16⟩ := st
  rfl

theorem Written.mono {a : Array (Option E)} {n k : Nat} (h : Written a n) (hk : k ≤ n) : Written a k :=
  fun p hp ↦ h p (by omega)

theorem Written.lt_size {a : Array (Option E)} {n p : Nat} (h : Written a n) (hp : p < n) : p < a.size := by
  obtain ⟨v, hv⟩ := h p hp
  by_contra hc
  rw [Array.getElem?_eq_none (by omega)] at hv
  cases hv

theorem Written.extract {a : Array (Option E)} {n k : Nat} (h : Written a n) (hk : k ≤ n) :
    Written (a.extract 0 k) k := fun p hp ↦ by
  have := h.lt_size (p := p) (by omega)
  rw [Array.getElem?_extract, ite_t (by omega), Nat.zero_add]
  exact h p (by omega)

theorem written_fillOnes {a : Array (Option E)} {fr stop : Nat} (h : Written a fr) (hs : stop ≤ a.size) :
    Written (fillOnes a fr stop) stop := fun p hp ↦ by
  rw [getElem?_fillOnes, Array.getElem?_eq_getElem (by omega), Option.map_some]
  by_cases hf : fr ≤ p
  · rw [ite_t ⟨hf, hp⟩]; exact ⟨1, rfl⟩
  · rw [ite_f (by omega)]
    obtain ⟨v, hv⟩ := h p (by omega)
    exact ⟨v, (Array.getElem?_eq_getElem _).symm.trans hv⟩

theorem written_productsInto {cur out : Array (Option E)} {n : Nat} (hc : Written cur (4 * n))
    (hn : n ≤ cur.size / 4) (ho : n ≤ out.size) : Written (productsInto cur out) n := fun r hr ↦ by
  rw [getElem?_productsInto, Array.getElem?_eq_getElem (by omega), Option.map_some, ite_t (by omega)]
  obtain ⟨a, ha⟩ := hc (4 * r) (by omega)
  obtain ⟨b, hb⟩ := hc (4 * r + 1) (by omega)
  obtain ⟨c, hc'⟩ := hc (4 * r + 2) (by omega)
  obtain ⟨d, hd⟩ := hc (4 * r + 3) (by omega)
  rw [getElem!_of_getElem? ha, getElem!_of_getElem? hb, getElem!_of_getElem? hc', getElem!_of_getElem? hd,
    prod4_some]
  exact ⟨_, rfl⟩

/-- `fill` writes the whole chunk of a block that is not `onto`, or onto a written stage. -/
theorem written_fill (cols : Array (Array K)) (z0 : Nat) {blk : LeafBlock} {s : Array (Option E)} {len : Nat}
    (h : blk.onto = false ∨ Written s len) (hs : len ≤ s.size) :
    Written (blk.fill z0 (s.extract 0 len) cols) len := fun p hp ↦ by
  rw [LeafBlock.getElem?_fill, Array.getElem?_extract, ite_t (by omega), Nat.zero_add,
    Array.getElem?_eq_getElem (by omega), Option.map_some]
  split
  · unfold LeafBlock.upd
    rcases h with h | h
    · rw [h]; exact ⟨_, rfl⟩
    · split
      · obtain ⟨v, hv⟩ := h p hp
        rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hv
        rw [hv]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  · exact ⟨1, rfl⟩

/-- **The parts of a chunk are written**, its block not `onto` or the stage's leaves written. -/
theorem parts_written (cols : Array (Array K)) (z0 len : Nat) {st : Levels × Stages} {blk : LeafBlock}
    (hst : StageOk len st.2) (h : blk.onto = false ∨ Written st.2.1 len) :
    PartsWritten len (chunkParts cols z0 len st blk) := by
  obtain ⟨lv, s, s4, s16⟩ := st
  obtain ⟨hs, hs4, hs16⟩ : len ≤ s.size ∧ len / 4 ≤ s4.size ∧ len / 16 ≤ s16.size := hst
  have hL := written_fill cols z0 (s := s) h hs
  dsimp only [chunkParts, PartsWritten]
  have hLs : (blk.fill z0 (s.extract 0 len) cols).size = len := by
    rw [LeafBlock.size_fill, Array.size_extract]; omega
  have hlive : min (roundUp16 (blk.rows - z0)) len ≤ len := Nat.min_le_right _ _
  generalize min (roundUp16 (blk.rows - z0)) len = live at hlive
  have hc := hL.extract hlive
  have hcs : ((blk.fill z0 (s.extract 0 len) cols).extract 0 live).size = live := by
    rw [Array.size_extract]; omega
  have h4 := written_productsInto (out := s4.extract 0 (len / 4)) (n := live / 4) (hc.mono (by omega))
    (by rw [hcs]) (by rw [Array.size_extract]; omega)
  have h4s : (productsInto ((blk.fill z0 (s.extract 0 len) cols).extract 0 live)
      (s4.extract 0 (len / 4))).size = len / 4 := by
    rw [size_productsInto, Array.size_extract]; omega
  have hc16 := h4.extract (Nat.le_refl _)
  have h16 := written_productsInto (out := s16.extract 0 (len / 16)) (n := live / 16) (hc16.mono (by omega))
    (by rw [Array.size_extract, h4s]; omega) (by rw [Array.size_extract]; omega)
  refine ⟨hL, written_fillOnes h4 (by omega), written_fillOnes h16 ?_⟩
  rw [size_productsInto, Array.size_extract]; omega

theorem written_writeAt {s src : Array (Option E)} {len : Nat} (h : Written src len) (hs : len ≤ s.size) :
    Written (writeAt s 0 src) len := fun p hp ↦ by
  have := h.lt_size hp
  rw [getElem?_writeAt, Array.getElem?_eq_getElem (by omega), Option.map_some, ite_t ⟨Nat.zero_le _, by omega⟩,
    Nat.sub_zero, getElem!_pos src p this]
  obtain ⟨v, hv⟩ := h p hp
  exact ⟨v, by rw [← hv, Array.getElem?_eq_getElem this]⟩

theorem stageOk_chunkBlock (cols : Array (Array K)) (z0 len : Nat) {st : Levels × Stages} (blk : LeafBlock)
    (hst : StageOk len st.2) : StageOk len (chunkBlock cols z0 len st blk).2 := by
  rw [chunkBlock_eq_parts]
  exact ⟨by rw [size_writeAt]; exact hst.1, by rw [size_writeAt]; exact hst.2.1,
    by rw [size_writeAt]; exact hst.2.2⟩

/-- The state before block `i` of a group's chunk: the stages still hold a chunk, and after the first block the
stage's leaves are written. -/
theorem group_prefix (cols : Array (Array K)) (z0 len : Nat) {grp : List LeafBlock} (hg : GroupFilled grp)
    {st : Levels × Stages} (hst : StageOk len st.2) :
    ∀ i ≤ grp.length, StageOk len ((grp.take i).foldl (chunkBlock cols z0 len) st).2 ∧
      (i = 0 ∨ Written ((grp.take i).foldl (chunkBlock cols z0 len) st).2.1 len)
  | 0, _ => ⟨hst, Or.inl rfl⟩
  | i + 1, hi => by
    obtain ⟨ih1, ih2⟩ := group_prefix cols z0 len hg hst i (by omega)
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    refine ⟨stageOk_chunkBlock cols z0 len _ ih1, Or.inr ?_⟩
    have hb : grp[i].onto = false ∨ Written ((grp.take i).foldl (chunkBlock cols z0 len) st).2.1 len := by
      rcases ih2 with rfl | h
      · left
        apply hg
        cases grp with
        | nil => simp at hi
        | cons b bs => rfl
      · exact Or.inr h
    rw [chunkBlock_eq_parts]
    exact written_writeAt (parts_written cols z0 len ih1 hb).1 ih1.1

/-- **Every block of a group's chunk copies written slots**: at block `i`, from the state the blocks before it
leave. -/
theorem group_written (cols : Array (Array K)) (z0 len : Nat) {grp : List LeafBlock} (hg : GroupFilled grp)
    {st : Levels × Stages} (hst : StageOk len st.2) (i : Nat) (hi : i < grp.length) :
    PartsWritten len (chunkParts cols z0 len ((grp.take i).foldl (chunkBlock cols z0 len) st) grp[i]) := by
  obtain ⟨h1, h2⟩ := group_prefix cols z0 len hg hst i hi.le
  refine parts_written cols z0 len h1 ?_
  rcases h2 with rfl | h
  · left
    apply hg
    cases grp with
    | nil => simp at hi
    | cons b bs => rfl
  · exact Or.inr h

/-- A task's chunks keep the stages holding a chunk. -/
theorem stageOk_chunks (cols : Array (Array K)) (len : Nat) (grp : List LeafBlock) :
    ∀ (zs : List Nat) {st : Levels × Stages}, StageOk len st.2 →
      StageOk len (zs.foldl (fun st z0 ↦ grp.foldl (chunkBlock cols z0 len) st) st).2
  | [], _, h => h
  | _ :: zs, _, h => stageOk_chunks cols len grp zs (stageOk_group grp h)
where
  stageOk_group {z0 : Nat} : ∀ (grp : List LeafBlock) {st : Levels × Stages}, StageOk len st.2 →
      StageOk len (grp.foldl (chunkBlock cols z0 len) st).2
    | [], _, h => h
    | b :: bs, _, h => stageOk_group bs (stageOk_chunkBlock cols z0 len b h)

/-- A task's fresh stages hold its chunk. -/
theorem stageOk_fresh (n : Nat) : StageOk (min chunk n)
    (Array.replicate chunk none, Array.replicate (chunk / 4) none, Array.replicate (chunk / 16) none) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Array.size_replicate] <;> omega

/-- A layout's `LeafBlock`s are not `onto`. -/
theorem onto_leafBlocks {sides : List Side} {pub : Nat} {b : LeafBlock} (hb : b ∈ leafBlocks sides pub) :
    b.onto = false := by
  simp only [leafBlocks, List.mem_flatMap, List.mem_map] at hb
  obtain ⟨_, _, _, _, rfl⟩ := hb
  rfl

/-- A group of blocks none of them `onto` starts with one of them. -/
theorem group_filled {blocks : List LeafBlock} (h : ∀ b ∈ blocks, b.onto = false) (shape : Nat × Nat) :
    GroupFilled (group blocks shape) := by
  intro b hb
  rw [group_eq] at hb
  split at hb
  · simp at hb
  · rename_i b0 bs hs
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    exact h _ (mem_sortedOf.mp (hs ▸ List.mem_cons_self)).1

/-- **`build_leaves`' groups start with a block that is not `onto`.** -/
theorem buildLeaves_groupsFilled (sides : List Side) (pub : Nat) :
    ∀ grp ∈ (shapes (leafBlocks sides pub)).map (group (leafBlocks sides pub)), GroupFilled grp := by
  intro grp hg
  obtain ⟨sh, _, rfl⟩ := List.mem_map.mp hg
  exact group_filled (fun _ ↦ onto_leafBlocks) sh

end ProverAsm.Model.Bus.Leaves

end
