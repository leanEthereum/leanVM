module

public import ProverAsm.Model.Bus.Leaves.Chunk
import Mathlib.Algebra.CharP.Two

/-!
# A group's chunks and a task

A group's blocks, `b₀` then each next block or its delta from the one before (`members`), filled
in order over a chunk: each one's chunk slots get their targets (`fold_group`), the delta's
because the stage holds the previous block's leaves and `x + (x + y) = y` in characteristic two.
A task runs its chunks in order on fresh stages (`runTask_spec`).
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters

/-- The block a group fills after `prev` for `b`: their delta when it has fewer terms, else `b`. -/
def pick (prev b : LeafBlock) : LeafBlock :=
  if (prev.delta b).terms.size < b.terms.size then prev.delta b else b

/-- A group's blocks after its first, `prev`. -/
def members : LeafBlock → List LeafBlock → List LeafBlock
  | _, [] => []
  | prev, b :: bs => pick prev b :: members b bs

theorem zip_map_pick : ∀ (b : LeafBlock) (bs : List LeafBlock),
    ((b :: bs).zip bs).map (fun p ↦ pick p.1 p.2) = members b bs
  | _, [] => rfl
  | b, c :: cs => by
    rw [show (b :: c :: cs).zip (c :: cs) = (b, c) :: (c :: cs).zip cs from rfl, List.map_cons,
      zip_map_pick c cs]
    rfl

/-- The blocks of a shape, by offset. -/
def sortedOf (blocks : List LeafBlock) (shape : Nat × Nat) : List LeafBlock :=
  (blocks.filter fun b ↦ (b.kappa, b.rows) = shape).mergeSort (fun a b ↦ decide (a.offset ≤ b.offset))

theorem group_eq (blocks : List LeafBlock) (shape : Nat × Nat) :
    group blocks shape = match sortedOf blocks shape with
      | [] => []
      | b :: bs => b :: members b bs := by
  unfold group sortedOf
  split <;> rename_i h <;> rw [h]
  exact congrArg (List.cons _) (zip_map_pick _ _)

theorem mem_sortedOf {blocks : List LeafBlock} {shape : Nat × Nat} {b : LeafBlock} :
    b ∈ sortedOf blocks shape ↔ b ∈ blocks ∧ (b.kappa, b.rows) = shape := by
  unfold sortedOf
  rw [List.mem_mergeSort, List.mem_filter, decide_eq_true_iff]

/-! ## Updates of the three levels -/

variable {T : Nat → Nat → E}

/-- The three levels updated to their targets. -/
def LUpd (T : Nat → Nat → E) (lv lv' : Levels) : Prop :=
  Upd T lv.values lv'.values ∧ Upd (F4 T) lv.fours lv'.fours ∧ Upd (F16 T) lv.sixteens lv'.sixteens

theorem LUpd.refl (lv : Levels) : LUpd T lv lv := ⟨Upd.refl _ _, Upd.refl _ _, Upd.refl _ _⟩

theorem LUpd.trans {a b c : Levels} (h1 : LUpd T a b) (h2 : LUpd T b c) : LUpd T a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

/-- Block `b`'s chunk of `len` rows from `z0` holds its targets in the three levels. -/
def ChunkDone (T : Nat → Nat → E) (z0 len : Nat) (b : LeafBlock) (lv : Levels) : Prop :=
  (∀ p < len, b.offset + z0 + p < (lv.values b.side).size →
    (lv.values b.side)[b.offset + z0 + p]? = some (some (T b.side (b.offset + z0 + p)))) ∧
  (∀ q < len / 4, (b.offset + z0) / 4 + q < (lv.fours b.side).size →
    (lv.fours b.side)[(b.offset + z0) / 4 + q]? = some (some (F4 T b.side ((b.offset + z0) / 4 + q)))) ∧
  (∀ q < len / 16, (b.offset + z0) / 16 + q < (lv.sixteens b.side).size →
    (lv.sixteens b.side)[(b.offset + z0) / 16 + q]? = some (some (F16 T b.side ((b.offset + z0) / 16 + q))))

theorem ChunkDone.mono {z0 len : Nat} {b : LeafBlock} {lv lv' : Levels} (h : ChunkDone T z0 len b lv)
    (hu : LUpd T lv lv') : ChunkDone T z0 len b lv' := by
  refine ⟨fun p hp hs ↦ ?_, fun q hq hs ↦ ?_, fun q hq hs ↦ ?_⟩
  · rw [(hu.1 b.side).1] at hs; exact hu.1.done (h.1 p hp hs)
  · rw [(hu.2.1 b.side).1] at hs; exact hu.2.1.done (h.2.1 q hq hs)
  · rw [(hu.2.2 b.side).1] at hs; exact hu.2.2.done (h.2.2 q hq hs)

/-! ## A group over a chunk -/

variable (cols : Array (Array K)) (T)

/-- What a group's block needs over a chunk: not `onto`, the group's row count, the chunk inside
it, aligned, and its cells' targets its leaves. -/
structure GoodB (z0 len R : Nat) (b : LeafBlock) : Prop where
  onto : b.onto = false
  rows : b.rows = R
  hin : z0 + len ≤ 2 ^ b.kappa
  align : 16 ∣ b.offset
  target : ∀ z < 2 ^ b.kappa, T b.side (b.offset + z) = b.leafAt cols z

/-- The stages hold a chunk. -/
def StageOk (len : Nat) (st : Stages) : Prop := len ≤ st.1.size ∧ len / 4 ≤ st.2.1.size ∧ len / 16 ≤ st.2.2.size

variable {cols T} {z0 len R : Nat}

theorem LeafBlock.upd_of_not_onto {b : LeafBlock} (h : b.onto = false) (z : Nat) (x : Option E) :
    b.upd cols z x = some (b.val cols z) := by
  unfold LeafBlock.upd; rw [h]; rfl

theorem hyp_self {b : LeafBlock} (hb : GoodB T cols z0 len R b) (hz0 : 16 ∣ z0) (hlen : 16 ∣ len)
    {st : Stages} (hst : StageOk len st) : ChunkHyp cols T b b z0 len st.1 st.2.1 st.2.2 :=
  ⟨rfl, rfl, rfl, fun _ _ _ ↦ LeafBlock.upd_of_not_onto hb.onto _ _, hb.hin, hb.align, hz0, hlen,
    hst.1, hst.2.1, hst.2.2, hb.target⟩

theorem LeafBlock.val_delta (a b : LeafBlock) (z : Nat) :
    (a.delta b).val cols z = a.val cols z + b.val cols z :=
  LeafBlock.delta_leaf cols z _ a b

theorem hyp_pick {prev b : LeafBlock} (hp : GoodB T cols z0 len R prev) (hb : GoodB T cols z0 len R b)
    (hz0 : 16 ∣ z0) (hlen : 16 ∣ len) {st : Stages} (hst : StageOk len st)
    (hstage : ∀ p < len, st.1[p]? = some (some (prev.leafAt cols (z0 + p)))) :
    ChunkHyp cols T b (pick prev b) z0 len st.1 st.2.1 st.2.2 := by
  unfold pick
  split
  · refine ⟨rfl, rfl, rfl, fun p hp' hr ↦ ?_, hb.hin, hb.align, hz0, hlen, hst.1, hst.2.1, hst.2.2,
      hb.target⟩
    unfold LeafBlock.upd
    simp only [show (prev.delta b).onto = true from rfl, ↓reduceIte]
    rw [getElem!_of_getElem? (hstage p hp'), LeafBlock.val_delta]
    simp only [LeafBlock.leafAt, show z0 + p < prev.rows by rw [hp.rows, ← hb.rows]; exact hr,
      ↓reduceIte, Option.map_some]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · exact hyp_self hb hz0 hlen hst

/-- One block's chunk: the levels updated, the stages kept, the stage holding `b`'s leaves, and
`b`'s chunk done. -/
theorem chunk_step {b blk : LeafBlock} {lv : Levels} {st : Stages}
    (h : ChunkHyp cols T b blk z0 len st.1 st.2.1 st.2.2) :
    let r := chunkBlock cols z0 len (lv, st) blk
    LUpd T lv r.1 ∧ StageOk len r.2 ∧ (∀ p < len, r.2.1[p]? = some (some (b.leafAt cols (z0 + p)))) ∧
      ChunkDone T z0 len b r.1 := by
  obtain ⟨s, s4, s16⟩ := st
  have hu := chunk_upd h lv
  have hs := chunk_stage h lv
  have hd := chunk_done h lv
  refine ⟨hu, ⟨?_, ?_, ?_⟩, hs.2.2.2, ?_⟩
  · rw [hs.1]; exact h.hs
  · rw [hs.2.1]; exact h.hs4
  · rw [hs.2.2.1]; exact h.hs16
  · refine ⟨fun p hp hlt ↦ hd.1 p hp ?_, fun q hq hlt ↦ hd.2.1 q hq ?_, fun q hq hlt ↦ hd.2.2 q hq ?_⟩
    · rwa [(hu.1 b.side).1] at hlt
    · rwa [(hu.2.1 b.side).1] at hlt
    · rwa [(hu.2.2 b.side).1] at hlt

theorem fold_members (hz0 : 16 ∣ z0) (hlen : 16 ∣ len) :
    ∀ (bs : List LeafBlock) (prev : LeafBlock) (lv : Levels) (st : Stages),
      GoodB T cols z0 len R prev → (∀ b ∈ bs, GoodB T cols z0 len R b) → StageOk len st →
      (∀ p < len, st.1[p]? = some (some (prev.leafAt cols (z0 + p)))) →
      let r := (members prev bs).foldl (chunkBlock cols z0 len) (lv, st)
      LUpd T lv r.1 ∧ StageOk len r.2 ∧ ∀ b ∈ bs, ChunkDone T z0 len b r.1
  | [], _, lv, st, _, _, hst, _ => ⟨LUpd.refl lv, hst, fun _ h ↦ absurd h List.not_mem_nil⟩
  | b :: bs, prev, lv, st, hp, hbs, hst, hstage => by
    have hb := hbs b List.mem_cons_self
    have h := hyp_pick hp hb hz0 hlen hst hstage
    obtain ⟨hu1, hst1, hstage1, hd1⟩ := chunk_step (lv := lv) h
    simp only [members, List.foldl_cons]
    obtain ⟨hu2, hst2, hd2⟩ := fold_members hz0 hlen bs b _ _ hb
      (fun c hc ↦ hbs c (List.mem_cons_of_mem _ hc)) hst1 hstage1
    refine ⟨hu1.trans hu2, hst2, fun c hc ↦ ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hd1.mono hu2
    · exact hd2 c hc

/-- **A group over a chunk**: its first block, then the members. -/
theorem fold_group (hz0 : 16 ∣ z0) (hlen : 16 ∣ len) {b0 : LeafBlock} {bs : List LeafBlock}
    (hg : ∀ b ∈ b0 :: bs, GoodB T cols z0 len R b) (lv : Levels) {st : Stages} (hst : StageOk len st) :
    let r := (b0 :: members b0 bs).foldl (chunkBlock cols z0 len) (lv, st)
    LUpd T lv r.1 ∧ StageOk len r.2 ∧ ∀ b ∈ b0 :: bs, ChunkDone T z0 len b r.1 := by
  have hb0 := hg b0 List.mem_cons_self
  obtain ⟨hu1, hst1, hstage1, hd1⟩ := chunk_step (lv := lv) (hyp_self hb0 hz0 hlen hst)
  simp only [List.foldl_cons]
  obtain ⟨hu2, hst2, hd2⟩ := fold_members hz0 hlen bs b0 _ _ hb0
    (fun c hc ↦ hg c (List.mem_cons_of_mem _ hc)) hst1 hstage1
  refine ⟨hu1.trans hu2, hst2, fun c hc ↦ ?_⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hd1.mono hu2
  · exact hd2 c hc

/-! ## A task -/

/-- A task's chunks over a group's blocks `L` (`group`'s blocks by offset): every chunk of every
block done. -/
theorem fold_chunks (hlen : 16 ∣ len) (L : List LeafBlock) (grp : List LeafBlock)
    (hgrp : grp = match L with | [] => [] | b :: bs => b :: members b bs) :
    ∀ (zs : List Nat) (lv : Levels) (st : Stages), StageOk len st →
      (∀ z0 ∈ zs, 16 ∣ z0 ∧ ∀ b ∈ L, GoodB T cols z0 len R b) →
      let r := zs.foldl (fun st z0 ↦ grp.foldl (chunkBlock cols z0 len) st) (lv, st)
      LUpd T lv r.1 ∧ ∀ z0 ∈ zs, ∀ b ∈ L, ChunkDone T z0 len b r.1
  | [], lv, _, _, _ => ⟨LUpd.refl lv, fun _ h ↦ absurd h List.not_mem_nil⟩
  | z0 :: zs, lv, st, hst, hz => by
    obtain ⟨hz16, hgood⟩ := hz z0 List.mem_cons_self
    simp only [List.foldl_cons]
    have step : LUpd T lv (grp.foldl (chunkBlock cols z0 len) (lv, st)).1 ∧
        StageOk len (grp.foldl (chunkBlock cols z0 len) (lv, st)).2 ∧
        ∀ b ∈ L, ChunkDone T z0 len b (grp.foldl (chunkBlock cols z0 len) (lv, st)).1 := by
      subst hgrp
      cases L with
      | nil => exact ⟨LUpd.refl lv, hst, fun _ h ↦ absurd h List.not_mem_nil⟩
      | cons b0 bs => exact fold_group hz16 hlen hgood lv hst
    obtain ⟨hu1, hst1, hd1⟩ := step
    have hrest := fold_chunks hlen L grp hgrp zs (grp.foldl (chunkBlock cols z0 len) (lv, st)).1
      (grp.foldl (chunkBlock cols z0 len) (lv, st)).2 hst1 (fun z hz' ↦ hz z (List.mem_cons_of_mem _ hz'))
    obtain ⟨hu2, hd2⟩ := hrest
    refine ⟨hu1.trans hu2, fun z hz' b hb ↦ ?_⟩
    rcases List.mem_cons.mp hz' with rfl | hz'
    · exact (hd1 b hb).mono hu2
    · exact hd2 z hz' b hb

end ProverAsm.Model.Bus.Leaves

end
