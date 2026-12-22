module

public import ProverAsm.Model.Bus.Leaves.FillEq
public import ProverAsm.Model.Bus.Leaves.Stack

/-!
# The leaves `build_leaves` should write

`target blocks cols s p`: the leaf at cell `p` of side `s`, the leaf of the block that holds the
cell (its formula on a real row, `1` on a padding row), `1` past every block. `target4 f q` is the
product `(f(4q)·f(4q+1))·(f(4q+2)·f(4q+3))` of a four-tuple, as `products_into` forms it.

`Tiling blocks lens`: what the leaf builder needs of its blocks (disjoint, inside `0 ..< lens s`,
aligned, covering a side with blocks, the chunked ones first up to a multiple `A` of sixteen, none
`onto`); `tiling_leafBlocks` proves it of the blocks of sides laid out by `layout`.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- Row `z` of a block's `2^kappa`: its formula on a real row, `1` on a padding row. -/
def LeafBlock.leafAt (cols : Array (Array K)) (lb : LeafBlock) (z : Nat) : E :=
  if z < lb.rows then lb.val cols z else 1

/-- Whether the block is on side `s` and holds cell `p`. -/
def LeafBlock.holds (s p : Nat) (lb : LeafBlock) : Bool :=
  decide (lb.side = s ∧ lb.offset ≤ p ∧ p < lb.offset + 2 ^ lb.kappa)

theorem LeafBlock.holds_iff (s p : Nat) (lb : LeafBlock) :
    lb.holds s p = true ↔ lb.side = s ∧ lb.offset ≤ p ∧ p < lb.offset + 2 ^ lb.kappa := by
  simp [LeafBlock.holds]

/-- The leaf at cell `p` of side `s`. -/
def target (blocks : List LeafBlock) (cols : Array (Array K)) (s p : Nat) : E :=
  match blocks.find? (LeafBlock.holds s p) with
  | some lb => lb.leafAt cols (p - lb.offset)
  | none => 1

/-- The product of four-tuple `q` of `f`, `(a·b)·(c·d)`. -/
def target4 (f : Nat → E) (q : Nat) : E := f (4 * q) * f (4 * q + 1) * (f (4 * q + 2) * f (4 * q + 3))

/-- What the leaf builder needs of its blocks, each side `s` of `lens s` cells. -/
structure Tiling (blocks : List LeafBlock) (lens : Nat → Nat) : Prop where
  disjoint : ∀ a ∈ blocks, ∀ b ∈ blocks, ∀ p, a.holds a.side p → b.holds a.side p → a = b
  inside : ∀ a ∈ blocks, a.offset + 2 ^ a.kappa ≤ lens a.side
  aligned : ∀ a ∈ blocks, 2 ^ a.kappa ∣ a.offset
  cover : ∀ s p, p < lens s → (∃ a ∈ blocks, a.side = s) → ∃ a ∈ blocks, a.holds s p
  empty : ∀ s, (∀ a ∈ blocks, a.side ≠ s) → lens s = 1
  split : ∀ s, (∃ a ∈ blocks, a.side = s) → ∃ A, 16 ∣ A ∧ A ≤ lens s ∧
    (∀ a ∈ blocks, a.side = s → chunked ≤ a.kappa → a.offset + 2 ^ a.kappa ≤ A) ∧
    (∀ a ∈ blocks, a.side = s → a.kappa < chunked → A ≤ a.offset) ∧
    (A = lens s ∨ ∃ a ∈ blocks, a.side = s ∧ a.kappa < chunked ∧ a.offset = A)
  notOnto : ∀ a ∈ blocks, a.onto = false

variable {blocks : List LeafBlock} {lens : Nat → Nat} (cols : Array (Array K))

/-- **A block's cells hold its leaves.** -/
theorem target_eq (ht : Tiling blocks lens) {a : LeafBlock} (ha : a ∈ blocks) {z : Nat}
    (hz : z < 2 ^ a.kappa) : target blocks cols a.side (a.offset + z) = a.leafAt cols z := by
  unfold target
  have hh : a.holds a.side (a.offset + z) := by simp [LeafBlock.holds, hz]
  cases hf : blocks.find? (LeafBlock.holds a.side (a.offset + z)) with
  | none => exact absurd (List.find?_eq_none.mp hf a ha) (by simp [hh])
  | some b =>
    have := ht.disjoint a ha b (List.mem_of_find?_eq_some hf) _ hh (List.find?_some hf)
    subst this
    simp

/-- A cell no block holds is `1`. -/
theorem target_of_none {s p : Nat} (h : ∀ a ∈ blocks, a.holds s p = false) :
    target blocks cols s p = 1 := by
  unfold target
  rw [List.find?_eq_none.mpr (fun x hx ↦ by simp [h x hx])]

/-- Past the side's cells, `1`. -/
theorem target_of_ge (ht : Tiling blocks lens) {s p : Nat} (hp : lens s ≤ p) :
    target blocks cols s p = 1 :=
  target_of_none cols fun a ha ↦ by
    have := ht.inside a ha
    simp only [LeafBlock.holds, decide_eq_false_iff_not, not_and, not_lt]
    intro hs _; subst hs; omega

/-! ## The blocks of laid-out sides -/

section
variable (pub side offset : Nat) (w : Array E) (beta : E) (blk : Block)
@[simp] theorem leafBlock_side : (leafBlock pub side offset w beta blk).side = side := rfl
@[simp] theorem leafBlock_offset : (leafBlock pub side offset w beta blk).offset = offset := rfl
@[simp] theorem leafBlock_kappa : (leafBlock pub side offset w beta blk).kappa = blk.kappa := rfl
@[simp] theorem leafBlock_rows : (leafBlock pub side offset w beta blk).rows = blk.rows := rfl
@[simp] theorem leafBlock_onto : (leafBlock pub side offset w beta blk).onto = false := rfl
end

theorem mem_leafBlocks {sides : List Side} {pub : Nat} {lb : LeafBlock} (h : lb ∈ leafBlocks sides pub) :
    ∃ s b, ∃ (hs : s < sides.length) (hb : b < sides[s].1.length),
      lb = leafBlock pub s (sides[s].2.1.offsets.getD b 0) sides[s].2.2.1 sides[s].2.2.2 sides[s].1[b] := by
  unfold leafBlocks at h
  obtain ⟨⟨sd, s⟩, hsd, hlb⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨blk, b⟩, hbb, rfl⟩ := List.mem_map.mp hlb
  have hsd' := List.mem_zipIdx_iff_getElem?.mp hsd
  have hbb' := List.mem_zipIdx_iff_getElem?.mp hbb
  simp only at hsd' hbb'
  obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.mp hsd'
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp hbb'
  exact ⟨s, b, hs, hb, rfl⟩

theorem leafBlock_mem {sides : List Side} {pub s b : Nat} (hs : s < sides.length)
    (hb : b < sides[s].1.length) :
    leafBlock pub s (sides[s].2.1.offsets.getD b 0) sides[s].2.2.1 sides[s].2.2.2 sides[s].1[b] ∈
      leafBlocks sides pub := by
  unfold leafBlocks
  refine List.mem_flatMap.mpr ⟨(sides[s], s), List.mem_zipIdx_iff_getElem?.mpr (by simp), ?_⟩
  exact List.mem_map.mpr ⟨(sides[s].1[b], b), List.mem_zipIdx_iff_getElem?.mpr (by simp), rfl⟩

/-- The block log-sizes of a side. -/
abbrev kappas (sd : Side) : List Nat := sd.1.map (·.kappa)

theorem sideLen_eq (sd : Side) (h : sd.1 ≠ []) : sideLen sd = total (kappas sd) := by
  unfold sideLen total
  simp [h, List.map_map, Function.comp_def]

theorem kOf_kappas (sd : Side) {b : Nat} (hb : b < sd.1.length) : kOf (kappas sd) b = sd.1[b].kappa := by
  simp [kOf, List.getD_eq_getElem?_getD, hb]

/-- **Sides laid out by `layout` tile their leaves.** -/
theorem tiling_leafBlocks (sides : List Side) (pub : Nat)
    (hlay : ∀ (s : Nat) (hs : s < sides.length), sides[s].2.1.offsets = (stackOffsets (kappas sides[s])).1) :
    Tiling (leafBlocks sides pub) (fun s ↦ sideLen (sides.getD s default)) := by
  have hoff : ∀ s (hs : s < sides.length) b, sides[s].2.1.offsets.getD b 0 = off (kappas sides[s]) b := by
    intro s hs b; rw [hlay s hs]; rfl
  have hget : ∀ s (hs : s < sides.length), sides.getD s default = sides[s] := by
    intro s hs; simp [List.getD_eq_getElem?_getD, hs]
  have hne : ∀ s (hs : s < sides.length) b, b < sides[s].1.length → sides[s].1 ≠ [] := by
    intro s hs b hb h; simp [h] at hb
  have hlen : ∀ s (hs : s < sides.length), (kappas sides[s]).length = sides[s].1.length := by
    intro s hs; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb p h1 h2
    obtain ⟨s, i, hs, hi, rfl⟩ := mem_leafBlocks ha
    obtain ⟨s', j, hs', hj, rfl⟩ := mem_leafBlocks hb
    rw [LeafBlock.holds_iff] at h1 h2
    simp only [leafBlock_side, leafBlock_offset, leafBlock_kappa] at h1 h2
    obtain ⟨hss, h2⟩ := h2
    subst hss
    rw [hoff] at h1 h2
    rw [← kOf_kappas _ hi] at h1
    rw [← kOf_kappas _ hj] at h2
    have := stack_disjoint (kappas sides[s']) (by rw [hlen]; exact hi) (by rw [hlen]; exact hj) h1.2 h2
    subst this; rfl
  · intro a ha
    obtain ⟨s, i, hs, hi, rfl⟩ := mem_leafBlocks ha
    simp only [leafBlock_side, leafBlock_offset, leafBlock_kappa]
    rw [hoff, hget s hs, sideLen_eq _ (hne s hs i hi), ← kOf_kappas _ hi]
    exact off_add_le_total _ (by rw [hlen]; exact hi)
  · intro a ha
    obtain ⟨s, i, hs, hi, rfl⟩ := mem_leafBlocks ha
    simp only [leafBlock_offset, leafBlock_kappa]
    rw [hoff, ← kOf_kappas _ hi]
    exact stack_dvd _ (by rw [hlen]; exact hi)
  · intro s p hp ⟨a, ha, has⟩
    obtain ⟨s', i, hs, hi, rfl⟩ := mem_leafBlocks ha
    simp only [leafBlock_side] at has
    subst has
    rw [hget _ hs, sideLen_eq _ (hne _ hs i hi)] at hp
    obtain ⟨b, hb, h1, h2⟩ := stack_cover _ hp
    rw [hlen] at hb
    refine ⟨_, leafBlock_mem (pub := pub) hs hb, ?_⟩
    rw [LeafBlock.holds_iff]
    simp only [leafBlock_side, leafBlock_offset, leafBlock_kappa, true_and]
    rw [hoff, ← kOf_kappas _ hb]
    exact ⟨h1, h2⟩
  · intro s h
    by_cases hs : s < sides.length
    · rw [hget s hs]
      unfold sideLen
      by_cases he : sides[s].1 = []
      · simp [he]
      · exfalso
        have hb : 0 < sides[s].1.length := List.length_pos_iff.mpr he
        exact h _ (leafBlock_mem (pub := pub) hs hb) (by simp)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : sides.length ≤ s),
        Option.getD_none]
      rfl
  · intro s ⟨a, ha, has⟩
    obtain ⟨s', i, hs, hi, rfl⟩ := mem_leafBlocks ha
    simp only [leafBlock_side] at has
    subst has
    obtain ⟨A, hA16, hAle, hbig, hsmall, hlast⟩ := stack_split (kappas sides[s']) chunked
    refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.dvd_trans (by decide) hA16
    · rw [hget _ hs, sideLen_eq _ (hne _ hs i hi)]; exact hAle
    · intro a ha has hk
      obtain ⟨s, j, hs2, hj, rfl⟩ := mem_leafBlocks ha
      simp only [leafBlock_side, leafBlock_offset, leafBlock_kappa] at has hk ⊢
      subst has
      rw [hoff, ← kOf_kappas _ hj]
      exact hbig j (by rw [hlen]; exact hj) (by rw [kOf_kappas _ hj]; exact hk)
    · intro a ha has hk
      obtain ⟨s, j, hs2, hj, rfl⟩ := mem_leafBlocks ha
      simp only [leafBlock_side, leafBlock_offset, leafBlock_kappa] at has hk ⊢
      subst has
      rw [hoff]
      exact hsmall j (by rw [hlen]; exact hj) (by rw [kOf_kappas _ hj]; exact hk)
    · rcases hlast with h | ⟨b, hb, hk, ho⟩
      · left; rw [hget _ hs, sideLen_eq _ (hne _ hs i hi)]; exact h
      · right
        rw [hlen] at hb
        refine ⟨_, leafBlock_mem (pub := pub) hs hb, rfl, ?_, ?_⟩
        · simp only [leafBlock_kappa]; rw [← kOf_kappas _ hb]; exact hk
        · simp only [leafBlock_offset]; rw [hoff]; exact ho
  · intro a ha
    obtain ⟨s, i, hs, hi, rfl⟩ := mem_leafBlocks ha
    rfl

end ProverAsm.Model.Bus.Leaves

end
