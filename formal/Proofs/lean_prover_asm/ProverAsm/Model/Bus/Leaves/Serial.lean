module

public import ProverAsm.Model.Bus.Leaves.Phase
import Mathlib.Tactic.Ring

/-!
# The serial pass

The smaller blocks filled in place (`small_loop`: each sets its cells to their targets, and
nothing else but targets), the first of them at `tail` (`foldl_min_*`), and the products of four
from `tail` on, the last tuple padded with the identity (`paddedProducts_target`).
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters

/-! ## The padded products -/

theorem prodOpt_some (l : List E) : prodOpt (l.map some) = some (l.foldl (· * ·) 1) := by
  unfold prodOpt
  generalize (1 : E) = c
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => exact ih (c * x)

/-- The product of the first `k` of a four-tuple, from `1`, the rest of it `1`: the tuple's. -/
theorem foldl_range_target4 (g : Nat → E) (q k : Nat) (hk : k < 4)
    (ho : ∀ j, k ≤ j → j < 4 → g (4 * q + j) = 1) :
    ((List.range k).map fun j ↦ g (4 * q + j)).foldl (· * ·) 1 = target4 g q := by
  have o : ∀ j, k ≤ j → j < 4 → g (4 * q + j) = 1 := ho
  have o0 := o 0; have o1 := o 1; have o2 := o 2; have o3 := o 3
  simp only [Nat.add_zero] at o0
  unfold target4
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.map_append, List.foldl_cons, List.foldl_nil, List.foldl_append, Nat.add_zero] <;>
    simp (disch := omega) only [o0, o1, o2, o3] <;>
    ring

/-- **`padded_products`** of values `f (base + i)`, `1` past them: slot `r` the product of four
`base / 4 + r`. -/
theorem paddedProducts_target (f : Nat → E) {base : Nat} (h4 : 4 ∣ base) {src dst : Array (Option E)}
    (hsrc : ∀ i < src.size, src[i]! = some (f (base + i)))
    (hone : ∀ i, src.size ≤ i → f (base + i) = 1)
    (hdst : dst.size = (src.size + 3) / 4) {r : Nat} (hr : r < dst.size) :
    (paddedProducts src dst)[r]? = some (some (target4 f (base / 4 + r))) := by
  rw [getElem?_paddedProducts, Array.getElem?_eq_getElem hr, Option.map_some]
  have g : ∀ j, 4 * r + j < src.size → src[4 * r + j]! = some (f (4 * (base / 4 + r) + j)) := fun j hj ↦ by
    rw [hsrc _ hj, show base + (4 * r + j) = 4 * (base / 4 + r) + j by omega]
  by_cases h1 : r < src.size / 4
  · rw [ite_t h1]
    have g0 := g 0 (by omega)
    simp only [Nat.add_zero] at g0
    rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega), prod4_some]
    rfl
  · have h2 : r = src.size / 4 := by omega
    rw [ite_f h1, ite_t h2]
    subst h2
    have hl : (src.extract (4 * (src.size / 4)) src.size).toList =
        ((List.range (src.size - 4 * (src.size / 4))).map
          fun j ↦ f (4 * (base / 4 + src.size / 4) + j)).map some := by
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [Array.length_toList, Array.size_extract] at h1
      simp only [Array.getElem_toList, Array.getElem_extract, List.getElem_map, List.getElem_range]
      rw [← getElem!_pos src _ (by omega), hsrc _ (by omega)]
      congr 2; omega
    rw [hl, prodOpt_some, foldl_range_target4 f _ _ (by omega) (fun j hj _ ↦ by
      rw [show 4 * (base / 4 + src.size / 4) + j = base + (4 * (src.size / 4) + j) by omega]
      exact hone _ (by omega))]

theorem size_paddedProducts (src dst : Array (Option E)) : (paddedProducts src dst).size = dst.size := by
  unfold paddedProducts
  dsimp only
  split <;> simp [Array.set!_eq_setIfInBounds, size_productsInto]

/-! ## The small blocks -/

section

variable {cols : Array (Array K)} {F : Nat → E}

/-- A write of target values to one array: each slot old or its target. -/
theorem writeAt_or (d : Array (Option E)) (pos : Nat) (src : Array (Option E))
    (h : ∀ i < src.size, src[i]! = some (F (pos + i))) (p : Nat) :
    (writeAt d pos src)[p]? = d[p]? ∨ (writeAt d pos src)[p]? = some (some (F p)) := by
  have := upd_writeAt (fun _ ↦ F) (fun _ ↦ d) 0 pos src h 0
  simpa [setSide] using this.2 p

/-- One small block's fill, in place. -/
def smallStep (cols : Array (Array K)) (vt : Array (Option E) × Nat) (blk : LeafBlock) :
    Array (Option E) × Nat :=
  (writeAt vt.1 blk.offset (blk.fill 0 (vt.1.extract blk.offset (blk.offset + 2 ^ blk.kappa)) cols),
    min vt.2 blk.offset)

/-- A small block's cells, filled: its leaves. -/
theorem fill_small {b : LeafBlock} (ho : b.onto = false) (hT : ∀ z < 2 ^ b.kappa, F (b.offset + z) = b.leafAt cols z)
    (v : Array (Option E)) (i : Nat)
    (hi : i < (b.fill 0 (v.extract b.offset (b.offset + 2 ^ b.kappa)) cols).size) :
    (b.fill 0 (v.extract b.offset (b.offset + 2 ^ b.kappa)) cols)[i]! = some (F (b.offset + i)) := by
  rw [LeafBlock.size_fill, Array.size_extract] at hi
  apply getElem!_of_getElem?
  rw [LeafBlock.getElem?_fill, Array.getElem?_extract, ite_t (by omega),
    Array.getElem?_eq_getElem (by omega), Option.map_some, hT _ (by omega)]
  congr 1
  unfold LeafBlock.leafAt
  rw [Nat.zero_add]
  split
  · exact LeafBlock.upd_of_not_onto ho _ _
  · rfl

/-- **The small blocks' loop**: each block's cells (in range) their targets, every slot old or its
target. -/
theorem small_loop :
    ∀ (l : List LeafBlock) (vt : Array (Option E) × Nat),
      (∀ b ∈ l, b.onto = false ∧ ∀ z < 2 ^ b.kappa, F (b.offset + z) = b.leafAt cols z) →
      (l.foldl (smallStep cols) vt).1.size = vt.1.size ∧
      (∀ p, (vt.1[p]? = some (some (F p)) → (l.foldl (smallStep cols) vt).1[p]? = some (some (F p)))) ∧
      (∀ p < vt.1.size, (∀ b ∈ l, ¬ (b.offset ≤ p ∧ p < b.offset + 2 ^ b.kappa)) →
        (l.foldl (smallStep cols) vt).1[p]? = vt.1[p]? ∨ (l.foldl (smallStep cols) vt).1[p]? = some (some (F p))) ∧
      (∀ b ∈ l, ∀ z < 2 ^ b.kappa, b.offset + z < vt.1.size →
        (l.foldl (smallStep cols) vt).1[b.offset + z]? = some (some (F (b.offset + z)))) ∧
      (l.foldl (smallStep cols) vt).2 = l.foldl (fun a b ↦ min a b.offset) vt.2
  | [], vt, _ => ⟨rfl, fun _ h ↦ h, fun _ _ _ ↦ Or.inl rfl, fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
  | b :: l, vt, hl => by
    obtain ⟨ho, hT⟩ := hl b List.mem_cons_self
    have hw := writeAt_or (F := F) vt.1 b.offset _ (fill_small ho hT vt.1)
    have hsz : (smallStep cols vt b).1.size = vt.1.size := size_writeAt _ _ _
    obtain ⟨h1, h2, h3, h4, h5⟩ := small_loop l (smallStep cols vt b) (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))
    simp only [List.foldl_cons]
    refine ⟨h1.trans hsz, fun p hp ↦ h2 p ?_, fun p hp hn ↦ ?_, fun c hc z hz hlt ↦ ?_, h5⟩
    · rcases hw p with e | e <;> rw [show (smallStep cols vt b).1 = writeAt vt.1 b.offset _ from rfl, e]
      exact hp
    · rcases h3 p (by rw [hsz]; exact hp) (fun c hc ↦ hn c (List.mem_cons_of_mem _ hc)) with e | e
      · rw [e]; exact hw p
      · exact Or.inr e
    · rcases List.mem_cons.mp hc with rfl | hc
      · apply h2
        show (writeAt vt.1 c.offset _)[c.offset + z]? = _
        rw [getElem?_writeAt, Array.getElem?_eq_getElem hlt, Option.map_some,
          ite_t ⟨by omega, by rw [LeafBlock.size_fill, Array.size_extract]; omega⟩,
          show c.offset + z - c.offset = z by omega, fill_small ho hT vt.1 z
            (by rw [LeafBlock.size_fill, Array.size_extract]; omega)]
      · exact h4 c hc z hz (by rw [hsz]; exact hlt)

theorem foldl_min_le_init : ∀ (l : List LeafBlock) (x : Nat), l.foldl (fun a b ↦ min a b.offset) x ≤ x
  | [], _ => le_refl _
  | _ :: l, _ => (foldl_min_le_init l _).trans (Nat.min_le_left _ _)

theorem foldl_min_le : ∀ (l : List LeafBlock) (x : Nat), ∀ b ∈ l, l.foldl (fun a b ↦ min a b.offset) x ≤ b.offset
  | [], _, _, h => absurd h List.not_mem_nil
  | c :: l, x, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (foldl_min_le_init l _).trans (Nat.min_le_right _ _)
    · exact foldl_min_le l _ b h

theorem foldl_min_ge {c : Nat} : ∀ (l : List LeafBlock) (x : Nat), c ≤ x → (∀ b ∈ l, c ≤ b.offset) →
    c ≤ l.foldl (fun a b ↦ min a b.offset) x
  | [], _, hx, _ => hx
  | b :: l, _, hx, hb => foldl_min_ge l _ (Nat.le_min.mpr ⟨hx, hb b List.mem_cons_self⟩)
      (fun d hd ↦ hb d (List.mem_cons_of_mem _ hd))

end

end ProverAsm.Model.Bus.Leaves

end
