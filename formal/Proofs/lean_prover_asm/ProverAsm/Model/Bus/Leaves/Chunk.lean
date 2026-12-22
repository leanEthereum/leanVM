module

public import ProverAsm.Model.Bus.Leaves.Target

/-!
# One block's chunk

`chunkBlock` on a chunk of `len` rows from `z0` of a block that reproduces block `b` (its slot
updates give `b`'s leaves on the real rows: `b` itself, or its delta from the previous block of its
group over a stage holding that block's leaves): the stage then holds `b`'s leaves
(`chunkBlock_stage`), the three levels get the target values at the chunk's slots
(`chunkBlock_done`), and nothing else is written but target values (`chunkBlock_upd`).

`Upd F a a'`: `a'` is `a` with some slots set to their target `F` (sizes kept). Every step of the
leaf builder is one, so a slot once set to its target keeps it (`Upd.done`), in whatever order the
steps run.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters

/-! ## Updates to targets -/

/-- `a'` is `a` with some slots set to their target `F`. -/
def Upd (F : Nat → Nat → E) (a a' : Nat → Array (Option E)) : Prop :=
  ∀ s, (a' s).size = (a s).size ∧ ∀ p, (a' s)[p]? = (a s)[p]? ∨ (a' s)[p]? = some (some (F s p))

theorem Upd.refl (F : Nat → Nat → E) (a : Nat → Array (Option E)) : Upd F a a :=
  fun _ ↦ ⟨rfl, fun _ ↦ Or.inl rfl⟩

theorem Upd.trans {F : Nat → Nat → E} {a b c : Nat → Array (Option E)} (h1 : Upd F a b)
    (h2 : Upd F b c) : Upd F a c := fun s ↦
  ⟨(h2 s).1.trans (h1 s).1, fun p ↦ by
    rcases (h2 s).2 p with h | h
    · rw [h]; exact (h1 s).2 p
    · exact Or.inr h⟩

theorem Upd.done {F : Nat → Nat → E} {a b : Nat → Array (Option E)} (h : Upd F a b) {s p : Nat}
    (hp : (a s)[p]? = some (some (F s p))) : (b s)[p]? = some (some (F s p)) := by
  rcases (h s).2 p with e | e <;> rw [e]; exact hp

/-- Side `s` of `a` replaced by `v`. -/
def setSide (a : Nat → Array (Option E)) (s : Nat) (v : Array (Option E)) : Nat → Array (Option E) :=
  fun t ↦ if t = s then v else a t

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem getElem!_of_getElem? {α : Type} [Inhabited α] {a : Array α} {p : Nat} {x : α}
    (h : a[p]? = some x) : a[p]! = x := by
  rw [getElem!_eq_getD, h]; rfl

/-- Writing target values is an update. -/
theorem upd_writeAt (F : Nat → Nat → E) (a : Nat → Array (Option E)) (s pos : Nat)
    (src : Array (Option E)) (h : ∀ i < src.size, src[i]! = some (F s (pos + i))) :
    Upd F a (setSide a s (writeAt (a s) pos src)) := by
  intro t
  unfold setSide
  by_cases ht : t = s
  · subst ht
    simp only [↓reduceIte, size_writeAt, true_and]
    intro p
    rw [getElem?_writeAt]
    cases e : (a t)[p]? with
    | none => left; rfl
    | some x =>
      simp only [Option.map_some]
      by_cases hr : pos ≤ p ∧ p < pos + src.size
      · right; rw [ite_t hr, h _ (by omega), show pos + (p - pos) = p by omega]
      · left; rw [ite_f hr]
  · simp only [ht, ↓reduceIte]; exact ⟨trivial, fun _ ↦ Or.inl trivial⟩

theorem done_writeAt (a : Nat → Array (Option E)) (s pos : Nat) (src : Array (Option E)) {i : Nat}
    {v : Option E} (hi : i < src.size) (hp : pos + i < (a s).size) (hv : src[i]! = v) :
    (setSide a s (writeAt (a s) pos src) s)[pos + i]? = some v := by
  simp only [setSide, ↓reduceIte]
  rw [getElem?_writeAt, Array.getElem?_eq_getElem hp, Option.map_some,
    ite_t (show pos ≤ pos + i ∧ pos + i < pos + src.size by omega), show pos + i - pos = i by omega, hv]

/-! ## The products of four -/

theorem target4_congr {f f' : Nat → E} {q : Nat} (h : ∀ j < 4, f (4 * q + j) = f' (4 * q + j)) :
    target4 f q = target4 f' q := by
  unfold target4
  have h0 := h 0 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega)]

theorem target4_shift (f : Nat → E) {pos : Nat} (h : 4 ∣ pos) (r : Nat) :
    target4 f (pos / 4 + r) = target4 (fun i ↦ f (pos + i)) r := by
  obtain ⟨c, rfl⟩ := h
  unfold target4
  rw [show 4 * c / 4 = c by omega]
  simp only [Nat.mul_add, Nat.add_assoc]

theorem target4_ones {f : Nat → E} {q : Nat} (h : ∀ j < 4, f (4 * q + j) = 1) : target4 f q = 1 := by
  rw [target4_congr (f' := fun _ ↦ 1) h]
  simp [target4]

theorem size_of_getElem? {a b : Array (Option E)} {g : Nat → Option E → Option E}
    (h : ∀ p : Nat, a[p]? = b[p]?.map (g p)) : a.size = b.size := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := h a.size
    rw [Array.getElem?_eq_none (le_refl _), Array.getElem?_eq_getElem hl] at this
    simp at this
  · have := h b.size
    rw [Array.getElem?_eq_none (le_refl _), Array.getElem?_eq_getElem hl] at this
    simp at this

theorem LeafBlock.size_fill (lb : LeafBlock) (cols : Array (Array K)) (z0 : Nat) (out : Array (Option E)) :
    (lb.fill z0 out cols).size = out.size :=
  size_of_getElem? (lb.getElem?_fill cols z0 out)

theorem size_productsInto' (cur out : Array (Option E)) : (productsInto cur out).size = out.size :=
  size_productsInto cur out

/-! ## A chunk -/

theorem roundUp16_ge (n : Nat) : n ≤ roundUp16 n := by unfold roundUp16; omega

section

variable (cols : Array (Array K)) (T : Nat → Nat → E) (b blk : LeafBlock)

/-- The leaves of `b`'s rows from `z0`, as a function of the row in the chunk. -/
abbrev chunkLeaf (z0 : Nat) : Nat → E := fun i ↦ b.leafAt cols (z0 + i)

/-- What a chunk needs: `blk` writes `b`'s leaves into the stage `s`, the chunk lies in the block,
everything aligned to sixteen, the stages large enough, and the side's targets `b`'s leaves. -/
structure ChunkHyp (z0 len : Nat) (s s4 s16 : Array (Option E)) : Prop where
  hside : blk.side = b.side
  hoff : blk.offset = b.offset
  hrows : blk.rows = b.rows
  hval : ∀ p < len, z0 + p < b.rows → blk.upd cols (z0 + p) s[p]! = some (b.val cols (z0 + p))
  hin : z0 + len ≤ 2 ^ b.kappa
  halign : 16 ∣ b.offset
  hz0 : 16 ∣ z0
  hlen : 16 ∣ len
  hs : len ≤ s.size
  hs4 : len / 4 ≤ s4.size
  hs16 : len / 16 ≤ s16.size
  htarget : ∀ z < 2 ^ b.kappa, T b.side (b.offset + z) = b.leafAt cols z

variable {cols T b blk} {z0 len : Nat} {s s4 s16 : Array (Option E)}

theorem chunk_leaves (h : ChunkHyp cols T b blk z0 len s s4 s16) {p : Nat} (hp : p < len) :
    (blk.fill z0 (s.extract 0 len) cols)[p]? = some (some (chunkLeaf cols b z0 p)) := by
  have hps : p < s.size := by have := h.hs; omega
  rw [LeafBlock.getElem?_fill, Array.getElem?_extract, ite_t (by omega), Nat.zero_add,
    Array.getElem?_eq_getElem hps, Option.map_some]
  congr 1
  rw [h.hrows]
  simp only [chunkLeaf, LeafBlock.leafAt]
  split
  · rename_i hr
    have := h.hval p hp hr
    rw [getElem!_pos s p hps] at this
    rw [this]
  · rfl

theorem chunk_size (h : ChunkHyp cols T b blk z0 len s s4 s16) :
    (blk.fill z0 (s.extract 0 len) cols).size = len := by
  rw [LeafBlock.size_fill, Array.size_extract]; have := h.hs; omega

/-- `live`: the stage's rows whose tuples are formed. -/
abbrev liveOf (blk : LeafBlock) (z0 len : Nat) : Nat := min (roundUp16 (blk.rows - z0)) len

theorem liveOf_cases (blk : LeafBlock) (z0 len : Nat) :
    liveOf blk z0 len ≤ len ∧ liveOf blk z0 len ≤ roundUp16 (blk.rows - z0) ∧
      (liveOf blk z0 len = len ∨ liveOf blk z0 len = roundUp16 (blk.rows - z0)) :=
  ⟨Nat.min_le_right _ _, Nat.min_le_left _ _, (min_choice _ _).symm.imp id id⟩

theorem prod4_some (a b c d : E) : prod4 (some a) (some b) (some c) (some d) = some (a * b * (c * d)) := rfl

theorem chunk_f4pre (h : ChunkHyp cols T b blk z0 len s s4 s16) {r : Nat}
    (hr : r < liveOf blk z0 len / 4) :
    (productsInto ((blk.fill z0 (s.extract 0 len) cols).extract 0 (liveOf blk z0 len))
      (s4.extract 0 (len / 4)))[r]? = some (some (target4 (chunkLeaf cols b z0) r)) := by
  have hlive : liveOf blk z0 len ≤ len := Nat.min_le_right _ _
  have hr4 : r < s4.size := by have := h.hs4; omega
  rw [getElem?_productsInto, Array.getElem?_extract, ite_t (by have := h.hs4; omega),
    Nat.zero_add, Array.getElem?_eq_getElem hr4, Option.map_some]
  have hsz : ((blk.fill z0 (s.extract 0 len) cols).extract 0 (liveOf blk z0 len)).size =
      liveOf blk z0 len := by
    rw [Array.size_extract, chunk_size h]; omega
  rw [hsz, ite_t hr]
  have e : ∀ j < 4, ((blk.fill z0 (s.extract 0 len) cols).extract 0 (liveOf blk z0 len))[4 * r + j]! =
      some (chunkLeaf cols b z0 (4 * r + j)) := fun j hj ↦ by
    rw [extract_getElem! _ _ _ _ (by omega), Nat.zero_add]
    exact getElem!_of_getElem? (chunk_leaves h (by omega))
  have e0 := e 0 (by omega)
  simp only [Nat.add_zero] at e0
  rw [e0, e 1 (by omega), e 2 (by omega), e 3 (by omega), prod4_some]
  rfl

theorem chunk_f4pre_size (h : ChunkHyp cols T b blk z0 len s s4 s16) :
    (productsInto ((blk.fill z0 (s.extract 0 len) cols).extract 0 (liveOf blk z0 len))
      (s4.extract 0 (len / 4))).size = len / 4 := by
  rw [size_productsInto, Array.size_extract]; have := h.hs4; omega

/-- Past the live rows, every tuple of four is the identity. -/
theorem chunk_ones4 (h : ChunkHyp cols T b blk z0 len s s4 s16) {r : Nat} (hr : r < len / 4)
    (hl : liveOf blk z0 len / 4 ≤ r) : target4 (chunkLeaf cols b z0) r = 1 := by
  have := roundUp16_ge (blk.rows - z0)
  have hrw := h.hrows
  apply target4_ones
  intro j hj
  simp only [chunkLeaf, LeafBlock.leafAt]
  have hc := liveOf_cases blk z0 len
  have h16 : 16 ∣ roundUp16 (blk.rows - z0) := by unfold roundUp16; exact Nat.dvd_mul_left _ _
  rw [ite_f (by omega)]

theorem chunk_f4 (h : ChunkHyp cols T b blk z0 len s s4 s16) {r : Nat} (hr : r < len / 4) :
    (fillOnes (productsInto ((blk.fill z0 (s.extract 0 len) cols).extract 0 (liveOf blk z0 len))
      (s4.extract 0 (len / 4))) (liveOf blk z0 len / 4) (len / 4))[r]? =
      some (some (target4 (chunkLeaf cols b z0) r)) := by
  rw [getElem?_fillOnes]
  by_cases hl : liveOf blk z0 len / 4 ≤ r
  · have hsz := chunk_f4pre_size h
    rw [Array.getElem?_eq_getElem (by omega), Option.map_some, ite_t ⟨hl, hr⟩, chunk_ones4 h hr hl]
  · rw [chunk_f4pre h (by omega), Option.map_some, ite_f (by omega)]

theorem chunk_f16pre (h : ChunkHyp cols T b blk z0 len s s4 s16) {r : Nat}
    (hr : r < liveOf blk z0 len / 16) :
    (productsInto ((productsInto ((blk.fill z0 (s.extract 0 len) cols).extract 0 (liveOf blk z0 len))
      (s4.extract 0 (len / 4))).extract 0 (liveOf blk z0 len / 4)) (s16.extract 0 (len / 16)))[r]? =
      some (some (target4 (target4 (chunkLeaf cols b z0)) r)) := by
  have hlive : liveOf blk z0 len ≤ len := Nat.min_le_right _ _
  have hr16 : r < s16.size := by have := h.hs16; omega
  have hsz := chunk_f4pre_size h
  rw [getElem?_productsInto, Array.getElem?_extract, ite_t (by have := h.hs16; omega),
    Nat.zero_add, Array.getElem?_eq_getElem hr16, Option.map_some]
  rw [Array.size_extract, hsz, ite_t (by omega)]
  have e : ∀ j < 4, ((productsInto ((blk.fill z0 (s.extract 0 len) cols).extract 0 (liveOf blk z0 len))
      (s4.extract 0 (len / 4))).extract 0 (liveOf blk z0 len / 4))[4 * r + j]! =
      some (target4 (chunkLeaf cols b z0) (4 * r + j)) := fun j hj ↦ by
    rw [extract_getElem! _ _ _ _ (by omega), Nat.zero_add]
    exact getElem!_of_getElem? (chunk_f4pre h (by omega))
  have e0 := e 0 (by omega)
  simp only [Nat.add_zero] at e0
  rw [e0, e 1 (by omega), e 2 (by omega), e 3 (by omega), prod4_some]
  rfl

theorem chunk_f16 (h : ChunkHyp cols T b blk z0 len s s4 s16) {r : Nat} (hr : r < len / 16) :
    (fillOnes (productsInto ((productsInto ((blk.fill z0 (s.extract 0 len) cols).extract 0
      (liveOf blk z0 len)) (s4.extract 0 (len / 4))).extract 0 (liveOf blk z0 len / 4))
      (s16.extract 0 (len / 16))) (liveOf blk z0 len / 16) (len / 16))[r]? =
      some (some (target4 (target4 (chunkLeaf cols b z0)) r)) := by
  rw [getElem?_fillOnes]
  by_cases hl : liveOf blk z0 len / 16 ≤ r
  · have hsz : (productsInto ((productsInto ((blk.fill z0 (s.extract 0 len) cols).extract 0
        (liveOf blk z0 len)) (s4.extract 0 (len / 4))).extract 0 (liveOf blk z0 len / 4))
        (s16.extract 0 (len / 16))).size = len / 16 := by
      rw [size_productsInto, Array.size_extract]; have := h.hs16; omega
    rw [Array.getElem?_eq_getElem (by omega), Option.map_some, ite_t ⟨hl, hr⟩]
    congr 2
    symm
    have hc := liveOf_cases blk z0 len
    have h16 : 16 ∣ roundUp16 (blk.rows - z0) := by unfold roundUp16; exact Nat.dvd_mul_left _ _
    have := roundUp16_ge (blk.rows - z0)
    have hrw := h.hrows
    have hl16 := h.hlen
    apply target4_ones
    intro i hi
    apply target4_ones
    intro j hj
    simp only [chunkLeaf, LeafBlock.leafAt]
    rw [ite_f (by omega)]
  · rw [chunk_f16pre h (by omega), Option.map_some, ite_f (by omega)]

end

/-! ## The chunk's writes -/

/-- The targets of the products of four and of sixteen. -/
def F4 (T : Nat → Nat → E) (s q : Nat) : E := target4 (T s) q
def F16 (T : Nat → Nat → E) (s q : Nat) : E := target4 (target4 (T s)) q

section

variable {cols : Array (Array K)} {T : Nat → Nat → E} {b blk : LeafBlock} {z0 len : Nat}
  {s s4 s16 : Array (Option E)}

/-- The stage's leaves, the stage of fours and of sixteens a chunk forms. -/
abbrev leavesOf (cols : Array (Array K)) (blk : LeafBlock) (z0 len : Nat) (s : Array (Option E)) :=
  blk.fill z0 (s.extract 0 len) cols

abbrev f4Of (cols : Array (Array K)) (blk : LeafBlock) (z0 len : Nat) (s s4 : Array (Option E)) :=
  productsInto ((leavesOf cols blk z0 len s).extract 0 (liveOf blk z0 len)) (s4.extract 0 (len / 4))

abbrev f16Of (cols : Array (Array K)) (blk : LeafBlock) (z0 len : Nat) (s s4 s16 : Array (Option E)) :=
  productsInto ((f4Of cols blk z0 len s s4).extract 0 (liveOf blk z0 len / 4)) (s16.extract 0 (len / 16))

theorem chunkBlock_eq (lv : Levels) :
    chunkBlock cols z0 len (lv, s, s4, s16) blk =
      (⟨setSide lv.values blk.side (writeAt (lv.values blk.side) (blk.offset + z0) (leavesOf cols blk z0 len s)),
        setSide lv.fours blk.side (writeAt (lv.fours blk.side) ((blk.offset + z0) / 4)
          (fillOnes (f4Of cols blk z0 len s s4) (liveOf blk z0 len / 4) (len / 4))),
        setSide lv.sixteens blk.side (writeAt (lv.sixteens blk.side) ((blk.offset + z0) / 16)
          (fillOnes (f16Of cols blk z0 len s s4 s16) (liveOf blk z0 len / 16) (len / 16)))⟩,
       writeAt s 0 (leavesOf cols blk z0 len s),
       writeAt s4 0 (fillOnes (f4Of cols blk z0 len s s4) (liveOf blk z0 len / 4) (len / 4)),
       writeAt s16 0 (fillOnes (f16Of cols blk z0 len s s4 s16) (liveOf blk z0 len / 16) (len / 16))) := rfl

theorem t1_link (h : ChunkHyp cols T b blk z0 len s s4 s16) {i : Nat} (hi : i < len) :
    T b.side (b.offset + z0 + i) = chunkLeaf cols b z0 i := by
  rw [Nat.add_assoc]; exact h.htarget _ (by have := h.hin; omega)

theorem t4_link (h : ChunkHyp cols T b blk z0 len s s4 s16) {i : Nat} (hi : i < len / 4) :
    F4 T b.side ((b.offset + z0) / 4 + i) = target4 (chunkLeaf cols b z0) i := by
  have ha := h.halign; have hz := h.hz0
  unfold F4
  rw [target4_shift _ (by omega)]
  exact target4_congr fun j hj ↦ t1_link h (by omega)

theorem t16_link (h : ChunkHyp cols T b blk z0 len s s4 s16) {i : Nat} (hi : i < len / 16) :
    F16 T b.side ((b.offset + z0) / 16 + i) = target4 (target4 (chunkLeaf cols b z0)) i := by
  have ha := h.halign; have hz := h.hz0
  unfold F16
  rw [show (b.offset + z0) / 16 = (b.offset + z0) / 4 / 4 by omega, target4_shift _ (by omega)]
  exact target4_congr fun j hj ↦ by
    have := t4_link h (i := 4 * i + j) (by omega)
    unfold F4 at this
    exact this

theorem chunk_upd (h : ChunkHyp cols T b blk z0 len s s4 s16) (lv : Levels) :
    let r := (chunkBlock cols z0 len (lv, s, s4, s16) blk).1
    Upd T lv.values r.values ∧ Upd (F4 T) lv.fours r.fours ∧ Upd (F16 T) lv.sixteens r.sixteens := by
  rw [chunkBlock_eq]
  have hs := h.hside; have ho := h.hoff
  refine ⟨upd_writeAt _ _ _ _ _ fun i hi ↦ ?_, upd_writeAt _ _ _ _ _ fun i hi ↦ ?_,
    upd_writeAt _ _ _ _ _ fun i hi ↦ ?_⟩
  · rw [chunk_size h] at hi
    rw [getElem!_of_getElem? (chunk_leaves h hi), hs, ho, t1_link h hi]
  · rw [size_fillOnes, chunk_f4pre_size h] at hi
    rw [getElem!_of_getElem? (chunk_f4 h hi), hs, ho, t4_link h hi]
  · have hsz : (f16Of cols blk z0 len s s4 s16).size = len / 16 := by
      rw [size_productsInto, Array.size_extract]; have := h.hs16; omega
    rw [size_fillOnes, hsz] at hi
    rw [getElem!_of_getElem? (chunk_f16 h hi), hs, ho, t16_link h hi]

theorem chunk_stage (h : ChunkHyp cols T b blk z0 len s s4 s16) (lv : Levels) :
    let r := (chunkBlock cols z0 len (lv, s, s4, s16) blk).2
    r.1.size = s.size ∧ r.2.1.size = s4.size ∧ r.2.2.size = s16.size ∧
      ∀ p < len, r.1[p]? = some (some (b.leafAt cols (z0 + p))) := by
  rw [chunkBlock_eq]
  refine ⟨size_writeAt _ _ _, size_writeAt _ _ _, size_writeAt _ _ _, fun p hp ↦ ?_⟩
  have := done_writeAt (fun _ ↦ s) 0 0 (leavesOf cols blk z0 len s) (i := p) (by rw [chunk_size h]; exact hp)
    (by have := h.hs; show 0 + p < s.size; omega) (getElem!_of_getElem? (chunk_leaves h hp))
  simpa [setSide] using this

/-- **A chunk's writes**: the side's leaves, fours and sixteens over the chunk hold their targets. -/
theorem chunk_done (h : ChunkHyp cols T b blk z0 len s s4 s16) (lv : Levels) :
    let r := (chunkBlock cols z0 len (lv, s, s4, s16) blk).1
    (∀ p < len, b.offset + z0 + p < (lv.values b.side).size →
      (r.values b.side)[b.offset + z0 + p]? = some (some (T b.side (b.offset + z0 + p)))) ∧
    (∀ q < len / 4, (b.offset + z0) / 4 + q < (lv.fours b.side).size →
      (r.fours b.side)[(b.offset + z0) / 4 + q]? = some (some (F4 T b.side ((b.offset + z0) / 4 + q)))) ∧
    (∀ q < len / 16, (b.offset + z0) / 16 + q < (lv.sixteens b.side).size →
      (r.sixteens b.side)[(b.offset + z0) / 16 + q]? =
        some (some (F16 T b.side ((b.offset + z0) / 16 + q)))) := by
  rw [chunkBlock_eq]
  have hs := h.hside; have ho := h.hoff
  simp only [hs, ho]
  refine ⟨fun p hp hlt ↦ ?_, fun q hq hlt ↦ ?_, fun q hq hlt ↦ ?_⟩
  · rw [done_writeAt _ _ _ _ (by rw [chunk_size h]; exact hp) hlt
      (getElem!_of_getElem? (chunk_leaves h hp)), t1_link h hp]
  · rw [done_writeAt _ _ _ _ (by rw [size_fillOnes, chunk_f4pre_size h]; exact hq) hlt
      (getElem!_of_getElem? (chunk_f4 h hq)), t4_link h hq]
  · have hsz : (f16Of cols blk z0 len s s4 s16).size = len / 16 := by
      rw [size_productsInto, Array.size_extract]; have := h.hs16; omega
    rw [done_writeAt _ _ _ _ (by rw [size_fillOnes, hsz]; exact hq) hlt
      (getElem!_of_getElem? (chunk_f16 h hq)), t16_link h hq]

end

end ProverAsm.Model.Bus.Leaves

end
