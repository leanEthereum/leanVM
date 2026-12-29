module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Contract.Bus.LayoutDrop
public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
public import ProverX64V3Clmul.Shim.Start

/-!
# What the drop of a `Layout` reads

`CoordsR`, `VecR` and `BlocksR` relate a value in memory to its heap blocks, in the order of the drop. They state only
what the drop reads: each coordinate's tag, compared with `6`, and each `Vec`'s header. `congr`: the relations hold in
each memory that agrees on the value's own bytes and on its blocks. `coordsR_of`, `blocksVecR_of`: they follow from
`layout_of`'s contract form (`LCoordsAt`, `LBlocksVecAt`), with the blocks of `Contract/Bus/LayoutDrop.lean`.
-/

namespace ProverX64V3Clmul.DropGlue.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt VecAt)
open ProverAsm.Contract.Bus.Callees (LCoordAt LCoordsAt LBlocksVecAt)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverX64V3Clmul.Shim.Drop (Blk add_add_ofNat wordOf_eq_of)
open ProverX64V3Clmul.Shim.Drop.Trace (wordOf_of_usizeAt)

@[expose] public section

mutual

/-- The `Coord` `c` at `a`, as the drop reads it: its tag is at least `6` exactly for a `sum`, whose `Vec` follows. -/
def CoordR (d : DataMem) : BitVec 64 → Coord → List Blk → Prop
  | a, .sum cs, bl => 6 ≤ wordOf d a 4 ∧ fieldOf d (off a 8) 2 = cs.length ∧ cs.length ≤ fieldOf d (off a 8) 0 ∧
      ∃ kids, bl = kids ++ vecBuf d 32 (off a 8) ∧ CoordsR d (bufOf d (off a 8)) cs kids
  | a, _, bl => wordOf d a 4 < 6 ∧ bl = []

/-- The `Coord`s `cs` from `p`, 32 bytes each. -/
def CoordsR (d : DataMem) : BitVec 64 → List Coord → List Blk → Prop
  | _, [], bl => bl = []
  | p, c :: cs, bl => ∃ b1 b2, bl = b1 ++ b2 ∧ CoordR d p c b1 ∧ CoordsR d (off p 32) cs b2

end

/-- The `Vec<Coord>` at `v`: its length within its capacity, its elements in its buffer, which the drop frees last. -/
def VecR (d : DataMem) (v : BitVec 64) (cs : List Coord) (bl : List Blk) : Prop :=
  fieldOf d v 2 = cs.length ∧ cs.length ≤ fieldOf d v 0 ∧
    ∃ kids, bl = kids ++ vecBuf d 32 v ∧ CoordsR d (bufOf d v) cs kids

/-- The `Block`s `bs` from `p`, 40 bytes each, their `Vec<Coord>` first. -/
def BlocksR (d : DataMem) : BitVec 64 → List Block → List Blk → Prop
  | _, [], bl => bl = []
  | p, b :: bs, bl => ∃ b1 b2, bl = b1 ++ b2 ∧ VecR d p b.coords b1 ∧ BlocksR d (off p 40) bs b2

/-- The `Vec<Block>` at `v`. -/
def BlocksVecR (d : DataMem) (v : BitVec 64) (bs : List Block) (bl : List Blk) : Prop :=
  fieldOf d v 2 = bs.length ∧ bs.length ≤ fieldOf d v 0 ∧
    ∃ kids, bl = kids ++ vecBuf d 40 v ∧ BlocksR d (bufOf d v) bs kids

/-- Two memories agree on the bytes of the blocks `bl`. -/
abbrev SameIn (bl : List Blk) (d d' : DataMem) : Prop :=
  ∀ b ∈ bl, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)

end

public section

/-- `CoordR` of a `sum` is its `Vec`'s `VecR`, with the tag. -/
theorem coordR_sum {d : DataMem} {a : BitVec 64} {cs : List Coord} {bl : List Blk} :
    CoordR d a (.sum cs) bl ↔ 6 ≤ wordOf d a 4 ∧ VecR d (off a 8) cs bl := by
  simp only [CoordR, VecR]

/-- A field of a `Vec` header, the same in two memories that agree on its 24 bytes. -/
theorem fieldOf_same {d d' : DataMem} {v : BitVec 64}
    (h : ∀ i < 24, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i)) {k : Nat} (hk : k < 3) :
    fieldOf d' v k = fieldOf d v k :=
  wordOf_eq_of fun i hi ↦ by rw [add_add_ofNat]; exact h _ (by omega)

/-- The same `Vec` header in two memories that agree on it. -/
theorem vec_same {d d' : DataMem} {v : BitVec 64}
    (h : ∀ i < 24, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i)) :
    bufOf d' v = bufOf d v ∧ ∀ size, vecBuf d' size v = vecBuf d size v := by
  have hb : bufOf d' v = bufOf d v := congrArg _ (fieldOf_same h (by decide))
  exact ⟨hb, fun size ↦ by rw [vecBuf, vecBuf, hb, fieldOf_same h (by decide)]⟩

/-- The elements of a `Vec` lie in its block. -/
theorem elems_same {d d' : DataMem} {v : BitVec 64} {size n : Nat} (hn : n ≤ fieldOf d v 0)
    (h : SameIn (vecBuf d size v) d d') :
    ∀ i < size * n, d'.get? (bufOf d v + BitVec.ofNat 64 i) = d.get? (bufOf d v + BitVec.ofNat 64 i) := by
  intro i hi
  by_cases h0 : fieldOf d v 0 = 0
  · have hn0 : n = 0 := by omega
    rw [hn0] at hi
    exact absurd hi (Nat.not_lt_zero _)
  · refine h (bufOf d v, size * fieldOf d v 0) ?_ i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hn))
    rw [vecBuf, ite_eq_right h0]
    exact List.mem_singleton_self _

mutual

/-- **`CoordR` in a memory that agrees on the coordinate's 32 bytes and on its blocks.** -/
theorem CoordR.congr {d d' : DataMem} : ∀ (c : Coord) {a : BitVec 64} {bl : List Blk}, CoordR d a c bl →
    (∀ i < 32, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → SameIn bl d d' → CoordR d' a c bl
  | .sum cs, a, bl, h, ha, hb => by
    simp only [CoordR] at h ⊢
    obtain ⟨h1, h2, h3, kids, rfl, h4⟩ := h
    have hv : ∀ i < 24, d'.get? (off a 8 + BitVec.ofNat 64 i) = d.get? (off a 8 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [off, add_add_ofNat]; exact ha _ (by omega)
    obtain ⟨e1, e2⟩ := vec_same hv
    refine ⟨?_, (fieldOf_same hv (by decide)).trans h2, by rw [fieldOf_same hv (by decide)]; exact h3, kids,
      by rw [e2], ?_⟩
    · rw [wordOf_eq_of (d := d') (d' := d) fun i hi ↦ ha i (by omega)]; exact h1
    · rw [e1]
      exact CoordsR.congr cs h4 (elems_same h3 fun b hb' ↦ hb b (List.mem_append_right _ hb'))
        fun b hb' ↦ hb b (List.mem_append_left _ hb')
  | .const _, a, _, h, ha, _ | .col _, a, _, h, ha, _ | .scaled _ _, a, _, h, ha, _ | .prod _ _ _, a, _, h, ha, _
  | .index, a, _, h, ha, _ | .pub _, a, _, h, ha, _ => by
    simp only [CoordR] at h ⊢
    rw [wordOf_eq_of (d := d') (d' := d) fun i hi ↦ ha i (by omega)]
    exact h

/-- **`CoordsR` in a memory that agrees on the elements' bytes and on their blocks.** -/
theorem CoordsR.congr {d d' : DataMem} : ∀ (cs : List Coord) {p : BitVec 64} {bl : List Blk}, CoordsR d p cs bl →
    (∀ i < 32 * cs.length, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) → SameIn bl d d' →
    CoordsR d' p cs bl
  | [], _, _, h, _, _ => by simpa only [CoordsR] using h
  | c :: cs, p, bl, h, hp, hb => by
    simp only [CoordsR] at h ⊢
    simp only [List.length_cons] at hp
    obtain ⟨b1, b2, rfl, h1, h2⟩ := h
    exact ⟨b1, b2, rfl, CoordR.congr c h1 (fun i hi ↦ hp i (by omega)) fun b hb' ↦ hb b (List.mem_append_left _ hb'),
      CoordsR.congr cs h2 (fun i hi ↦ by rw [off, add_add_ofNat]; exact hp _ (by omega))
        fun b hb' ↦ hb b (List.mem_append_right _ hb')⟩

end

/-- **`VecR` in a memory that agrees on the header and on the blocks.** -/
theorem VecR.congr {d d' : DataMem} {v : BitVec 64} {cs : List Coord} {bl : List Blk} (h : VecR d v cs bl)
    (hv : ∀ i < 24, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i)) (hb : SameIn bl d d') :
    VecR d' v cs bl := by
  obtain ⟨h2, h3, kids, rfl, h4⟩ := h
  obtain ⟨e1, e2⟩ := vec_same hv
  refine ⟨(fieldOf_same hv (by decide)).trans h2, by rw [fieldOf_same hv (by decide)]; exact h3, kids, by rw [e2], ?_⟩
  rw [e1]
  exact CoordsR.congr cs h4 (elems_same h3 fun b hb' ↦ hb b (List.mem_append_right _ hb'))
    fun b hb' ↦ hb b (List.mem_append_left _ hb')

/-! ## From `layout_of`'s contract form -/

/-- A small tag in a word is its low four bytes. -/
theorem tag_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) (hn : n < 2 ^ 32) : wordOf d a 4 = n := by
  rw [ProverX64V3Clmul.Shim.wordOf_four, wordOf_of_usizeAt h, Nat.mod_eq_of_lt hn]

/-- What `VecAt` says of the fields. -/
theorem vec_of {d : DataMem} {v p : BitVec 64} {n : Nat} (h : VecAt d v p n) :
    fieldOf d v 2 = n ∧ n ≤ fieldOf d v 0 ∧ bufOf d v = p := by
  obtain ⟨cap, h0, h1, h2, hle, -⟩ := h
  have e0 : fieldOf d v 0 = cap := by
    rw [fieldOf, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wordOf_of_usizeAt h0
  refine ⟨wordOf_of_usizeAt h2, by rw [e0]; exact hle, ?_⟩
  rw [bufOf, show fieldOf d v 1 = p.toNat from wordOf_of_usizeAt h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

mutual

theorem coordR_of {d : DataMem} : ∀ (c : Coord) {a : BitVec 64}, LCoordAt d a c → CoordR d a c (coordBlocks d a c)
  | .sum cs, a, h => by
    simp only [LCoordAt] at h
    obtain ⟨ht, p, hv, hc⟩ := h
    obtain ⟨e2, e0, e1⟩ := vec_of hv
    simp only [CoordR, coordBlocks]
    exact ⟨(tag_of ht (by decide)).ge, e2, e0, _, rfl, by rw [e1]; exact coordsR_of cs hc⟩
  | .const _, a, h => by
    simp only [LCoordAt] at h
    simp only [CoordR, coordBlocks, tag_of h.1 (by decide), and_true]
    decide
  | .col _, a, h => by
    simp only [LCoordAt] at h
    simp only [CoordR, coordBlocks, tag_of h.1 (by decide), and_true]
    decide
  | .scaled _ _, a, h => by
    simp only [LCoordAt] at h
    simp only [CoordR, coordBlocks, tag_of h.1 (by decide), and_true]
    decide
  | .prod _ _ _, a, h => by
    simp only [LCoordAt] at h
    simp only [CoordR, coordBlocks, tag_of h.1 (by decide), and_true]
    decide
  | .index, a, h => by
    simp only [LCoordAt] at h
    simp only [CoordR, coordBlocks, tag_of h (by decide), and_true]
    decide
  | .pub _, a, h => by
    simp only [LCoordAt] at h
    simp only [CoordR, coordBlocks, tag_of h.1 (by decide), and_true]
    decide

theorem coordsR_of {d : DataMem} : ∀ (cs : List Coord) {p : BitVec 64}, LCoordsAt d p cs →
    CoordsR d p cs (coordsBlocks d p cs)
  | [], _, _ => by simp only [CoordsR, coordsBlocks]
  | c :: cs, p, h => by
    simp only [LCoordsAt] at h
    simp only [CoordsR, coordsBlocks]
    exact ⟨_, _, rfl, coordR_of c h.1, coordsR_of cs h.2⟩

end

/-- The `Vec<Coord>` of the contract form, as the drop reads it. -/
theorem vecR_of {d : DataMem} {v q : BitVec 64} {cs : List Coord} (hv : VecAt d v q cs.length) (hc : LCoordsAt d q cs) :
    VecR d v cs (coordsVecBlocks d v cs) := by
  obtain ⟨e2, e0, e1⟩ := vec_of hv
  exact ⟨e2, e0, _, rfl, by rw [e1]; exact coordsR_of cs hc⟩

/-- The blocks from `p`. -/
theorem blocksR_of {d : DataMem} : ∀ (bs : List Block) {p : BitVec 64},
    (∀ i (h : i < bs.length), ∃ q, VecAt d (off p (40 * i)) q bs[i].coords.length ∧ LCoordsAt d q bs[i].coords) →
    BlocksR d p bs (blocksBlocks d p bs)
  | [], _, _ => rfl
  | b :: bs, p, h => by
    obtain ⟨q, hv, hc⟩ := h 0 (Nat.succ_pos _)
    have e0 : off p (40 * 0) = p := BitVec.add_zero p
    rw [e0] at hv
    refine ⟨_, _, rfl, vecR_of hv hc, blocksR_of bs fun i hi ↦ ?_⟩
    have := h (i + 1) (Nat.succ_lt_succ hi)
    rw [show off p (40 * (i + 1)) = off (off p 40) (40 * i) by rw [off, off, add_add_ofNat]; congr 2; omega] at this
    exact this

/-- **The `Vec<Block>` of the contract form**, as the drop reads it. -/
theorem blocksVecR_of {d : DataMem} {a : BitVec 64} {bs : List Block} (h : LBlocksVecAt d a bs) :
    BlocksVecR d a bs (blocksVecBlocks d a bs) := by
  obtain ⟨p, hv, hb⟩ := h
  obtain ⟨e2, e0, e1⟩ := vec_of hv
  exact ⟨e2, e0, _, rfl, by rw [e1]; exact blocksR_of bs fun i hi ↦ (hb i hi).1⟩

end

end ProverX64V3Clmul.DropGlue.Layout
