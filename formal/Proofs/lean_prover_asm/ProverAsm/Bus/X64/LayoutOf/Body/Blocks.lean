module

public import ProverAsm.Bus.X64.LayoutOf.Body.Held
public import ProverAsm.Bus.X64.Kit
public import ProverX64V3Clmul.DropGlue.Layout.Shape
import ProverAsm.Heavy

/-!
# `Block`s in memory

`BlksAt d a bs hb`: the `leaf::Block`s `bs` lie from `a`, 40 bytes each, and their heap blocks are `hb`, in the order of
the drop.

- `BlksAt.move`: the bytes copied to another address, as `grow_one` copies them, and the heap blocks left as they were;
- `blksAt_append`: one block more, as a push adds it;
- `BlksAt.vec`: the `Vec` that holds them, in the form of `layout_of`'s contract.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt VecAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Bus.Callees (LCoordAt LCoordsAt LBlocksVecAt)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverX64V3Clmul.DropGlue.Layout (vec_of)
open ProverX64V3Clmul.Shim.Drop.Trace (wordOf_of_usizeAt)
open LeanVM.Parameters (K)

@[expose] public section

/-- The `Block` `b` at `a`, its heap blocks `hb`. -/
def BlkAt (d : DataMem) (a : BitVec 64) (b : Block) (hb : List Blk) : Prop :=
  ∃ q, VecAt d a q b.coords.length ∧ LCoordsAt d q b.coords ∧ UsizeAt d (off a 24) b.kappa ∧ UsizeAt d
      (off a 32) b.rows ∧
    coordsVecBlocks d a b.coords = hb

/-- The `Block`s `bs` from `a`, their heap blocks `hb`. -/
def BlksAt (d : DataMem) : BitVec 64 → List Block → List Blk → Prop
  | _, [], hb => hb = []
  | a, b :: bs, hb => ∃ h1 h2, hb = h1 ++ h2 ∧ BlkAt d a b h1 ∧ BlksAt d (off a 40) bs h2

/-- The bytes `n` from `a'` in `d'` are those from `a` in `d`. -/
def Same (d d' : DataMem) (a a' : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

/-- A coordinate that is no `sum`. -/
def flatC : Coord → Bool
  | .sum _ => false
  | _ => true

end

public section

variable {d d' : DataMem} {a a' : BitVec 64}

theorem off_off (a : BitVec 64) (o i : Nat) : off (off a o) i = off a (o + i) := by
  rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem Same.shift {n o m : Nat} (h : Same d d' a a' n) (hm : o + m ≤ n) : Same d d' (off a o) (off a' o) m :=
    fun i hi ↦ by
  have := h (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this

theorem Same.bytes {n : Nat} {bs : List UInt8} (h : Same d d' a a' n) (hb : BytesAt d a bs) (hn : bs.length ≤ n) :
    BytesAt d' a' bs := fun i hi ↦ (h i (by omega)).trans (hb i hi)

theorem Same.usize {n v : Nat} (h : Same d d' a a' n) (hn : 8 ≤ n) (hv : UsizeAt d a v) : UsizeAt d' a' v :=
  ⟨hv.1, h.bytes hv.2 hn⟩

/-- A `Vec`'s header moved. -/
theorem Same.vec {q : BitVec 64} {n : Nat} (h : Same d d' a a' 24) (hv : VecAt d a q n) :
    VecAt d' a' q n ∧ ∀ size, vecBuf d' size a' = vecBuf d size a := by
  obtain ⟨cap, h0, h1, h2, hr⟩ := hv
  have h0' := h.usize (by decide) h0
  have h1' := (h.shift (o := 8) (m := 8) (by decide)).usize (by decide) h1
  have hv' : VecAt d' a' q n := ⟨cap, h0', h1', (h.shift (o := 16) (m := 8) (by decide)).usize (by decide) h2, hr⟩
  have hv : VecAt d a q n := ⟨cap, h0, h1, h2, hr⟩
  have hz : ∀ (d : DataMem) (a : BitVec 64), UsizeAt d a cap → fieldOf d a 0 = cap := fun d a h ↦ by
    rw [fieldOf, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wordOf_of_usizeAt h
  refine ⟨hv', fun size ↦ ?_⟩
  unfold vecBuf
  rw [hz _ _ h0, hz _ _ h0', (vec_of hv).2.2, (vec_of hv').2.2]

/-- The buffer of a `Vec` that is not empty. -/
theorem vecBuf_mem {q : BitVec 64} {n size : Nat} (hv : VecAt d a q n) (hn : 0 < n) :
    ∃ cap, n ≤ cap ∧ vecBuf d size a = [(q, size * cap)] := by
  obtain ⟨-, h1, h2⟩ := vec_of hv
  refine ⟨_, h1, ?_⟩
  unfold vecBuf
  rw [ite_eq_right (by omega), h2]

theorem same_of_buf {bl : List Blk} {q : BitVec 64} {n m : Nat} (h : ∀ x, InRegions bl x → d'.get? x = d.get? x)
    (hb : (q, n) ∈ bl) (hm : m ≤ n) : Same d d' q q m :=
  fun _ hi ↦ h _ ⟨_, hb, inRange_base (Nat.lt_of_lt_of_le hi hm)⟩

mutual

/-- **A `Coord` moved**, its heap blocks as they were. -/
theorem coord_move {d d' : DataMem} : ∀ (c : Coord) {a a' : BitVec 64}, LCoordAt d a c → Same d d' a a' 32 →
    (∀ x, InRegions (coordBlocks d a c) x → d'.get? x = d.get? x) →
    LCoordAt d' a' c ∧ coordBlocks d' a' c = coordBlocks d a c
  | .sum cs, a, a', h, hs, hb => by
    simp only [LCoordAt, coordBlocks] at h hb ⊢
    obtain ⟨ht, p, hv, hc⟩ := h
    obtain ⟨hv', hbuf⟩ := (hs.shift (o := 8) (m := 24) (by decide)).vec hv
    rw [(vec_of hv).2.2] at hb ⊢
    rw [(vec_of hv').2.2, hbuf]
    have hp : Same d d' p p (32 * cs.length) := by
      rcases Nat.eq_zero_or_pos cs.length with h0 | h0
      · intro i hi
        omega
      · obtain ⟨cap, hle, he⟩ := vecBuf_mem (size := 32) hv h0
        exact same_of_buf hb (List.mem_append_right _ (by rw [he]; exact List.mem_singleton_self _)) (by omega)
    obtain ⟨h1, h2⟩ := coords_move cs hc hp fun x hx ↦ hb x (inRegions_append.mpr (.inl hx))
    exact ⟨⟨hs.usize (by decide) ht, p, hv', h1⟩, by rw [h2]⟩
  | .const _, a, a', h, hs, _ => by
    simp only [LCoordAt, coordBlocks, and_true] at h ⊢
    exact ⟨hs.usize (by decide) h.1, (hs.shift (o := 8) (m := 8) (by decide)).bytes h.2 (Nat.le_refl 8)⟩
  | .col _, a, a', h, hs, _ => by
    simp only [LCoordAt, coordBlocks, and_true] at h ⊢
    exact ⟨hs.usize (by decide) h.1, (hs.shift (o := 8) (m := 8) (by decide)).usize (by decide) h.2⟩
  | .scaled _ _, a, a', h, hs, _ => by
    simp only [LCoordAt, coordBlocks, and_true] at h ⊢
    exact ⟨hs.usize (by decide) h.1, (hs.shift (o := 8) (m := 8) (by decide)).usize (by decide) h.2.1,
      (hs.shift (o := 16) (m := 8) (by decide)).bytes h.2.2 (Nat.le_refl 8)⟩
  | .prod _ _ _, a, a', h, hs, _ => by
    simp only [LCoordAt, coordBlocks, and_true] at h ⊢
    exact ⟨hs.usize (by decide) h.1, (hs.shift (o := 8) (m := 8) (by decide)).usize (by decide) h.2.1,
      (hs.shift (o := 16) (m := 8) (by decide)).usize (by decide) h.2.2.1,
      (hs.shift (o := 24) (m := 8) (by decide)).bytes h.2.2.2 (Nat.le_refl 8)⟩
  | .index, a, a', h, hs, _ => by
    simp only [LCoordAt, coordBlocks, and_true] at h ⊢
    exact hs.usize (by decide) h
  | .pub _, a, a', h, hs, _ => by
    simp only [LCoordAt, coordBlocks, and_true] at h ⊢
    exact ⟨hs.usize (by decide) h.1, (hs.shift (o := 8) (m := 8) (by decide)).usize (by decide) h.2⟩

/-- **`Coord`s moved.** -/
theorem coords_move {d d' : DataMem} : ∀ (cs : List Coord) {a a' : BitVec 64}, LCoordsAt d a cs →
    Same d d' a a' (32 * cs.length) → (∀ x, InRegions (coordsBlocks d a cs) x → d'.get? x = d.get? x) →
    LCoordsAt d' a' cs ∧ coordsBlocks d' a' cs = coordsBlocks d a cs
  | [], _, _, _, _, _ => by simp only [LCoordsAt, coordsBlocks, and_self]
  | c :: cs, a, a', h, hs, hb => by
    simp only [LCoordsAt, coordsBlocks, List.length_cons] at h hs hb ⊢
    obtain ⟨h1, h2⟩ := coord_move c h.1 (fun i hi ↦ hs i (by omega)) fun x hx ↦ hb x (inRegions_append.mpr (.inl hx))
    obtain ⟨h3, h4⟩ := coords_move cs h.2 (hs.shift (by omega)) fun x hx ↦ hb x (inRegions_append.mpr (.inr hx))
    exact ⟨⟨h1, h3⟩, by rw [h2, h4]⟩

end

theorem BlkAt.move {b : Block} {hb : List Blk} (h : BlkAt d a b hb) (hs : Same d d' a a' 40)
    (hx : ∀ x, InRegions hb x → d'.get? x = d.get? x) : BlkAt d' a' b hb := by
  obtain ⟨q, hv, hc, h1, h2, rfl⟩ := h
  unfold coordsVecBlocks at hx
  have h24 : Same d d' a a' 24 := fun i hi ↦ hs i (by omega)
  obtain ⟨hv', hbuf⟩ := h24.vec hv
  rw [(vec_of hv).2.2] at hx
  have hp : Same d d' q q (32 * b.coords.length) := by
    rcases Nat.eq_zero_or_pos b.coords.length with h0 | h0
    · intro i hi
      omega
    · obtain ⟨cap, hle, he⟩ := vecBuf_mem (size := 32) hv h0
      exact same_of_buf hx (List.mem_append_right _ (by rw [he]; exact List.mem_singleton_self _)) (by omega)
  obtain ⟨h3, h4⟩ := coords_move _ hc hp fun x hx' ↦ hx x (inRegions_append.mpr (.inl hx'))
  refine ⟨q, hv', h3, (hs.shift (o := 24) (m := 8) (by decide)).usize (by decide) h1,
    (hs.shift (o := 32) (m := 8) (by decide)).usize (by decide) h2, ?_⟩
  unfold coordsVecBlocks
  rw [(vec_of hv).2.2, (vec_of hv').2.2, hbuf, h4]

/-- **`Block`s moved**, their heap blocks as they were. -/
theorem BlksAt.move : ∀ {bs : List Block} {a a' : BitVec 64} {hb : List Blk}, BlksAt d a bs hb →
    Same d d' a a' (40 * bs.length) → (∀ x, InRegions hb x → d'.get? x = d.get? x) → BlksAt d' a' bs hb
  | [], _, _, _, h, _, _ => h
  | b :: bs, a, a', _, ⟨h1, h2, rfl, h3, h4⟩, hs, hx => by
    rw [List.length_cons] at hs
    exact ⟨h1, h2, rfl, h3.move (fun i hi ↦ hs i (by omega)) fun x h ↦ hx x (inRegions_append.mpr (.inl h)),
      h4.move (hs.shift (by omega)) fun x h ↦ hx x (inRegions_append.mpr (.inr h))⟩

/-- **More blocks at the end.** -/
theorem blksAt_append {bs' : List Block} {hb' : List Blk} : ∀ {bs : List Block} {a : BitVec 64} {hb : List Blk},
    BlksAt d a bs hb → BlksAt d (off a (40 * bs.length)) bs' hb' → BlksAt d a (bs ++ bs') (hb ++ hb')
  | [], a, _, h, h' => by
    rw [show off a (40 * ([] : List Block).length) = a from BitVec.add_zero a] at h'
    rw [show _ = [] from h]
    exact h'
  | b :: bs, a, _, ⟨h1, h2, rfl, h3, h4⟩, h' => by
    refine ⟨h1, h2 ++ hb', List.append_assoc .., h3, blksAt_append h4 ?_⟩
    rw [off_off, show 40 + 40 * bs.length = 40 * (b :: bs).length by rw [List.length_cons]; omega]
    exact h'

theorem blksAt_one {b : Block} {hb : List Blk} (h : BlkAt d a b hb) : BlksAt d a [b] hb :=
  ⟨hb, [], (List.append_nil _).symm, h, rfl⟩

theorem BlksAt.blocks : ∀ {bs : List Block} {a : BitVec 64} {hb : List Blk}, BlksAt d a bs hb →
    blocksBlocks d a bs = hb ∧ ∀ i (h : i < bs.length),
      (∃ q, VecAt d (off a (40 * i)) q bs[i].coords.length ∧ LCoordsAt d q bs[i].coords) ∧
        UsizeAt d (off a (40 * i + 24)) bs[i].kappa ∧ UsizeAt d (off a (40 * i + 32)) bs[i].rows
  | [], _, _, h => ⟨Eq.symm h, fun i h ↦ absurd h (Nat.not_lt_zero i)⟩
  | b :: bs, a, _, ⟨h1, h2, rfl, ⟨q, hv, hc, h3, h4, h5⟩, h6⟩ => by
    obtain ⟨h7, h8⟩ := h6.blocks
    refine ⟨by rw [blocksBlocks, h5, h7], fun i hi ↦ ?_⟩
    match i with
    | 0 => exact ⟨⟨q, by rw [show off a (40 * 0) = a from BitVec.add_zero a]; exact hv, hc⟩, h3, h4⟩
    | i + 1 =>
      have := h8 i (Nat.lt_of_succ_lt_succ hi)
      simp only [off_off] at this
      rw [show 40 * (i + 1) = 40 + 40 * i by omega, Nat.add_assoc, Nat.add_assoc]
      exact this

/-- **The `Vec` that holds the blocks**, its capacity `c`. -/
theorem BlksAt.vec {p : BitVec 64} {bs : List Block} {hb : List Blk} {c : Nat} (h : BlksAt d p bs hb)
    (h0 : UsizeAt d a c) (h1 : UsizeAt d (off a 8) p.toNat) (h2 : UsizeAt d (off a 16) bs.length) (hc : bs.length ≤ c)
    (hc0 : c ≠ 0) (hc' : c < 2 ^ 63) (hp : p ≠ 0) (hal : p.toNat % 8 = 0) :
    LBlocksVecAt d a bs ∧ blocksVecBlocks d a bs = hb ++ [(p, 40 * c)] := by
  have hv : VecAt d a p bs.length := ⟨c, h0, h1, h2, hc, hc', hp, hal⟩
  obtain ⟨h3, h4⟩ := h.blocks
  refine ⟨⟨p, hv, h4⟩, ?_⟩
  have hz : fieldOf d a 0 = c := by
    rw [fieldOf, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wordOf_of_usizeAt h0
  unfold blocksVecBlocks vecBuf
  rw [(vec_of hv).2.2, h3, hz, ite_eq_right hc0]

theorem coordsBlocks_flat : ∀ {cs : List Coord} {a : BitVec 64}, cs.all flatC = true → coordsBlocks d a cs = []
  | [], _, _ => by simp only [coordsBlocks]
  | c :: cs, a, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [coordsBlocks, coordsBlocks_flat h.2, List.append_nil]
    cases c <;> first | (simp only [coordBlocks]; done) | exact absurd h.1 Bool.false_ne_true

/-- The coordinates by their places. -/
theorem lcoordsAt_of : ∀ {cs : List Coord} {a : BitVec 64},
    (∀ i (h : i < cs.length), LCoordAt d (off a (32 * i)) cs[i]) → LCoordsAt d a cs
  | [], _, _ => by simp only [LCoordsAt]
  | c :: cs, a, h => by
    simp only [LCoordsAt]
    refine ⟨?_, lcoordsAt_of fun i hi ↦ ?_⟩
    · have := h 0 (Nat.succ_pos _)
      rwa [show off a (32 * 0) = a from BitVec.add_zero a] at this
    · have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [off_off, show 32 + 32 * i = 32 * (i + 1) by omega]
      exact this

/-- **A `Block` from its five words**, its coordinates no `sum`s. -/
theorem blkAt_flat {b : Block} {q : BitVec 64} {c : Nat} (h0 : UsizeAt d a c) (h1 : UsizeAt d (off a 8) q.toNat)
    (h2 : UsizeAt d (off a 16) b.coords.length) (h3 : UsizeAt d (off a 24) b.kappa) (h4 : UsizeAt d (off a 32) b.rows)
    (hc : b.coords.length ≤ c) (hc0 : c ≠ 0) (hc' : c < 2 ^ 63) (hq : q ≠ 0) (hal : q.toNat % 8 = 0)
    (hf : b.coords.all flatC = true) (hco : LCoordsAt d q b.coords) : BlkAt d a b [(q, 32 * c)] := by
  have hv : VecAt d a q b.coords.length := ⟨c, h0, h1, h2, hc, hc', hq, hal⟩
  refine ⟨q, hv, hco, h3, h4, ?_⟩
  have hz : fieldOf d a 0 = c := by
    rw [fieldOf, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wordOf_of_usizeAt h0
  unfold coordsVecBlocks vecBuf
  rw [(vec_of hv).2.2, coordsBlocks_flat hf, hz, ite_eq_right hc0, List.nil_append]

/-- A `Const` from its two words. -/
theorem constAt {v : K} {n : Nat} (h0 : UsizeAt d a 0) (h1 : UsizeAt d (off a 8) n) (hv : v.lane = n.toUInt64) :
    LCoordAt d a (.const v) := by
  simp only [LCoordAt]
  refine ⟨h0, ?_⟩
  unfold K.toBytes
  rw [hv]
  exact h1.2

theorem colAt {n : Nat} (h0 : UsizeAt d a 1) (h1 : UsizeAt d (off a 8) n) : LCoordAt d a (.col n) := by
  simp only [LCoordAt]
  exact ⟨h0, h1⟩

theorem indexAt (h0 : UsizeAt d a 4) : LCoordAt d a .index := by
  simp only [LCoordAt]
  exact h0

theorem pubAt {n : Nat} (h0 : UsizeAt d a 5) (h1 : UsizeAt d (off a 8) n) : LCoordAt d a (.pub n) := by
  simp only [LCoordAt]
  exact ⟨h0, h1⟩

end

#guard_axioms BlksAt.move
#guard_axioms BlksAt.vec
#guard_axioms blkAt_flat

end ProverAsm.Bus.X64.LayoutOf.Body
