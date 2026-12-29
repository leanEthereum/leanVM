module

public import ProverAsm.Bus.X64.LayoutOf.Body.Blocks
import ProverAsm.Heavy

/-!
# Nested `Vec`s with their heap blocks

- `Elem`: what an element at an address holds, with the heap blocks it owns; `Movable`: it holds at another address with
  the same bytes;
- `ArrAt E s`: elements of `s` bytes one after the other; `ArrAt.move`, `arrAt_append`;
- `BufAt cap p E s`: the buffer of a `Vec`, from the values of its header; `VecE E s`: the `Vec`;
- `CoordE`: a coordinate; `coordE_sum`, `vecE_coords`: the coordinates of `ProverAsm.Contract.Bus`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt VecAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Bus.Callees (LCoordAt LCoordsAt)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutOf.Body

@[expose] public section

/-- What an element holds: in a memory, at an address, its value and its heap blocks. -/
abbrev Elem (α : Type) := DataMem → BitVec 64 → α → List Blk → Prop

/-- It holds wherever its `s` bytes and its heap blocks are the same. -/
def Movable {α : Type} (E : Elem α) (s : Nat) : Prop := ∀ (d d' : DataMem) (a a' : BitVec 64) (x : α) (hb : List Blk),
  E d a x hb → Same d d' a a' s → (∀ y, InRegions hb y → d'.get? y = d.get? y) → E d' a' x hb

/-- Elements of `s` bytes from `a`, their heap blocks in order. -/
def ArrAt {α : Type} (E : Elem α) (s : Nat) (d : DataMem) : BitVec 64 → List α → List Blk → Prop
  | _, [], hb => hb = []
  | a, x :: xs, hb => ∃ h1 h2, hb = h1 ++ h2 ∧ E d a x h1 ∧ ArrAt E s d (off a s) xs h2

/-- A `Vec`'s buffer of `cap` elements of `s` bytes. -/
def bufB (p : BitVec 64) (s cap : Nat) : List Blk := if cap = 0 then [] else [(p, s * cap)]

/-- What a `Vec`'s header says: its capacity, buffer and length. -/
def HdrOk (cap : Nat) (p : BitVec 64) (n : Nat) : Prop := n ≤ cap ∧ cap < 2 ^ 63 ∧ p ≠ 0 ∧ p.toNat % 8 = 0

/-- The words of a `Vec`'s header at `a`. -/
def HdrAt (d : DataMem) (a : BitVec 64) (cap : Nat) (p : BitVec 64) (n : Nat) : Prop :=
  UsizeAt d a cap ∧ UsizeAt d (off a 8) p.toNat ∧ UsizeAt d (off a 16) n

/-- The elements `xs` in the buffer of a `Vec` of capacity `cap` at `p`; the heap blocks with the buffer. -/
def BufAt {α : Type} (E : Elem α) (s : Nat) (d : DataMem) (cap : Nat) (p : BitVec 64) (xs : List α) (hb : List Blk) :
    Prop := HdrOk cap p xs.length ∧ ∃ h, hb = h ++ bufB p s cap ∧ ArrAt E s d p xs h

/-- A `Vec` with the elements `xs`. -/
def VecE {α : Type} (E : Elem α) (s : Nat) : Elem (List α) := fun d a xs hb ↦
  ∃ cap p, HdrAt d a cap p xs.length ∧ BufAt E s d cap p xs hb

/-- A coordinate. -/
def CoordE : Elem Coord := fun d a c hb ↦ LCoordAt d a c ∧ coordBlocks d a c = hb

end

public section

variable {α : Type} {E : Elem α} {s : Nat} {d d' : DataMem} {a a' p : BitVec 64} {hb hb' : List Blk} {cap n : Nat}

theorem ArrAt.move (hE : Movable E s) : ∀ {xs : List α} {a a' : BitVec 64} {hb : List Blk}, ArrAt E s d a xs hb →
    Same d d' a a' (s * xs.length) → (∀ y, InRegions hb y → d'.get? y = d.get? y) → ArrAt E s d' a' xs hb
  | [], _, _, _, h, _, _ => h
  | x :: xs, a, a', _, ⟨h1, h2, rfl, h3, h4⟩, hs, hx => by
    rw [List.length_cons, Nat.mul_succ] at hs
    exact ⟨h1, h2, rfl, hE _ _ _ _ _ _ h3 (fun i hi ↦ hs i (by omega)) fun x h ↦ hx x (inRegions_append.mpr (.inl h)),
      h4.move hE (hs.shift (by omega)) fun x h ↦ hx x (inRegions_append.mpr (.inr h))⟩

theorem arrAt_append {ys : List α} : ∀ {xs : List α} {a : BitVec 64} {hb : List Blk}, ArrAt E s d a (xs ++ ys) hb ↔
    ∃ h1 h2, hb = h1 ++ h2 ∧ ArrAt E s d a xs h1 ∧ ArrAt E s d (off a (s * xs.length)) ys h2
  | [], a, hb => by
    rw [List.nil_append, List.length_nil, Nat.mul_zero, show off a 0 = a from BitVec.add_zero a]
    exact ⟨fun h ↦ ⟨[], hb, rfl, rfl, h⟩, fun ⟨h1, h2, e, h3, h4⟩ ↦ by rw [e, show h1 = [] from h3]; exact h4⟩
  | x :: xs, a, hb => by
    have he : off (off a s) (s * xs.length) = off a (s * (x :: xs).length) := by
      rw [off_off, List.length_cons, Nat.mul_succ, Nat.add_comm]
    constructor
    · rintro ⟨h1, h2, rfl, h3, h4⟩
      obtain ⟨h5, h6, rfl, h7, h8⟩ := arrAt_append.mp h4
      exact ⟨h1 ++ h5, h6, (List.append_assoc ..).symm, ⟨h1, h5, rfl, h3, h7⟩, he ▸ h8⟩
    · rintro ⟨_, h6, rfl, ⟨h1, h5, rfl, h3, h7⟩, h8⟩
      exact ⟨h1, h5 ++ h6, List.append_assoc .., h3, arrAt_append.mpr ⟨h5, h6, rfl, h7, he.symm ▸ h8⟩⟩

theorem arrAt_one {x : α} (h : E d a x hb) : ArrAt E s d a [x] hb := ⟨hb, [], (List.append_nil _).symm, h, rfl⟩

theorem HdrAt.move (h : HdrAt d a cap p n) (hs : Same d d' a a' 24) : HdrAt d' a' cap p n :=
  ⟨hs.usize (by decide) h.1, (hs.shift (o := 8) (m := 8) (by decide)).usize (by decide) h.2.1,
    (hs.shift (o := 16) (m := 8) (by decide)).usize (by decide) h.2.2⟩

theorem mem_bufB (h : 0 < cap) : (p, s * cap) ∈ bufB p s cap := by
  unfold bufB
  rw [ite_eq_right (by omega)]
  exact List.mem_singleton_self _

theorem BufAt.move {xs : List α} (hE : Movable E s) (h : BufAt E s d cap p xs hb)
    (hx : ∀ y, InRegions hb y → d'.get? y = d.get? y) : BufAt E s d' cap p xs hb := by
  obtain ⟨h0, h, rfl, h2⟩ := h
  refine ⟨h0, h, rfl, h2.move hE (fun i hi ↦ ?_) fun y hy ↦ hx y (inRegions_append.mpr (.inl hy))⟩
  have hn : 0 < xs.length := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hi; omega
  refine hx _ (inRegions_append.mpr (.inr ⟨_, mem_bufB (Nat.lt_of_lt_of_le hn h0.1), inRange_base ?_⟩))
  exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ h0.1)

theorem vecE_movable (hE : Movable E s) : Movable (VecE E s) 24 := fun _ _ _ _ _ _ ⟨cap, p, h1, h2⟩ hs hx ↦
  ⟨cap, p, h1.move hs, h2.move hE hx⟩

theorem coordE_movable : Movable CoordE 32 := fun _ _ _ _ c _ ⟨h1, h2⟩ hs hx ↦ by
  subst h2
  exact coord_move c h1 hs hx

theorem arrAt_coords : ∀ {cs : List Coord} {a : BitVec 64} {hb : List Blk}, ArrAt CoordE 32 d a cs hb ↔
    LCoordsAt d a cs ∧ coordsBlocks d a cs = hb
  | [], a, hb => by simp only [ArrAt, LCoordsAt, coordsBlocks, true_and, eq_comm]
  | c :: cs, a, hb => by
    simp only [ArrAt, LCoordsAt, coordsBlocks]
    constructor
    · rintro ⟨h1, h2, rfl, ⟨h3, h4⟩, h5⟩
      obtain ⟨h6, h7⟩ := arrAt_coords.mp h5
      exact ⟨⟨h3, h6⟩, by rw [h4, h7]⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨_, _, rfl, ⟨h1, rfl⟩, arrAt_coords.mpr ⟨h2, rfl⟩⟩

/-- The header's facts for the forms of `LayoutDrop`. -/
theorem HdrAt.buf (h : HdrAt d a cap p n) (ho : HdrOk cap p n) : VecAt d a p n ∧ bufOf d a = p ∧
    ∀ s, vecBuf d s a = bufB p s cap := by
  have hv : VecAt d a p n := ⟨cap, h.1, h.2.1, h.2.2, ho⟩
  have hb := (ProverX64V3Clmul.DropGlue.Layout.vec_of hv).2.2
  have hz : fieldOf d a 0 = cap := by
    rw [fieldOf, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact ProverX64V3Clmul.Shim.Drop.Trace.wordOf_of_usizeAt h.1
  refine ⟨hv, hb, fun s ↦ ?_⟩
  unfold vecBuf bufB
  rw [hb, hz]

/-- **The `Vec<Coord>`** in the forms of `ProverAsm.Contract.Bus`. -/
theorem vecE_coords {cs : List Coord} : VecE CoordE 32 d a cs hb ↔
    (∃ p, VecAt d a p cs.length ∧ LCoordsAt d p cs) ∧ coordsVecBlocks d a cs = hb := by
  constructor
  · rintro ⟨cap, p, h1, h2, h, rfl, h3⟩
    obtain ⟨h4, h5, h6⟩ := h1.buf h2
    obtain ⟨h7, rfl⟩ := arrAt_coords.mp h3
    refine ⟨⟨p, h4, h7⟩, ?_⟩
    unfold coordsVecBlocks
    rw [h5, h6]
  · rintro ⟨⟨p, ⟨cap, h1, h2, h3, h4⟩, h5⟩, rfl⟩
    have h0 : HdrAt d a cap p cs.length := ⟨h1, h2, h3⟩
    obtain ⟨h6, h7, h8⟩ := h0.buf h4
    refine ⟨cap, p, h0, h4, _, ?_, arrAt_coords.mpr ⟨h5, rfl⟩⟩
    unfold coordsVecBlocks
    rw [h7, h8]

/-- **A sum**: its tag, and its `Vec` at 8. -/
theorem coordE_sum {cs : List Coord} : CoordE d a (.sum cs) hb ↔ UsizeAt d a 6 ∧ VecE CoordE 32 d (off a 8) cs hb := by
  rw [vecE_coords]
  simp only [CoordE, LCoordAt, coordBlocks, coordsVecBlocks]
  tauto

/-- **A `Block`**: its coordinates, `kappa` and `rows`. -/
theorem blkAt_iff {b : Block} : BlkAt d a b hb ↔
    VecE CoordE 32 d a b.coords hb ∧ UsizeAt d (off a 24) b.kappa ∧ UsizeAt d (off a 32) b.rows := by
  rw [vecE_coords]
  unfold BlkAt
  constructor
  · rintro ⟨q, h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨q, h1, h2⟩, h5⟩, h3, h4⟩
  · rintro ⟨⟨⟨q, h1, h2⟩, h5⟩, h3, h4⟩
    exact ⟨q, h1, h2, h3, h4, h5⟩

theorem blkE_movable : Movable BlkAt 40 := fun _ _ _ _ _ _ h hs hx ↦ h.move hs hx

theorem blksAt_iff : ∀ {bs : List Block} {a : BitVec 64} {hb : List Blk}, BlksAt d a bs hb ↔ ArrAt BlkAt 40 d a bs hb
  | [], _, _ => .rfl
  | _ :: _, _, _ => ⟨fun ⟨h1, h2, e, h3, h4⟩ ↦ ⟨h1, h2, e, h3, blksAt_iff.mp h4⟩,
      fun ⟨h1, h2, e, h3, h4⟩ ↦ ⟨h1, h2, e, h3, blksAt_iff.mpr h4⟩⟩

end

#guard_axioms ArrAt.move
#guard_axioms arrAt_append
#guard_axioms vecE_coords

end ProverAsm.Bus.X64.LayoutOf.Fn
