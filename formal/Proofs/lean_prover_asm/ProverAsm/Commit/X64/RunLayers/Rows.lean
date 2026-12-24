module

public import ProverAsm.Commit.X64.RunLayers.Kit
public import ProverAsm.Commit.X64.RunLayers.Oct.Contract

/-!
# `run_layers`' fused closures: the block's invariant

A fused closure's block (`Shape`) is `k` slabs of `q` rows of `n` words; group `r < q` is the rows
`r`, `q + r`, …, `(k - 1) q + r`, and the closure runs its schedule `sched` with the twiddles `tws`
on each lane of each group. At the loop's cuts the block holds `Rows s d0 d j c`: the lanes of the
groups before `j`, and the lanes before `c` of group `j`, hold the schedule of the input; the others
are as at the entry `d0`. The input is the block as the closure reads it at the entry (the source's
when there is one). `Rows s d0 d q 0` is the closure's return (`Rows.post`).

The radix-4 closure's block is `QuadArgs.shape` (`k = 4`), the radix-8 closure's `OctArgs.shape`
(`k = 8`).
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- Lane `l` of group `r` is done at `(j, c)`: a group before `j`, or a lane before `c` of group
`j`. -/
def Done (j c r l : Nat) : Prop := r < j ∨ (r = j ∧ l < c)

/-- A fused closure's block: `k` slabs of `q` rows of `n` words at `blk`, read at `inPtr`'s word
`start`; the schedule `sched` with the twiddles `tws` on each group. -/
structure Shape where
  k : Nat
  q : Nat
  n : Nat
  blk : BitVec 64
  inPtr : BitVec 64
  start : Nat
  sched : List (Nat × Nat × Nat)
  tws : Array K

namespace Shape

variable (s : Shape)

/-- The block's words. -/
def be : Nat := s.k * s.q * s.n

/-- Word `(r, l)` of the block in `d`. -/
def blkAt (d : DataMem) (r l : Nat) : K := kAt d (s.blk + BitVec.ofNat 64 (8 * (r * s.n + l)))

/-- Word `(r, l)` of the input in `d`: the block where the closure reads it. -/
def inAt (d : DataMem) (r l : Nat) : K := kAt d (s.inPtr + BitVec.ofNat 64 (8 * (s.start + r * s.n + l)))

/-- Lane `l` of group `r` after the schedule, from the input `d0`: its `k` words. -/
def out (d0 : DataMem) (r l : Nat) : List K :=
  runSchedule s.sched s.tws ((List.range s.k).map fun i ↦ s.inAt d0 (i * s.q + r) l)

/-- **The block at `(j, c)`**: the done lanes of each group hold the schedule of the input `d0`'s,
the others are as in `d0`. -/
def Rows (d0 d : DataMem) (j c : Nat) : Prop :=
  ∀ r < s.q, ∀ l < s.n, ∀ i < s.k,
    (Done j c r l → s.blkAt d (i * s.q + r) l = (s.out d0 r l).getD i 0) ∧
      (¬Done j c r l → s.blkAt d (i * s.q + r) l = s.blkAt d0 (i * s.q + r) l)

/-- Row `i` of slab `j` of the block. -/
def row (j i : Nat) : BitVec 64 := s.blk + BitVec.ofNat 64 (8 * ((j * s.q + i) * s.n))

/-- The source's block at `p`: where it starts in the source. -/
def srcBlk (p : BitVec 64) : BitVec 64 := p + BitVec.ofNat 64 (8 * s.start)

/-- Row `i` of slab `j` of the source's block, at `p`. -/
def srow (p : BitVec 64) (j i : Nat) : BitVec 64 := p + BitVec.ofNat 64 (8 * (s.start + (j * s.q + i) * s.n))

variable {s}

/-- Row `r` of slab `i` is a row of the block. -/
theorem slab_row_lt {k q i r : Nat} (hi : i < k) (hr : r < q) : i * q + r < k * q := by
  have := Nat.mul_le_mul_right q (show i + 1 ≤ k by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- Two rows of slabs of `q` rows are the same row of a group only for the same group. -/
theorem slab_eq {q i i' r j : Nat} (hr : r < q) (hj : j < q) (h : i * q + r = i' * q + j) : r = j := by
  have h1 : (i * q + r) % q = r := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have h2 : (i' * q + j) % q = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [h] at h1
  exact h1.symm.trans h2

/-- A word of the block lies in it. -/
theorem word_in {r l : Nat} (hr : r < s.k * s.q) (hl : l < s.n) : 8 * (r * s.n + l) + 8 ≤ 8 * s.be := by
  have : (r + 1) * s.n ≤ s.k * s.q * s.n := Nat.mul_le_mul_right _ (by omega)
  unfold be
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- A word of the block where the block's bytes agree. -/
theorem blkAt_congr {d d' : DataMem}
    (h : ∀ i < 8 * s.be, d'.get? (s.blk + BitVec.ofNat 64 i) = d.get? (s.blk + BitVec.ofNat 64 i))
    {r l : Nat} (hr : r < s.k * s.q) (hl : l < s.n) : s.blkAt d' r l = s.blkAt d r l := by
  have hw := word_in hr hl
  have he : wordOf d' (s.blk + BitVec.ofNat 64 (8 * (r * s.n + l))) 8 =
      wordOf d (s.blk + BitVec.ofNat 64 (8 * (r * s.n + l))) 8 :=
    wordOf_congr fun i hi => by rw [addr_add]; exact h _ (by omega)
  unfold blkAt kAt
  rw [he]

/-- **The block where its bytes are as in `d`.** -/
theorem Rows.frame {d0 d d' : DataMem} {j c : Nat} (h : s.Rows d0 d j c)
    (hs : ∀ i < 8 * s.be, d'.get? (s.blk + BitVec.ofNat 64 i) = d.get? (s.blk + BitVec.ofNat 64 i)) :
    s.Rows d0 d' j c := fun r hr l hl i hi => by
  rw [blkAt_congr hs (slab_row_lt hi hr) hl]
  exact h r hr l hl i hi

/-- **Nothing done**: the block as at the entry. -/
theorem Rows.init {d0 d : DataMem}
    (h : ∀ i < 8 * s.be, d.get? (s.blk + BitVec.ofNat 64 i) = d0.get? (s.blk + BitVec.ofNat 64 i)) :
    s.Rows d0 d 0 0 := fun r hr l hl i hi =>
  ⟨fun hd => by unfold Done at hd; omega, fun _ => blkAt_congr h (slab_row_lt hi hr) hl⟩

/-- **No group or no lane**: every lane done. -/
theorem Rows.of_empty {d0 d : DataMem} {j c : Nat} (h : s.q = 0 ∨ s.n = 0) : s.Rows d0 d j c :=
  fun r hr l hl => by omega

/-- **Every group done**: the closure's return. -/
theorem Rows.post {d0 d : DataMem} (h : s.Rows d0 d s.q 0) :
    ∀ r < s.q, ∀ l < s.n, ∀ i < s.k,
      kAt d (s.blk + BitVec.ofNat 64 (8 * ((i * s.q + r) * s.n + l))) =
        (runSchedule s.sched s.tws ((List.range s.k).map fun i ↦
          kAt d0 (s.inPtr + BitVec.ofNat 64 (8 * (s.start + (i * s.q + r) * s.n + l))))).getD i 0 :=
  fun r hr l hl i hi => (h r hr l hl i hi).1 (.inl hr)

/-- A group's lanes all done: the next group's head. -/
theorem Rows.next {d0 d : DataMem} {j : Nat} (h : s.Rows d0 d j s.n) : s.Rows d0 d (j + 1) 0 :=
  fun r hr l hl i hi => by
    have he : Done (j + 1) 0 r l ↔ Done j s.n r l := by unfold Done; omega
    rw [he]
    exact h r hr l hl i hi

/-- **`m` lanes of group `j` done**: the block's words of lanes `c … c + m - 1` of group `j` the
schedule's, the others as they were. -/
theorem Rows.step {d0 d d' : DataMem} {j c m : Nat} (h : s.Rows d0 d j c)
    (hnew : ∀ i < s.k, ∀ l, c ≤ l → l < c + m →
      s.blkAt d' (i * s.q + j) l = (s.out d0 j l).getD i 0)
    (hrest : ∀ r < s.q, ∀ l < s.n, ∀ i < s.k, ¬(r = j ∧ c ≤ l ∧ l < c + m) →
      s.blkAt d' (i * s.q + r) l = s.blkAt d (i * s.q + r) l) :
    s.Rows d0 d' j (c + m) := by
  intro r hr l hl i hi
  by_cases hin : r = j ∧ c ≤ l ∧ l < c + m
  · obtain ⟨rfl, h1, h2⟩ := hin
    exact ⟨fun _ => hnew i hi l h1 h2, fun hd => absurd (.inr ⟨rfl, h2⟩) hd⟩
  · have hd : Done j (c + m) r l ↔ Done j c r l := by
      unfold Done
      constructor
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact .inl h1
        · exact .inr ⟨rfl, by omega⟩
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact .inl h1
        · exact .inr ⟨rfl, by omega⟩
    rw [hrest r hr l hl i hi hin, hd]
    exact h r hr l hl i hi

/-- **A tail's rows stored one by one**: group `j`'s lanes `c … c + m - 1` done in its rows `i < J`,
the rest as at `(j, c)`. -/
def RowsP (d0 d : DataMem) (j c m J : Nat) : Prop :=
  ∀ r < s.q, ∀ l < s.n, ∀ i < s.k,
    (Done j c r l ∨ (r = j ∧ c ≤ l ∧ l < c + m ∧ i < J) →
      s.blkAt d (i * s.q + r) l = (s.out d0 r l).getD i 0) ∧
    (¬(Done j c r l ∨ (r = j ∧ c ≤ l ∧ l < c + m ∧ i < J)) →
      s.blkAt d (i * s.q + r) l = s.blkAt d0 (i * s.q + r) l)

/-- **No row stored yet.** -/
theorem Rows.toP {d0 d : DataMem} {j c : Nat} (h : s.Rows d0 d j c) (m : Nat) :
    s.RowsP d0 d j c m 0 := fun r hr l hl i hi => by
  have he : (Done j c r l ∨ (r = j ∧ c ≤ l ∧ l < c + m ∧ i < 0)) ↔ Done j c r l :=
    ⟨fun h => h.elim id fun h => absurd h.2.2.2 (Nat.not_lt_zero _), .inl⟩
  rw [he]
  exact h r hr l hl i hi

/-- **Every row stored**: the lanes `c … c + m - 1` of group `j` done. -/
theorem RowsP.toRows {d0 d : DataMem} {j c m J : Nat} (h : s.RowsP d0 d j c m J) (hJ : s.k ≤ J) :
    s.Rows d0 d j (c + m) := fun r hr l hl i hi => by
  have he : Done j (c + m) r l ↔ (Done j c r l ∨ (r = j ∧ c ≤ l ∧ l < c + m ∧ i < J)) := by
    unfold Done; omega
  rw [he]
  exact h r hr l hl i hi

/-- **Rows `J … J' - 1` stored**: their words of lanes `c … c + m - 1` of group `j` the schedule's,
the others as they were. -/
theorem RowsP.stepTo {d0 d d' : DataMem}
    {j c m J J' : Nat} (h : s.RowsP d0 d j c m J) (hJ : J ≤ J')
    (hnew : ∀ i, J ≤ i → i < J' → ∀ l, c ≤ l → l < c + m → l < s.n →
      s.blkAt d' (i * s.q + j) l = (s.out d0 j l).getD i 0)
    (hrest : ∀ r < s.q, ∀ l < s.n, ∀ i < s.k, ¬(r = j ∧ J ≤ i ∧ i < J' ∧ c ≤ l ∧ l < c + m) →
      s.blkAt d' (i * s.q + r) l = s.blkAt d (i * s.q + r) l) :
    s.RowsP d0 d' j c m J' := by
  intro r hr l hl i hi
  by_cases hin : r = j ∧ J ≤ i ∧ i < J' ∧ c ≤ l ∧ l < c + m
  · obtain ⟨rfl, h0, h1, h2, h3⟩ := hin
    exact ⟨fun _ => hnew i h0 h1 l h2 h3 hl, fun hd => absurd (.inr ⟨rfl, h2, h3, h1⟩) hd⟩
  · have hd : (Done j c r l ∨ (r = j ∧ c ≤ l ∧ l < c + m ∧ i < J')) ↔
        (Done j c r l ∨ (r = j ∧ c ≤ l ∧ l < c + m ∧ i < J)) := by
      constructor
      · rintro (h1 | ⟨h1, h2, h3, h4⟩)
        · exact .inl h1
        · exact .inr ⟨h1, h2, h3, Nat.lt_of_not_le fun hJi => hin ⟨h1, hJi, h4, h2, h3⟩⟩
      · rintro (h1 | ⟨h1, h2, h3, h4⟩)
        · exact .inl h1
        · exact .inr ⟨h1, h2, h3, by omega⟩
    rw [hrest r hr l hl i hi hin, hd]
    exact h r hr l hl i hi

/-- **Row `J` stored**: its words of lanes `c … c + m - 1` of group `j` the schedule's, the others
as they were. -/
theorem RowsP.step {d0 d d' : DataMem} {j c m J : Nat} (h : s.RowsP d0 d j c m J)
    (hnew : ∀ l, c ≤ l → l < c + m → l < s.n → s.blkAt d' (J * s.q + j) l = (s.out d0 j l).getD J 0)
    (hrest : ∀ r < s.q, ∀ l < s.n, ∀ i < s.k, ¬(r = j ∧ i = J ∧ c ≤ l ∧ l < c + m) →
      s.blkAt d' (i * s.q + r) l = s.blkAt d (i * s.q + r) l) :
    s.RowsP d0 d' j c m (J + 1) :=
  h.stepTo (Nat.le_succ J) (fun i h0 h1 l h2 h3 hl => by
      obtain rfl : i = J := by omega
      exact hnew l h2 h3 hl)
    fun r hr l hl i hi hn => hrest r hr l hl i hi fun ⟨e1, e2, e3, e4⟩ => hn ⟨e1, by omega, by omega, e3, e4⟩

/-- **The stored rows where the block's bytes are as in `d`.** -/
theorem RowsP.frame {d0 d d' : DataMem} {j c m J : Nat} (h : s.RowsP d0 d j c m J)
    (hs : ∀ i < 8 * s.be, d'.get? (s.blk + BitVec.ofNat 64 i) = d.get? (s.blk + BitVec.ofNat 64 i)) :
    s.RowsP d0 d' j c m J := fun r hr l hl i hi => by
  rw [blkAt_congr hs (slab_row_lt hi hr) hl]
  exact h r hr l hl i hi

/-! ## The rows -/

theorem row_zero (j : Nat) : s.row j 0 = s.blk + BitVec.ofNat 64 (8 * (j * (s.q * s.n))) := by
  rw [row, Nat.add_zero, Nat.mul_assoc]

theorem srow_zero (p : BitVec 64) (j : Nat) :
    s.srow p j 0 = p + BitVec.ofNat 64 (8 * s.start) + BitVec.ofNat 64 (8 * (j * (s.q * s.n))) := by
  rw [srow, Nat.add_zero, Nat.mul_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-! ## The chunks at lane `c` -/

/-- Row `j`'s chunk at lane `c`, as an offset into the block. -/
theorem row_chunk (j i c : Nat) :
    s.row j i + BitVec.ofNat 64 (8 * c) = s.blk + BitVec.ofNat 64 (8 * ((j * s.q + i) * s.n + c)) := by
  rw [row, addr_add, Nat.mul_add]

/-- The source's row `j`'s chunk at lane `c`, as an offset into the source's block. -/
theorem srow_chunk (p : BitVec 64) (j i c : Nat) :
    s.srow p j i + BitVec.ofNat 64 (8 * c) =
      s.srcBlk p + BitVec.ofNat 64 (8 * ((j * s.q + i) * s.n + c)) := by
  rw [srow, srcBlk, addr_add, addr_add, ← Nat.mul_add, ← Nat.mul_add, Nat.add_assoc]

/-- Row `j` of the next group in the source: `n` words on. -/
theorem srow_succ (p : BitVec 64) (j i : Nat) :
    s.srow p j i + BitVec.ofNat 64 (8 * s.n) = s.srow p j (i + 1) := by
  rw [srow, srow, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  ring

/-- Row `j` of the next group: `n` words on. -/
theorem row_succ (j i : Nat) : s.row j i + BitVec.ofNat 64 (8 * s.n) = s.row j (i + 1) := by
  rw [row, row, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  ring

/-- A chunk of `w` words of row `j` of group `i` lies in the block. -/
theorem chunk_in {i c j w : Nat} (hi : i < s.q) (hj : j < s.k) (hc : c + w ≤ s.n) (hw : 0 < w) :
    8 * ((j * s.q + i) * s.n + c) + 8 * w ≤ 8 * s.be := by
  have := word_in (s := s) (r := j * s.q + i) (l := c + w - 1) (slab_row_lt hj hi) (by omega)
  omega

/-- Two rows' chunks of `w ≤ n` words at the same lane are apart. -/
theorem chunk_apart {i c j j2 w : Nat} (hi : i < s.q) (hc : c + w ≤ s.n) (hne : j ≠ j2) :
    8 * ((j * s.q + i) * s.n + c) + 8 * w ≤ 8 * ((j2 * s.q + i) * s.n + c) ∨
      8 * ((j2 * s.q + i) * s.n + c) + 8 * w ≤ 8 * ((j * s.q + i) * s.n + c) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : j * s.q + i + 1 ≤ j2 * s.q + i := by
      have := Nat.mul_le_mul_right s.q hlt
      rw [Nat.succ_mul] at this
      omega
    have := Nat.mul_le_mul_right s.n h1
    rw [Nat.succ_mul] at this
    omega
  · have h1 : j2 * s.q + i + 1 ≤ j * s.q + i := by
      have := Nat.mul_le_mul_right s.q hlt
      rw [Nat.succ_mul] at this
      omega
    have := Nat.mul_le_mul_right s.n h1
    rw [Nat.succ_mul] at this
    omega

end Shape

/-- The radix-4 closure's block: four slabs of `quarter` rows, the radix-4 schedule with the
block's three twiddles. -/
def QuadArgs.shape (a : QuadArgs) : Shape := ⟨4, a.q, a.n, a.blk, a.inPtr, a.start, radix4Schedule, a.tws⟩

/-- The radix-8 closure's block: eight slabs of `eighth` rows, the radix-8 schedule with the
block's seven twiddles. -/
def OctArgs.shape (a : OctArgs) : Shape := ⟨8, a.e, a.n, a.blk, a.inPtr, a.start, radix8Schedule, a.tws⟩

section
variable (a : QuadArgs)
@[simp] theorem QuadArgs.shape_k : a.shape.k = 4 := rfl
@[simp] theorem QuadArgs.shape_q : a.shape.q = a.q := rfl
@[simp] theorem QuadArgs.shape_n : a.shape.n = a.n := rfl
@[simp] theorem QuadArgs.shape_blk : a.shape.blk = a.blk := rfl
@[simp] theorem QuadArgs.shape_inPtr : a.shape.inPtr = a.inPtr := rfl
@[simp] theorem QuadArgs.shape_start : a.shape.start = a.start := rfl
@[simp] theorem QuadArgs.shape_be : a.shape.be = a.be := rfl
end

section
variable (a : OctArgs)
@[simp] theorem OctArgs.shape_k : a.shape.k = 8 := rfl
@[simp] theorem OctArgs.shape_q : a.shape.q = a.e := rfl
@[simp] theorem OctArgs.shape_n : a.shape.n = a.n := rfl
@[simp] theorem OctArgs.shape_blk : a.shape.blk = a.blk := rfl
@[simp] theorem OctArgs.shape_inPtr : a.shape.inPtr = a.inPtr := rfl
@[simp] theorem OctArgs.shape_start : a.shape.start = a.start := rfl
@[simp] theorem OctArgs.shape_be : a.shape.be = a.be := rfl
end

end

end ProverAsm.Commit.X64.RunLayers
