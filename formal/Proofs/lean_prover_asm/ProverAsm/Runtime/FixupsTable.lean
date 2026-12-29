module

public import ProverAsm.Runtime.TraceAppendSite
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.RawTable

/-!
# A segment's fixups and overlay in memory

`segments::finish`'s fixups (`segments.rs:449`) run, for each segment's output `o` (an `Out`,
584 bytes: the `Run`, the `Segment`, its lanes), over the segment's fixups. Each adds to the
count it names in the segment's rows the delta its cell's overlay entry holds:
`*r.rows.count(f.table, f.row, f.field) += seg.overlay[&f.cell].delta`. This module states the
bytes that loop reads, as the pinned build lays them out (`ExecuteRunClosure02`), against the
model's segment (`ProverAsm.Model.Segments.Segment`):

- `FixupAt`: a `Fixup`'s 12 bytes: the row, the cell, the count's place, the table.
- `RawTableAt`: the overlay's `RawTable<(u32, Over)>` (`Model.Segments.RawTable`): its header,
  its control bytes, and each bucket's key and delta.
- `CountAt`: the count a fixup names, through its table's `Rows` (chunks of `2^14` rows), within
  the bounds the Rust checks.
- `SegFixupsAt`: an output holds a segment's fixups and an overlay table holding the segment's
  overlay (`RawTable.Rep`), and a list is each fixup's count's address and its cell's delta, in
  order: what `FinishSite`'s `fx` is for that segment.
- `SegFixupsReads`, `SegFixupsAt.of_agree`: the bytes those reads touch, and the statement's
  survival of a change of memory that keeps them.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Model.Segments (RawTable Fixup Over Segment)

@[expose] public section

/-! ## The rows -/

/-- A row's size in bytes (`Xrow`, `Srow`, `Drow`, `Jrow`, `Krow`), by the table's discriminant
(`Table`, `trace.rs:111`: `Xor`, `Mul`, `Set`, `Deref`, `Jump`, `Keccak`). -/
def rowSize (t : Nat) : Nat := if t = 2 then 16 else if t = 5 then 176 else 24

/-- The offset in a row of its count `i` (`Row::count`, `trace.rs:75`): a `Srow`'s one count at `8`
whatever `i`, a `Krow`'s `r[i]` from `32`, the others' three from `8`. -/
def countOff (t i : Nat) : Nat := if t = 2 then 8 else if t = 5 then 32 + 4 * i else 8 + 4 * i

/-- `Row::count`'s bound on `i`: below `ROW_CELLS` (`30`) for a `Krow`, below `3` for the
three-count rows (`nth(i).unwrap()`), none for a `Srow`. -/
def FieldOk (t i : Nat) : Prop := if t = 2 then True else if t = 5 then i < 30 else i < 3

/-- **The count a fixup names is at `a`**: the fixup's row's chunk (`row >> 14`) is one of the
`nch` chunks of its table (a `Vec<Vec<_>>`, its buffer at `cp`, 24 bytes an entry), the row
within it (`row & 16383`) is below the chunk's length, its count's place is within the row's
bound, and `a` is the count's address in the chunk's buffer. -/
def CountAt (d : DataMem) (cp : BitVec 64) (nch : Nat) (f : Fixup) (a : BitVec 64) : Prop :=
  f.row / 2 ^ 14 < nch ∧ FieldOk f.table f.field ∧
    ∃ dp len, WordAt d (cp + BitVec.ofNat 64 (24 * (f.row / 2 ^ 14) + 8)) 8 dp ∧
      WordAt d (cp + BitVec.ofNat 64 (24 * (f.row / 2 ^ 14) + 16)) 8 len ∧ f.row % 2 ^ 14 < len ∧
      a = BitVec.ofNat 64 (dp + rowSize f.table * (f.row % 2 ^ 14) + countOff f.table f.field)

/-- **A count's 4 bytes lie in its row** (`FieldOk`): with `CountAt`, a segment's words (`segReg`)
are bytes of the row `row % 2 ^ 14` of the chunk at `dp`, below its length, so bytes of the chunk's
block. -/
theorem countOff_add_four {t i : Nat} (h : FieldOk t i) : countOff t i + 4 ≤ rowSize t := by
  unfold FieldOk at h
  unfold countOff rowSize
  by_cases h2 : t = 2
  · rw [ite_eq_left h2, ite_eq_left h2]
    omega
  · by_cases h5 : t = 5
    · rw [ite_eq_right h2, ite_eq_left h5] at h
      rw [ite_eq_right h2, ite_eq_left h5, ite_eq_right h2, ite_eq_left h5]
      omega
    · rw [ite_eq_right h2, ite_eq_right h5] at h
      rw [ite_eq_right h2, ite_eq_right h5, ite_eq_right h2, ite_eq_right h5]
      omega

/-! ## The fixups and the overlay -/

/-- **A `Fixup`'s 12 bytes at `p`**: the row (`u32`), the cell (`u32`), the count's place (`u8`)
and the table (`u8`, a `Table` discriminant). -/
structure FixupAt (d : DataMem) (p : BitVec 64) (f : Fixup) : Prop where
  row : WordAt d p 4 f.row
  cell : WordAt d (p + 4#64) 4 f.cell
  field : WordAt d (p + 8#64) 1 f.field
  table : WordAt d (p + 9#64) 1 f.table
  tableLt : f.table < 6

/-- Bucket `i`'s 48 bytes, `48·(i + 1)` below the control bytes. -/
def bucketAt (ctrl : BitVec 64) (i : Nat) : BitVec 64 := ctrl - BitVec.ofNat 64 (48 * (i + 1))

/-- **A `RawTable<(u32, Over)>` at `a` holds `t`**: its control pointer `ctrl` (at `a`), its
`bucket_mask` (at `a + 8`) and its `items` (at `a + 24`); `t`'s control bytes from `ctrl`; the key
(`u32`, first) and `Over`'s `delta` (`u32`, at `44`) of each bucket a full control byte names; the table of
`mask = 0` is hashbrown's static group, whose control bytes are all `EMPTY` (`emptyCtrl`) and which has no
bucket below it. -/
structure RawTableAt (d : DataMem) (a ctrl : BitVec 64) (t : RawTable Over) : Prop where
  ptr : WordAt d a 8 ctrl.toNat
  mask : WordAt d (a + 8#64) 8 t.mask
  items : WordAt d (a + 24#64) 8 t.items
  /-- The control bytes of an allocated table (`0 < mask`); those of the static group are not stated: no
  fixup names a cell of an empty overlay, so none reads them. -/
  ctrlBytes : 0 < t.mask → ∀ j < t.mask + 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  /-- The empty table (`mask = 0`, hashbrown's static group, no buckets of its own): its control bytes are
  `EMPTY`, so no byte is full. -/
  emptyCtrl : t.mask = 0 → ∀ j < 16, 0x80 ≤ (t.ctrl j).toNat
  /-- The buckets a full control byte names (byte `j`, below `mask + 16`, names bucket `j &&& mask`: the
  trailing group mirrors the first): their key and `delta` words. The other buckets' bytes are not stated. -/
  key : ∀ j < t.mask + 16, (t.ctrl j).toNat < 0x80 →
    WordAt d (bucketAt ctrl (j &&& t.mask)) 4 (t.key (j &&& t.mask))
  delta : ∀ j < t.mask + 16, (t.ctrl j).toNat < 0x80 →
    WordAt d (bucketAt ctrl (j &&& t.mask) + 44#64) 4 ((t.val (j &&& t.mask)).delta % 2 ^ 32)

/-- A full control byte names an allocated table: the static group's bytes are `EMPTY`. -/
theorem RawTableAt.mask_pos {d : DataMem} {a ctrl : BitVec 64} {t : RawTable Over}
    (h : RawTableAt d a ctrl t) {j : Nat} (hj : j < t.mask + 16) (hf : (t.ctrl j).toNat < 0x80) :
    0 < t.mask := by
  by_contra h0
  have h0' : t.mask = 0 := by omega
  have := h.emptyCtrl h0' j (by omega)
  omega

/-- **Segment output `o` holds segment `s`'s fixups and overlay, and `l` is what they add**:
the fixups' `Vec` (its buffer `fp` at `o + 320`, its length at `o + 328`) holds `s.fixups`; the
overlay's table at `o + 408` holds `s.overlay` (`RawTable.Rep`); table `tb`'s `Rows` has its
chunks' buffer `cp tb` at `o + 56 + 32·tb` and their count `nch tb` at `o + 64 + 32·tb`; fixup `i`'s
count is at `addr i` and its cell is in the overlay; and `l` lists, in the fixups' order, each
count's address and its cell's delta. The fixups' buffer does not wrap (`fpLow`: an allocation ends
below `2 ^ 64`, `LiveMapped`); that none of its bytes is the last address is the caller's
(`FixupsInv.low`). -/
structure SegFixupsAt (d : DataMem) (o : BitVec 64) (s : Segment) (fp ctrl : BitVec 64)
    (t : RawTable Over) (cp : Nat → BitVec 64) (nch : Nat → Nat) (addr : Nat → BitVec 64)
    (l : List (BitVec 64 × Nat)) : Prop where
  vecPtr : WordAt d (o + 320#64) 8 fp.toNat
  vecLen : WordAt d (o + 328#64) 8 s.fixups.size
  fpLow : fp.toNat + 12 * s.fixups.size < 2 ^ 64
  fixup : ∀ i (h : i < s.fixups.size), FixupAt d (fp + BitVec.ofNat 64 (12 * i)) s.fixups[i]
  table : RawTableAt d (o + 408#64) ctrl t
  rep : t.Rep s.overlay
  chunks : ∀ tb < 6, WordAt d (o + BitVec.ofNat 64 (56 + 32 * tb)) 8 (cp tb).toNat ∧
    WordAt d (o + BitVec.ofNat 64 (64 + 32 * tb)) 8 (nch tb)
  count : ∀ i (h : i < s.fixups.size),
    CountAt d (cp s.fixups[i].table) (nch s.fixups[i].table) s.fixups[i] (addr i)
  cell : ∀ i (h : i < s.fixups.size), (s.overlay s.fixups[i].cell).isSome
  list : l = List.ofFn fun i : Fin s.fixups.size ↦
    (addr i, ((s.overlay s.fixups[i].cell).map (·.delta)).getD 0 % 2 ^ 32)

/-- The bytes segment output `o`'s fixups read: the output's words (the fixups' `Vec`, the
overlay's header, the rows' chunk vectors), the fixups, an allocated overlay's control bytes, buckets'
keys and deltas, and the chunks' entries. -/
def SegFixupsReads (o fp ctrl : BitVec 64) (n mask : Nat) (cp : Nat → BitVec 64)
    (nch : Nat → Nat) (p : BitVec 64) : Prop :=
  InRange (o + 320#64) 16 p ∨ InRange (o + 408#64) 32 p ∨
    (∃ tb < 6, InRange (o + BitVec.ofNat 64 (56 + 32 * tb)) 16 p) ∨
    (∃ i < n, InRange (fp + BitVec.ofNat 64 (12 * i)) 10 p) ∨
    (0 < mask ∧ ∃ j < mask + 16, p = ctrl + BitVec.ofNat 64 j) ∨
    (0 < mask ∧ ∃ i ≤ mask, InRange (bucketAt ctrl i) 4 p ∨ InRange (bucketAt ctrl i + 44#64) 4 p) ∨
    (∃ tb < 6, ∃ c < nch tb, InRange (cp tb + BitVec.ofNat 64 (24 * c + 8)) 16 p)

/-! ## Changes of memory that keep the reads -/

theorem inRange_add_ofNat (a : BitVec 64) {i n : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  simp only [InRange]; rw [toNat_add_ofNat_sub a (by omega)]; exact hi

theorem add_ofNat_ofNat (b : BitVec 64) {x y z : Nat} (h : x + y = z) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 z := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

/-- A word at `off` from `b` within `m` bytes survives a change of memory that keeps those. -/
theorem WordAt.agree_in {d d' : DataMem} {b : BitVec 64} {m off n v : Nat}
    (h : WordAt d (b + BitVec.ofNat 64 off) n v) (hn : off + n ≤ m) (hm : m ≤ 2 ^ 64)
    (hag : ∀ p, InRange b m p → d'.get? p = d.get? p) :
    WordAt d' (b + BitVec.ofNat 64 off) n v :=
  h.of_agree fun i hi ↦ hag _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_add_ofNat b (by omega) hm)

/-- `WordAt.agree_in` at the first byte. -/
theorem WordAt.agree_in0 {d d' : DataMem} {b : BitVec 64} {m n v : Nat} (h : WordAt d b n v)
    (hn : n ≤ m) (hm : m ≤ 2 ^ 64) (hag : ∀ p, InRange b m p → d'.get? p = d.get? p) :
    WordAt d' b n v := by
  have := WordAt.agree_in (off := 0) (by simpa using h) (by omega) hm hag
  simpa using this

/-- **The fixups' statement survives a change of memory that keeps the bytes they read.** -/
theorem SegFixupsAt.of_agree {d d' : DataMem} {o : BitVec 64} {s : Segment} {fp ctrl : BitVec 64}
    {t : RawTable Over} {cp : Nat → BitVec 64} {nch : Nat → Nat} {addr : Nat → BitVec 64}
    {l : List (BitVec 64 × Nat)} (h : SegFixupsAt d o s fp ctrl t cp nch addr l)
    (hag : ∀ p, SegFixupsReads o fp ctrl s.fixups.size t.mask cp nch p →
      d'.get? p = d.get? p) :
    SegFixupsAt d' o s fp ctrl t cp nch addr l := by
  have hvec : ∀ p, InRange (o + 320#64) 16 p → d'.get? p = d.get? p :=
    fun p hp ↦ hag p (.inl hp)
  have htab : ∀ p, InRange (o + 408#64) 32 p → d'.get? p = d.get? p :=
    fun p hp ↦ hag p (.inr (.inl hp))
  refine ⟨h.vecPtr.agree_in0 (by omega) (by decide) hvec, ?_, h.fpLow, fun i hi ↦ ?_, ⟨?_, ?_, ?_,
    fun h0 j hj ↦ ?_, h.table.emptyCtrl, fun j hj hf ↦ ?_, fun j hj hf ↦ ?_⟩, h.rep, fun tb htb ↦ ?_,
    fun i hi ↦ ?_, h.cell, h.list⟩
  · have := WordAt.agree_in (off := 8) (by
      rw [add_ofNat_ofNat _ (show 320 + 8 = 328 from rfl)]; exact h.vecLen) (by omega) (by decide)
      hvec
    rwa [add_ofNat_ofNat _ (show 320 + 8 = 328 from rfl)] at this
  · have hf := h.fixup i hi
    have hr : ∀ p, InRange (fp + BitVec.ofNat 64 (12 * i)) 10 p → d'.get? p = d.get? p :=
      fun p hp ↦ hag p (.inr (.inr (.inr (.inl ⟨i, hi, hp⟩))))
    exact ⟨hf.row.agree_in0 (by omega) (by decide) hr,
      hf.cell.agree_in (off := 4) (by omega) (by decide) hr,
      hf.field.agree_in (off := 8) (by omega) (by decide) hr,
      hf.table.agree_in (off := 9) (by omega) (by decide) hr, hf.tableLt⟩
  · exact h.table.ptr.agree_in0 (by omega) (by decide) htab
  · exact h.table.mask.agree_in (b := o + 408#64) (off := 8) (by omega) (by decide) htab
  · exact h.table.items.agree_in (b := o + 408#64) (off := 24) (by omega) (by decide) htab
  · rw [hag _ (.inr (.inr (.inr (.inr (.inl ⟨h0, j, hj, rfl⟩)))))]
    exact h.table.ctrlBytes h0 j hj
  · exact (h.table.key j hj hf).agree_in0 (by omega) (by decide)
      fun p hp ↦ hag p (.inr (.inr (.inr (.inr (.inr (.inl ⟨h.table.mask_pos hj hf, _,
        Nat.and_le_right, .inl hp⟩))))))
  · exact (h.table.delta j hj hf).agree_in0 (by omega) (by decide)
      fun p hp ↦ hag p (.inr (.inr (.inr (.inr (.inr (.inl ⟨h.table.mask_pos hj hf, _,
        Nat.and_le_right, .inr hp⟩))))))
  · have hr : ∀ p, InRange (o + BitVec.ofNat 64 (56 + 32 * tb)) 16 p → d'.get? p = d.get? p :=
      fun p hp ↦ hag p (.inr (.inr (.inl ⟨tb, htb, hp⟩)))
    refine ⟨(h.chunks tb htb).1.agree_in0 (by omega) (by decide) hr, ?_⟩
    have := WordAt.agree_in (off := 8) (by
      rw [add_ofNat_ofNat _ (show 56 + 32 * tb + 8 = 64 + 32 * tb by omega)]
      exact (h.chunks tb htb).2) (by omega) (by decide) hr
    rwa [add_ofNat_ofNat _ (show 56 + 32 * tb + 8 = 64 + 32 * tb by omega)] at this
  · obtain ⟨h1, h2, dp, len, hdp, hlen, hlt, ha⟩ := h.count i hi
    have htb := (h.fixup i hi).tableLt
    have hr : ∀ p, InRange (cp s.fixups[i].table +
        BitVec.ofNat 64 (24 * (s.fixups[i].row / 2 ^ 14) + 8)) 16 p → d'.get? p = d.get? p :=
      fun p hp ↦ hag p (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, htb, _, h1, hp⟩))))))
    refine ⟨h1, h2, dp, len, hdp.agree_in0 (by omega) (by decide) hr, ?_, hlt, ha⟩
    have hx : 24 * (s.fixups[i].row / 2 ^ 14) + 8 + 8 = 24 * (s.fixups[i].row / 2 ^ 14) + 16 := by
      omega
    have := WordAt.agree_in (off := 8) (by rw [add_ofNat_ofNat _ hx]; exact hlen) (by omega)
      (by decide) hr
    rwa [add_ofNat_ofNat _ hx] at this

end

end ProverAsm.Runtime
