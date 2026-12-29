module

public import ProverAsm.Contract.Prove.LoadedImage
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Contract
public import ProverAsm.Bus.X64.Kit
public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.Keccak.Contracts
import ProverAsm.Heavy

/-!
# What `layout_of` and its callees read of the loaded image

`layoutImage` is the objects of the linked file that `cpu::layout::layout_of` and the functions that it calls read, in
the form of `LoadedImage.lean`. The source is the pinned assembly `prover-x86v3clmul.s`: each object that the code of
`layout_of` names, and then, for each function that it calls (directly, or through the `count_columns` words of the
tables' vtables), each object that this function names:

- `layout_of` itself: `.LCPI327_*`, `GLOBAL_COLUMN_BASES`, the two `is_xor` bytes, the five vtables' `count_columns`
  words (at offset 32) and the slices that the five `count_columns` return (`.515`, `.517`, `.518`, `.519`);
- `offset_coords`: `.LCPI469_0` and the jump table `.LJTI469_0`;
- `verifier::layout::tables` and its callees: the constants that `TablesPre` lists, the six tables of slices (pointers
  and lengths), and `value_column`'s jump table `.LJTI1183_0`;
- `stack_offsets`: the constant pools `.LCPI1167_*`, which its proof needs apart from each other.

`layoutExtra` is the part of these objects that no other list of `ImageLists.lean` has.

`ImageRead I σ S areas m`: at a call from `m` with `S` bytes of stack, the objects of `I` hold their bytes, and they are
data memory off the runtime's memory, the call's stack and the regions `areas`. `ImageRead.callee` moves it to a call
inside. `tablesPre_of_image` and `ImageRead.poolsAt` check that `layoutImage` is enough for the contracts of `tables`
and `stack_offsets`.

**Not covered.** What `alloc::fmt::format::format_inner` reads: its contract (`FormatSpec`) is a premise of `tables`'
proof and does not name it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Bus ProverAsm.Statement.Commit.X64
open LeanVM.Protocol.KeccakHash (wordBytes)
open ProverAsm.Bus.X64.LayoutTables (strRefs RefTableAt ConstsAt TablesPre)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (PoolsAt poolWords labelAddr stackOffsetsGot)

@[expose] public section

/-! ## The objects -/

/-- The words `ws`, little-endian. -/
def usizes (ws : List Nat) : List UInt8 := ws.flatMap fun w ↦ wordBytes w.toUInt64

/-- `layout_of`'s own constants `.LCPI327_*`. -/
def layoutOfConsts : List (Label × List UInt8) :=
  [(".LCPI327_0", usizes [2 ^ 63]), (".LCPI327_1", usizes [2 ^ 63 + 1]),
    (".LCPI327_2", [4, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
    (".LCPI327_3", List.replicate 32 15), (".LCPI327_4", usizes [64]),
    (".LCPI327_5", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
    (".LCPI327_6", usizes [28, 29, 30, 31]), (".LCPI327_7", usizes [24, 25, 26, 27]),
    (".LCPI327_8", usizes [20, 21, 22, 23]), (".LCPI327_9", usizes [16, 17, 18, 19]),
    (".LCPI327_10", usizes [12, 13, 14, 15]), (".LCPI327_11", usizes [8, 9, 10, 11]),
    (".LCPI327_12", usizes [4, 5, 6, 7]), (".LCPI327_13", usizes [0, 1, 2, 3]),
    (".LCPI327_14", usizes [2 ^ 63 + 73]), (".LCPI327_15", usizes [2 ^ 63 + 86]),
    (".LCPI327_16", usizes [2 ^ 64 - 179]), (".LCPI327_17", usizes [2 ^ 63 - 88]),
    (".LCPI327_18", (List.range 32).map fun i ↦ (32 - i).toUInt8), (".LCPI327_19", usizes [32]),
    (".LCPI327_20", usizes [63]), (".LCPI327_21", usizes [1])]

/-- `offset_coords`' constant. -/
def offsetCoordsConsts : List (Label × List UInt8) := [(".LCPI469_0", usizes [8, 8, 0, 8])]

/-- `GLOBAL_COLUMN_BASES`, and the `is_xor` bytes of the two `Arith` tables. -/
def layoutOfData : List (Label × List UInt8) :=
  [(Build.X64.globalColumnBasesLabel, usizes [6, 21, 36, 44, 59, 73]),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.255", [1]), (".Lanon.d74135bdccc798679365a46b1d65ca28.126", [0])]

/-- The slices that the tables' `count_columns` return: `SetTable`'s, `Arith`'s and `DerefTable`'s, `JumpTable`'s,
`KeccakTable`'s. -/
def countSlices : List (Label × List UInt8) :=
  [(".Lanon.fa7bb112913a791c48da4d7d7df50f96.515", usizes [6, 7]),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.517", usizes [11, 12, 13, 14]),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.518", usizes [8, 9, 10, 11]),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.519", usizes ((List.range 31).map (106 + ·)))]

/-- The five vtables of the tables, each with its `count_columns`. -/
def countVtables : List (Label × Label) :=
  [(Build.X64.arithVtableLabel,
      "_RNvXs_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB4_5ArithNtB4_5Table13count_columns"),
    (Build.X64.setVtableLabel,
      "_RNvXs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_8SetTableNtB5_5Table13count_columns"),
    (Build.X64.derefVtableLabel,
      "_RNvXs1_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_10DerefTableNtB5_5Table13count_columns"),
    (Build.X64.jumpVtableLabel,
      "_RNvXs2_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_9JumpTableNtB5_5Table13count_columns"),
    (Build.X64.keccakVtableLabel,
      "_RNvXs3_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_11KeccakTableNtB5_5Table13count_columns")]

/-- The tables of slices that `tables` and its callees read: each slice's label and length. -/
def sliceTables : List (Label × List (Label × Nat)) :=
  [(keccakHeadLabel, strRefs keccakHeadNames), (jumpColumnsLabel, strRefs jumpColumnNames),
    (derefColumnsLabel, strRefs derefColumnNames), (setColumnsLabel, strRefs setColumnNames),
    (arithColumnsLabel, strRefs arithColumnNames),
    (towerLanesLabel, towerLanesSlices.map fun t ↦ (t.1, t.2.length / 16))]

/-- The pointers of the table of slices `t`: at `16 * i` the label of slice `i`. -/
def sliceSlots (t : Label × List (Label × Nat)) : List (Label × Nat × Label) :=
  t.2.zipIdx.map fun r ↦ (t.1, 16 * r.2, r.1.1)

/-- The lengths of the table of slices `t`: at `16 * i + 8` the length of slice `i`. -/
def sliceLens (t : Label × List (Label × Nat)) : List (Label × Nat × List UInt8) :=
  t.2.zipIdx.map fun r ↦ (t.1, 16 * r.2 + 8, usizes [r.1.2])

/-- `stack_offsets`' constant pools. -/
def stackPools : List (Label × List UInt8) := poolWords.map fun p ↦ (p.1, usizes p.2)

/-- The two jump tables: `offset_coords`' on a coordinate's tag, and `value_column`'s. -/
def layoutJumps : List (Label × List Label) :=
  [(".LJTI469_0", [".LLayoutOffsetCoords_5", ".LLayoutOffsetCoords_6", ".LLayoutOffsetCoords_7",
      ".LLayoutOffsetCoords_3", ".LLayoutOffsetCoords_3", ".LLayoutOffsetCoords_8"]), (".LJTI1183_0",
      [".LLayoutValueColumn_5", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_14", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_17", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_20", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_23", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_26", ".LLayoutValueColumn_29", ".LLayoutValueColumn_9"])]

/-- **The objects of `layoutImage` that no other list has.** -/
def layoutExtra : Image where
  tables := countSlices
  parts := sliceTables.flatMap sliceLens
  reads := sliceTables.map fun t ↦ (t.1, 16 * t.2.length)
  aligns := sliceTables.map fun t ↦ (t.1, 8)
  slots := sliceTables.flatMap sliceSlots ++
    countVtables.map fun v ↦ (v.1, 32, v.2)
  groups := [(stackPools, [])]

/-- The constants of `layoutImage` that `ImageObjects.lean` has. -/
def layoutOwn : List (Label × List UInt8) := layoutOfConsts ++ offsetCoordsConsts

/-- **What `layout_of` and its callees read.** -/
def layoutImage : Image where
  tables := countSlices ++ (layoutOwn ++ (layoutOfData ++ (Keccak.keccakFTables ++ (clmulRodata ++ (layoutConsts ++
    (squareRodata ++ (stateDerivedRodata ++ (flushesRodata ++ (flushesArithRodata ++ (tablesRodata ++
      stackPools))))))))))
  parts := layoutExtra.parts
  reads := layoutExtra.reads
  aligns := layoutExtra.aligns ++ [(".LCPI327_2", 32), (".LCPI327_5", 16), (".LCPI469_0", 32)]
  slots := layoutExtra.slots
  jumps := layoutJumps
  groups := layoutExtra.groups

/-! ## The condition at a call -/

section
variable [Kraken.Labels]

/-- **The objects of `I` at a call** from `m`, with the runtime at `σ` and `S` bytes of stack: the linked addresses,
the bytes, and that each byte is data memory, none of the runtime's, off the call's stack and off the regions `areas`
of the caller. -/
structure ImageRead (I : Image) (σ : RtState) (S : Nat) (areas : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  link : LinkOk I
  file : FileAt I m.dmem
  map : ∀ r ∈ I.fixed, Mapped m.dmem r.1 r.2
  off : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ¬ InRegions areas q

end

end

public section
variable [Kraken.Labels] {I : Image} {σ σ' : RtState} {S S' : Nat} {areas areas' : List (BitVec 64 × Nat)}
  {m m' : MachineData}

theorem mem_fixed_table {t : Label × List UInt8} (ht : t ∈ I.tables) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))

theorem mem_fixed_part {p : Label × Nat × List UInt8} (hp : p ∈ I.parts) :
    (addrOf p.1 + BitVec.ofNat 64 p.2.1, p.2.2.length) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))

theorem mem_fixed_slot {s : Label × Nat × Label} (hs : s ∈ I.slots) :
    (addrOf s.1 + BitVec.ofNat 64 s.2.1, 8) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))

theorem mem_fixed_jump {j : Label × List Label} (hj : j ∈ I.jumps) : (addrOf j.1, 4 * j.2.length) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨j, hj, rfl⟩))))

theorem mem_fixed_read {l : Label × Nat} (hl : l ∈ I.reads) : (addrOf l.1, l.2) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))

omit [Kraken.Labels] in
theorem inRange_base {a : BitVec 64} {i n : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

omit [Kraken.Labels] in
/-- Two ranges that do not wrap around and have no byte in common are apart. -/
theorem apart_of_disjoint {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ q, InRange a n q → ¬ InRange b k q) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  by_contra hc
  have hi : max a.toNat b.toNat - a.toNat < n := by omega
  have hj : max a.toNat b.toNat - b.toNat < k := by omega
  refine h (a + BitVec.ofNat 64 (max a.toNat b.toNat - a.toNat)) (inRange_base hi) ?_
  have e : a + BitVec.ofNat 64 (max a.toNat b.toNat - a.toNat) =
      b + BitVec.ofNat 64 (max a.toNat b.toNat - b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact inRange_base hj

theorem ImageRead.noWrap (h : ImageRead I σ S areas m) {r : BitVec 64 × Nat} (hr : r ∈ I.fixed) : NoWrap r.1 r.2 :=
  h.link.noWrap r (List.mem_append_left _ hr)

/-- An object is apart from the call's stack. -/
theorem ImageRead.offStack (h : ImageRead I σ S areas m) (hS : StackOk m S) {r : BitVec 64 × Nat} (hr : r ∈ I.fixed)
    (h0 : 0 < r.2) : OffStack m S r.1 r.2 := by
  refine ⟨h.noWrap hr, apart_of_disjoint (h.noWrap hr) ?_ h0 (Nat.succ_pos _) fun q hq ↦ (h.off r hr q hq).2.1⟩
  have h1 := hS.1
  have h2 := hS.2.1
  unfold NoWrap
  have : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    have := (rspOf m).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  omega

theorem ImageRead.notOwn (h : ImageRead I σ S areas m) {r : BitVec 64 × Nat} (hr : r ∈ I.fixed) :
    ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) := fun _ hi ↦ (h.off r hr _ (inRange_base hi)).1

theorem ImageRead.apartArea (h : ImageRead I σ S areas m) {r a : BitVec 64 × Nat} (hr : r ∈ I.fixed) (h0 : 0 < r.2)
    (ha : a ∈ areas) (hw : NoWrap a.1 a.2) (ha0 : 0 < a.2) : Apart r.1 r.2 a.1 a.2 :=
  apart_of_disjoint (h.noWrap hr) hw h0 ha0 fun q hq hq' ↦ (h.off r hr q hq).2.2 ⟨a, ha, hq'⟩

/-- **The objects at a call inside**, from `m'` with `S'` bytes of stack: the bytes are as at `m`, the runtime owns only
what it owned at `m` or what was no data memory there, the inner call's stack is in the outer one's, and each region of
`areas'` is in the outer call's stack or in `areas`. -/
theorem ImageRead.callee (h : ImageRead I σ S areas m)
    (hs : ∀ q, InRegions I.fixed q → m'.dmem.get? q = m.dmem.get? q)
    (ho : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) (hS : ∀ q, scratchRet m' S' q → scratchRet m S q)
    (ha : ∀ q, InRegions areas' q → scratchRet m S q ∨ InRegions areas q) : ImageRead I σ' S' areas' m' := by
  have hw : ∀ {r : BitVec 64 × Nat}, r ∈ I.fixed → ∀ {i}, i < r.2 → m'.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      m.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun hr _ hi ↦ hs _ ⟨_, hr, inRange_base hi⟩
  refine ⟨h.link, ⟨fun t ht ↦ ⟨fun i hi ↦ ?_, (h.file.table t ht).2⟩, fun p hp i hi ↦ ?_, fun s hs' ↦ ?_,
    fun j hj i hi ↦ ?_⟩, fun r hr i hi ↦ ?_, fun r hr q hq ↦ ?_⟩
  · exact (hw (mem_fixed_table ht) hi).trans ((h.file.table t ht).1 i hi)
  · exact (hw (mem_fixed_part hp) hi).trans (h.file.part p hp i hi)
  · exact (h.file.slot s hs').of_agree fun _ hi ↦ hw (mem_fixed_slot hs') hi
  · obtain ⟨v, hv, e⟩ := h.file.jump j hj i hi
    refine ⟨v, hv.of_agree fun k hk ↦ ?_, e⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hw (mem_fixed_jump hj) (show 4 * i + k < 4 * j.2.length by omega)
  · show (m'.dmem.get? _).isSome = true
    rw [hw hr hi]
    exact h.map r hr i hi
  · obtain ⟨h1, h2, h3⟩ := h.off r hr q hq
    refine ⟨fun hx ↦ ?_, fun hx ↦ h2 (hS q hx), fun hx ↦ (ha q hx).elim h2 h3⟩
    rcases ho q hx with hx | hx
    · exact h1 hx
    · have hm : (m.dmem.get? q).isSome = true := by
        have e : q = r.1 + BitVec.ofNat 64 (q - r.1).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        rw [e]
        exact h.map r hr _ hq
      rw [Option.isNone_iff_eq_none.mp hx] at hm
      cases hm

/-! ## The clauses of the callees' contracts -/

/-- Tables of the image, as `TablesAt` takes them. -/
theorem ImageRead.tablesAt (h : ImageRead I σ S areas m) (hS : StackOk m S) {ts : List (Label × List UInt8)}
    (hts : ts ⊆ I.tables) (h0 : ∀ t ∈ ts, 0 < t.2.length) : TablesAt m S ts := fun t ht ↦
  have hf := mem_fixed_table (hts ht)
  ⟨h.file.table t (hts ht), h.map _ hf, h.noWrap hf, (h.offStack hS hf (h0 t ht)).2⟩

theorem ImageRead.tables_notOwn (h : ImageRead I σ S areas m) {ts : List (Label × List UInt8)} (hts : ts ⊆ I.tables) :
    ∀ t ∈ ts, ∀ i < t.2.length, ¬ σ.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun _ ht ↦
  h.notOwn (mem_fixed_table (hts ht))

omit [Kraken.Labels] in
/-- The bytes of a word are a `usize`. -/
theorem usizeAt_usizes {d : DataMem} {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : BytesAt d a (usizes [n])) :
    UsizeAt d a n := ⟨hn, by simpa [usizes] using h⟩

section
omit [Kraken.Labels]
variable {t : Label × List (Label × Nat)}

theorem slice_read (ht : t ∈ sliceTables) : (t.1, 16 * t.2.length) ∈ layoutImage.reads :=
  List.mem_map_of_mem (f := fun t : Label × List (Label × Nat) ↦ (t.1, 16 * t.2.length)) ht

theorem slice_align (ht : t ∈ sliceTables) : (t.1, 8) ∈ layoutImage.aligns :=
  List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List (Label × Nat) ↦ (t.1, 8)) ht)

theorem slice_slot (ht : t ∈ sliceTables) {i : Nat} (hi : i < t.2.length) :
    (t.1, 16 * i, t.2[i].1) ∈ layoutImage.slots := by
  have h1 : (t.1, 16 * i, t.2[i].1) ∈ sliceSlots t :=
    List.mem_map_of_mem (f := fun r : (Label × Nat) × Nat ↦ (t.1, 16 * r.2, r.1.1)) (a := (t.2[i], i))
      (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
  exact List.mem_append_left _ (List.mem_flatMap_of_mem ht h1)

theorem slice_len (ht : t ∈ sliceTables) {i : Nat} (hi : i < t.2.length) :
    (t.1, 16 * i + 8, usizes [t.2[i].2]) ∈ layoutImage.parts := by
  have h1 : (t.1, 16 * i + 8, usizes [t.2[i].2]) ∈ sliceLens t :=
    List.mem_map_of_mem (f := fun r : (Label × Nat) × Nat ↦ (t.1, 16 * r.2 + 8, usizes [r.1.2])) (a := (t.2[i], i))
      (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
  exact List.mem_flatMap_of_mem ht h1

end

/-- A table of slices of the image. -/
theorem ImageRead.refTable (h : ImageRead layoutImage σ S areas m) (hS : StackOk m S) {t : Label × List (Label × Nat)}
    (ht : t ∈ sliceTables) (h0 : 0 < t.2.length) (hlt : ∀ r ∈ t.2, r.2 < 2 ^ 64) : RefTableAt σ S t.1 t.2 m := by
  have hr : (addrOf t.1, 16 * t.2.length) ∈ layoutImage.fixed := mem_fixed_read (slice_read ht)
  have hw := h.offStack hS hr (Nat.mul_pos (by decide) h0)
  refine ⟨⟨h.map _ hr, h.noWrap hr, hw.2⟩, h.link.align (t.1, 8) (slice_align ht), h.notOwn hr, fun i hi ↦ ⟨?_, ?_⟩⟩
  · have hs := h.file.slot (t.1, 16 * i, t.2[i].1) (slice_slot ht hi)
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt hs (BitVec.isLt _)
  · have hs := h.file.part (t.1, 16 * i + 8, usizes [t.2[i].2]) (slice_len ht hi)
    exact usizeAt_usizes (hlt _ (List.getElem_mem hi)) hs

omit [Kraken.Labels] in
theorem layoutImage_rodata : clmulRodata ⊆ layoutImage.tables ∧ squareRodata ⊆ layoutImage.tables ∧
    stateDerivedRodata ⊆ layoutImage.tables ∧ flushesRodata ⊆ layoutImage.tables ∧
    flushesArithRodata ⊆ layoutImage.tables ∧ tablesRodata ⊆ layoutImage.tables ∧
    layoutConsts ⊆ layoutImage.tables ∧ stackPools ⊆ layoutImage.tables := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro t ht <;> unfold layoutImage <;> simp only [List.mem_append] <;>
    simp only [ht, true_or, or_true]

/-- `tables`' constants `1` and `g`. -/
theorem ImageRead.constsAt (h : ImageRead layoutImage σ S areas m) (hS : StackOk m S)
    (ha : ∀ a ∈ areas, NoWrap a.1 a.2 ∧ 0 < a.2) :
    ConstsAt σ S areas [(oneLabel, ProverAsm.Model.Layout.Verifier.eNew 1 0 0),
      (genLabel, ProverAsm.Model.Layout.Verifier.eGen)] m := by
  have hsub := layoutImage_rodata.2.2.2.2.2.2.1
  have key : ∀ (l : Label) (bs : List UInt8) (x : LeanVM.Parameters.E), (l, bs) ∈ layoutConsts → bs = x.toBytes →
      bs.length = 24 → EsAt m.dmem (Kraken.label! l).toBitVec [x] ∧ OffStack m S (Kraken.label! l).toBitVec 24 ∧
        (∀ r ∈ areas, Apart (Kraken.label! l).toBitVec 24 r.1 r.2) ∧
        ∀ i < 24, ¬ σ.own (Statement.Commit.off (Kraken.label! l).toBitVec i) := by
    intro l bs x hl hx hlen
    have hf := mem_fixed_table (hsub hl)
    rw [hlen] at hf
    refine ⟨⟨by simpa using h.noWrap hf, ?_⟩, h.offStack hS hf (show 0 < 24 by decide), fun r hr ↦
      h.apartArea hf (show 0 < 24 by decide) hr (ha r hr).1 (ha r hr).2, h.notOwn hf⟩
    have hb := (h.file.table _ (hsub hl)).1
    simpa [← hx] using hb
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact key oneLabel _ _ List.mem_cons_self (by decide +kernel) (by decide +kernel)
  · exact key genLabel _ _ (List.mem_cons_of_mem _ List.mem_cons_self) (by decide +kernel) (by decide +kernel)

/-- `stack_offsets`' constant pools. -/
theorem ImageRead.poolsAt (h : ImageRead layoutImage σ S areas m) (hS : StackOk m S) (hg : GotSlots σ m.dmem)
    (ha : ∀ a ∈ areas, NoWrap a.1 a.2 ∧ 0 < a.2) : PoolsAt σ S areas m := by
  have hsub := layoutImage_rodata.2.2.2.2.2.2.2
  have hlen : ∀ p ∈ poolWords, (usizes p.2).length = 8 * p.2.length ∧ 0 < p.2.length ∧ ∀ n ∈ p.2, n < 2 ^ 64 := by
    decide +kernel
  have hbyte : ∀ p ∈ poolWords, ∀ i < p.2.length, ∀ j < 8,
      (usizes p.2)[8 * i + j]? = (wordBytes (p.2.getD i 0).toUInt64)[j]? := by decide +kernel
  have hf : ∀ p ∈ poolWords, (labelAddr p.1, 8 * p.2.length) ∈ layoutImage.fixed := fun p hp ↦ by
    have := mem_fixed_table (hsub (List.mem_map.mpr ⟨p, hp, rfl⟩))
    dsimp only at this
    rwa [(hlen p hp).1] at this
  have hgot : ∀ l ∈ stackOffsetsGot, l ∈ runtimeSyms := by decide +kernel
  refine ⟨fun p hp ↦ ⟨⟨h.noWrap (hf p hp), fun i hi ↦ ⟨(hlen p hp).2.2 _ (List.getElem_mem hi), fun j hj ↦ ?_⟩⟩,
    h.offStack hS (hf p hp) (by have := (hlen p hp).2.1; dsimp only; omega), fun a hx ↦
      h.apartArea (hf p hp) (by have := (hlen p hp).2.1; dsimp only; omega) hx (ha a hx).1 (ha a hx).2, fun l hl ↦ ?_,
    h.notOwn (hf p hp)⟩, ?_, ?_⟩
  · have hb := (h.file.table (p.1, usizes p.2) (hsub (List.mem_map.mpr ⟨p, hp, rfl⟩))).1
    have hj8 : j < 8 := by rwa [NativeRustc.length_wordBytes] at hj
    have h1 := hb (8 * i + j) (by rw [(hlen p hp).1]; omega)
    have h2 := hbyte p hp i hi j hj8
    rw [show p.2.getD i 0 = p.2[i] by simp [hi], List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (show 8 * i + j < (usizes p.2).length by rw [(hlen p hp).1]; omega)] at h2
    rw [Statement.Commit.off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h1.trans h2
  · refine apart_of_disjoint (h.noWrap (hf p hp)) (hg.1 l (hgot l hl)).2.1
      (by have := (hlen p hp).2.1; omega) (by decide) fun q hq hq' ↦ ?_
    have e : q = gotAddr l + BitVec.ofNat 64 (q - gotAddr l).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e] at hq
    exact h.link.got _ (List.mem_append_left _ (hf p hp)) l (hgot l hl) _ hq' hq
  · have hpw := h.link.groups (stackPools, []) List.mem_cons_self
    rw [List.map_nil, List.append_nil, tableRegions, stackPools, List.map_map, List.pairwise_map] at hpw
    refine hpw.imp_of_mem fun {p q} hp hq hx ↦ ?_
    simp only [Function.comp_apply, (hlen p hp).1, (hlen q hq).1] at hx
    exact hx
  · exact (h.file.table (".LCPI1167_0", usizes [0, 1, 2, 3]) (hsub List.mem_cons_self)).2

end

public section
variable [Host] {σ : RtState} {S : Nat} {m : MachineData}

/-- **`tables`' precondition from `ImageRead`** and what its caller has of the runtime, the stack and the result. -/
theorem tablesPre_of_image {rt : Runtime} (hrt : RtPre rt S σ m) (hal : (rspOf m).toNat % 16 = 8)
    (hmap : Mapped m.dmem (reg m .rdi) 24) (hreg : Regions σ m S [(reg m .rdi, 24)]) (hdf : m.df = false)
    (h : ImageRead layoutImage σ S [(reg m .rdi, 24)] m) : TablesPre rt S σ m := by
  have hS := hrt.1
  obtain ⟨s1, s2, s3, s4, s5, s6, -, -⟩ := layoutImage_rodata
  have p1 : ∀ t ∈ clmulRodata ++ squareRodata ++ tablesRodata ++ (stateDerivedRodata ++ flushesRodata ++
      flushesArithRodata), 0 < t.2.length := by decide +kernel
  have hap := fun {a b : List (Label × List UInt8)} (h1 : a ⊆ layoutImage.tables) (h2 : b ⊆ layoutImage.tables) ↦
    List.append_subset.mpr ⟨h1, h2⟩
  have hsl : ∀ t ∈ sliceTables, 0 < t.2.length ∧ ∀ r ∈ t.2, r.2 < 2 ^ 64 := by decide +kernel
  have hrf := fun {t : Label × List (Label × Nat)} (ht : t ∈ sliceTables) ↦ h.refTable hS ht (hsl t ht).1 (hsl t ht).2
  have m0 : (keccakHeadLabel, strRefs keccakHeadNames) ∈ sliceTables := List.mem_cons_self
  have m1 : (jumpColumnsLabel, strRefs jumpColumnNames) ∈ sliceTables := List.mem_cons_of_mem _ List.mem_cons_self
  have m2 : (derefColumnsLabel, strRefs derefColumnNames) ∈ sliceTables :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have m3 : (setColumnsLabel, strRefs setColumnNames) ∈ sliceTables :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have m4 : (arithColumnsLabel, strRefs arithColumnNames) ∈ sliceTables :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have m5 : (towerLanesLabel, towerLanesSlices.map fun t ↦ (t.1, t.2.length / 16)) ∈ sliceTables :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hret : ∀ i < 8, ¬ σ.own (Statement.Commit.off (rspOf m) i) := fun i hi ho ↦ by
    refine hrt.2.2.2.1 _ ?_ ho
    have e : Statement.Commit.off (rspOf m) i = rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) := by
      rw [Statement.Commit.off, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [e]
    exact inRange_base (by omega)
  refine ⟨hrt, hal, hret, hmap, hreg, hdf, h.constsAt hS fun a ha ↦ ?_,
    h.tablesAt hS (hap s1 s2) fun t ht ↦ p1 t (List.mem_append_left _ (List.mem_append_left _ ht)),
    h.tables_notOwn (hap s1 s2),
    h.tablesAt hS s6 fun t ht ↦ p1 t (List.mem_append_left _ (List.mem_append_right _ ht)), h.tables_notOwn s6,
    hrf m0, hrf m1,
    h.tablesAt hS (hap (hap s3 s4) s5) fun t ht ↦ p1 t (List.mem_append_right _ ht),
    h.tables_notOwn (hap (hap s3 s4) s5), hrf m2,
    hrf m3, hrf m4,
    hrf m5⟩
  obtain rfl := List.mem_singleton.mp ha
  exact ⟨(hreg.1 _ List.mem_cons_self).1.1, show 0 < 24 by decide⟩

end

#guard_axioms ImageRead.callee
#guard_axioms ImageRead.poolsAt
#guard_axioms tablesPre_of_image

end ProverAsm.Contract.Prove.EntryImage
