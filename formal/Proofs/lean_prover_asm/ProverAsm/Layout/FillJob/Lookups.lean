module

public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Bus.X64.LayoutTables.EMul.Arith
public import Common.FieldLaws
public import NativeRustc.Bytes

/-!
# The fills' inlined lookups, against memory

The five trampolines' block closures inline the same reads of the context (`FillCtxAt`). This module states what
each read gives, at the level of `DataMem`, for the cut proofs of the five blocks:

- `FillCtx::g_at(i)` (`gAt_of_lt`, `gAt_of_le`): `gpow[i]` below `gpow`'s length (`gpow_word`); past it `g^i`, read
  from `g_pow`'s `TABLES` once built (`GPowTablesMem.word`): `TABLES[0][i]` for `i < 2^16`, else the product of
  `TABLES[0][i mod 2^16]` and `TABLES[1][i / 2^16]` (`kWord_gPow_split`), `clmul` then the reduction the code inlines
  (`reduceTail_clmul`: the high word's bit `63` is clear, so the code drops `hi >>> 63`);
- `Rows::get(i)` (`RowsAt.get`): chunk `i / 2^14`'s `Vec` and the row at entry `i mod 2^14`;
- `Memory::cell(c)` (`CellsAt.cell`, `Memory.cell_of_le`): the cell's word at page `c / 2^16`'s entry `c mod 2^16`
  when the page exists (its address nonzero), else `Cell::UNWRITTEN` (`unwrittenCellLabel`, 32 zero bytes,
  `unwrittenCellTables`), whose word is zero.
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Tables (FillCtx)
open ProverAsm.Model.Witness.Columns (Memory Cell cellIn)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-! ## `g_at` -/

/-- **`g_at` below `gpow`'s length** reads it. -/
theorem gAt_of_lt (ctx : FillCtx) {i : Nat} (h : i < ctx.gpow.size) : ctx.gAt i = ctx.gpow[i] := by
  simp [FillCtx.gAt, Array.getD, h]

/-- **`g_at` past `gpow`** is `g^i`. -/
theorem gAt_of_le (ctx : FillCtx) {i : Nat} (h : ctx.gpow.size ≤ i) : ctx.gAt i = g ^ i := by
  simp [FillCtx.gAt, Array.getD, Nat.not_lt.mpr h]

/-- The reduction `g_at` inlines after `clmul`: `s = hi + hi/x^60 + hi/x^61`, then `lo + s·(1 + x + x^3 + x^4)`.
It drops `reduce`'s `hi >>> 63`, which a product of words leaves `0`. -/
def reduceTail (lo hi : BitVec 64) : BitVec 64 :=
  let s := hi ^^^ hi >>> 60 ^^^ hi >>> 61
  lo ^^^ s ^^^ s <<< 1 ^^^ s <<< 3 ^^^ s <<< 4

/-- **The inlined reduction of a product of words is `kmul`.** -/
theorem reduceTail_clmul (a b : BitVec 64) :
    reduceTail (NativeRustcVm.Field.clmul a b).1 (NativeRustcVm.Field.clmul a b).2 = NativeRustcVm.Field.kmul a b := by
  have h := ProverAsm.Bus.X64.LayoutTables.EMul.clmul_high63 a b
  simp only [reduceTail, NativeRustcVm.Field.kmul, NativeRustcVm.Field.reduce, h, BitVec.zero_xor]
  generalize (NativeRustcVm.Field.clmul a b).1 = lo
  generalize (NativeRustcVm.Field.clmul a b).2 = hi
  have e : hi ^^^ hi >>> 60 ^^^ hi >>> 61 = hi ^^^ (hi >>> 61 ^^^ hi >>> 60) := by ac_rfl
  rw [e]

/-- **`g^i` from the two tables**: the product of `g^(i mod 2^16)` and `g^(2^16 · (i / 2^16))`, as words. -/
theorem kWord_gPow_split (i : Nat) :
    kWord (g ^ i) = NativeRustcVm.Field.kmul (kWord (g ^ (i % 2 ^ 16))) (kWord (g ^ (2 ^ 16 * (i / 2 ^ 16)))) := by
  rw [kWord, kWord, kWord, NativeRustcVm.Field.kmul_lane, ← pow_add, Nat.mod_add_div]

/-- **Word `i` of the `F64` words** from `a`. -/
theorem bytesAt_ks_word {d : DataMem} {a : BitVec 64} :
    ∀ {xs : List K} {i : Nat}, BytesAt d a (xs.flatMap K.toBytes) → (hi : i < xs.length) →
      BytesAt d (off a (8 * i)) (wordBytes xs[i].lane)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, h, _ => fun t ht ↦ by
    rw [NativeRustc.length_wordBytes] at ht
    rw [List.flatMap_cons] at h
    have := h t (by rw [List.length_append, show x.toBytes.length = 8 from NativeRustc.length_wordBytes _]; omega)
    rw [Nat.mul_zero, off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, this,
      List.getElem_append_left (by rw [show x.toBytes.length = 8 from NativeRustc.length_wordBytes _]; exact ht)]
    rfl
  | x :: xs, j + 1, h, hi => by
    rw [List.flatMap_cons] at h
    have h8 : x.toBytes.length = 8 := NativeRustc.length_wordBytes _
    have h' : BytesAt d (off a 8) (xs.flatMap K.toBytes) := fun u hu ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h (8 + u) (by rw [List.length_append, h8]; omega),
        List.getElem_append_right (by rw [h8]; omega)]
      simp only [h8, Nat.add_sub_cancel_left]
    have := bytesAt_ks_word (xs := xs) (i := j) h' (by simpa using hi)
    rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * j = 8 * (j + 1) by omega] at this

/-- **`gpow`'s word `i`** in its buffer. -/
theorem gpow_word {d : DataMem} {gb : BitVec 64} {xs : Array K} (h : KsAt d gb xs.toList) {i : Nat}
    (hi : i < xs.size) : BytesAt d (off gb (8 * i)) (wordBytes xs[i].lane) := by
  have := bytesAt_ks_word (xs := xs.toList) (i := i) h.2 (by simpa using hi)
  simpa using this

section
variable [Kraken.Labels]

/-- **`TABLES` once built**: table `k < 2`'s `Vec` (capacity, buffer, length `2^16`) and its word `i < 2^16`,
`g^(2^(16 k) · i)`. -/
theorem GPowTablesMem.word {Live : BitVec 64 × Nat → Prop} {d : DataMem} (h : GPowTablesMem Live d)
    (h0 : ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0) {k : Nat} (hk : k < 2) :
    ∃ (buf : BitVec 64) (cap : Nat), UsizeAt d (off (addrOf gPowTablesLabel) (24 * k)) cap ∧
      UsizeAt d (off (addrOf gPowTablesLabel) (24 * k + 8)) buf.toNat ∧
      UsizeAt d (off (addrOf gPowTablesLabel) (24 * k + 16)) (2 ^ 16) ∧
      ∀ i < 2 ^ 16, BytesAt d (off buf (8 * i)) (wordBytes (g ^ (2 ^ (16 * k) * i)).lane) := by
  obtain ⟨-, -, -, h3 | ⟨-, hb⟩⟩ := h
  · exact absurd (h3.2.symm.trans h0.2) (by decide)
  obtain ⟨buf, cap, hc, hp, hl, -, -, hks⟩ := hb k hk
  refine ⟨buf, cap, hc, hp, hl, fun i hi ↦ ?_⟩
  have := bytesAt_ks_word hks.2 (i := i) (by simpa using hi)
  simpa using this

end

/-! ## `Rows::get` -/

/-- **Row `i` of a `Rows<T>`**: its chunks' buffer `cp` and count `nc` (`i / 2^14 < nc`), chunk `i / 2^14`'s buffer
`p` and length `len` (`i mod 2^14 < len`), and the row at entry `i mod 2^14`. -/
theorem RowsAt.get {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop} {d : DataMem} {a : BitVec 64}
    {rows : Array α} (h : RowsAt size rowAt d a rows) {i : Nat} (hi : i < rows.size) :
    ∃ (cp : BitVec 64) (nc : Nat) (p : BitVec 64) (len : Nat), UsizeAt d (off a 8) cp.toNat ∧
      UsizeAt d (off a 16) nc ∧ i / 2 ^ 14 < nc ∧ UsizeAt d (off (off cp (24 * (i / 2 ^ 14))) 8) p.toNat ∧
      UsizeAt d (off (off cp (24 * (i / 2 ^ 14))) 16) len ∧ i % 2 ^ 14 < len ∧
      rowAt d (off p (size * (i % 2 ^ 14))) rows[i] := by
  obtain ⟨-, -, cp, nc, ⟨-, -, hcp, hnc, -⟩, hr⟩ := h
  obtain ⟨hlt, -, p, len, ⟨-, -, hp, hlen, -⟩, hil, -, hrow⟩ := hr i hi
  exact ⟨cp, nc, p, len, hcp, hnc, hlt, hp, hlen, hil, hrow⟩

/-! ## `Memory::cell` -/

/-- **A cell of no page** is `Cell::UNWRITTEN`. -/
theorem Memory.cell_of_le {mem : Memory} {c : Nat} (h : mem.pages.size ≤ c / 2 ^ 16) : mem.cell c = Cell.unwritten := by
  simp [Memory.cell, Memory.page, cellIn, Nat.shiftRight_eq_div_pow, Array.getElem?_eq_none h]

/-- **A cell of a page**: the page's address, nonzero, in the pages' buffer, and the cell's word's low limb at the
page's entry `c mod 2^16`. -/
theorem CellsAt.cell {d : DataMem} {ma : BitVec 64} {mem : Memory} {pages : Nat → BitVec 64} {buf : BitVec 64}
    (h : ProverAsm.Contract.Layout.CellsAt d ma mem pages buf) {c : Nat} (hc : c / 2 ^ 16 < mem.pages.size) :
    UsizeAt d (off buf (8 * (c / 2 ^ 16))) (pages (c / 2 ^ 16)).toNat ∧ (pages (c / 2 ^ 16)).toNat ≠ 0 ∧
      BytesAt d (off (pages (c / 2 ^ 16)) (32 * (c % 2 ^ 16))) (wordBytes (mem.cell c).word.c0.lane) := by
  obtain ⟨-, -, -, -, hp⟩ := h
  obtain ⟨-, hu, hnz, -, hcells⟩ := hp _ hc
  refine ⟨hu, hnz, ?_⟩
  obtain ⟨hb, -⟩ := hcells (c % 2 ^ 16) (Nat.mod_lt _ (by decide))
  have hcell : mem.cell c = mem.pages[c / 2 ^ 16].getD (c % 2 ^ 16) Cell.unwritten := by
    have hc' : c / 65536 < mem.pages.size := hc
    have hand : c &&& 65535 = c % 65536 := Nat.and_two_pow_sub_one_eq_mod c 16
    simp only [Memory.cell, Memory.page, cellIn, Nat.shiftRight_eq_div_pow, ProverAsm.Model.Witness.Columns.pageLog,
      Array.getElem?_eq_getElem hc', Array.getD, Nat.reducePow, Nat.reduceSub, hand]
  rw [hcell]
  generalize mem.pages[c / 2 ^ 16].getD (c % 2 ^ 16) Cell.unwritten = cl at hb
  have he : cl.word.toBytes = wordBytes cl.word.c0.lane ++ (cl.word.c1.toBytes ++ cl.word.c2.toBytes) := by
    simp [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.E.limb, K.toBytes]
  rw [he] at hb
  intro t ht
  rw [hb t (by rw [List.length_append]; omega), List.getElem_append_left ht]

/-- `Cell::UNWRITTEN`'s word's low limb is `0`. -/
theorem unwritten_c0 : Cell.unwritten.word.c0.lane = 0 := rfl

end

end ProverAsm.Contract.Layout
