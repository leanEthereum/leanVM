module

public import X86.Pilot.NC10TaskKit
public import X86.Pilot.NC10RowModel
public import X86.Pilot.NC10RowLoopWalks

/-!
# `New_call_10`'s row: what it reads

`RO m a n`: an object the row reads, data memory at the entry, apart from what the task writes, so its bytes keep
their entry values (`RO.word`, `RO.wordN`); a part of one is one (`RO.sub`). `BPr` is the row's precondition: the
objects it reads, their bounds (the Rust's indexing), and the width the table fixes.
-/

namespace X86.Pilot.NC10RowPre

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10TaskKit X86.Pilot.NC10RowModel
open X86.Pilot.NC10RowLoopWalks

@[expose] public section

section
variable [AllocModel]

/-- An object the row reads. -/
structure RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  win : Apart (WB m) (WIN + 392) a n
  reg : Apart base size a n
  col : ∀ t', InT m t' → ∀ k < nch m t', Apart (colP m t' k) (8 * colN m t' k) a n

theorem RO.word {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) {t : Nat} (ht : t ≤ eOf m)
    {d : DataMem} (hf : SameOutside m.dmem d (XT m t)) {o : Nat} (ho : o + 8 ≤ n) :
    X86.word d (a + BitVec.ofNat 64 o) = X86.word m.dmem (a + BitVec.ofNat 64 o) :=
  obj_word hpre h.nw h.map h.win h.reg h.col ht hf ho

theorem RO.wordN {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) {t : Nat} (ht : t ≤ eOf m)
    {d : DataMem} (hf : SameOutside m.dmem d (XT m t)) {o w : Nat} (ho : o + w ≤ n) :
    X86.wordN d (a + BitVec.ofNat 64 o) w = X86.wordN m.dmem (a + BitVec.ofNat 64 o) w :=
  hf.wordN fun i hi hx => obj_notXT hpre h.nw h.map h.win h.reg h.col ht (i := o + i) (by omega)
    (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx)

/-- A part of an object read. -/
theorem RO.sub {m : MachineData} {a : BitVec 64} {n : Nat} (h : RO m a n) {o w : Nat} (hw : o + w ≤ n) (hw0 : 0 < w) :
    RO m (a + BitVec.ofNat 64 o) w := by
  have hn := h.nw
  unfold NoWrap at hn
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, fun t' ht' k hk => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.map (o + i) (by omega)
  · unfold NoWrap
    omega
  · have a1 := h.win
    unfold Apart at a1 ⊢
    omega
  · have a1 := h.reg
    unfold Apart at a1 ⊢
    omega
  · have a1 := h.col t' ht' k hk
    unfold Apart at a1 ⊢
    omega

/-- A part of an object read, possibly empty, starting inside it. -/
theorem RO.sub' {m : MachineData} {a : BitVec 64} {n : Nat} (h : RO m a n) {o w : Nat} (hw : o + w ≤ n) (ho : o < n) :
    RO m (a + BitVec.ofNat 64 o) w := by
  have hn := h.nw
  unfold NoWrap at hn
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, fun t' ht' k hk => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.map (o + i) (by omega)
  · unfold NoWrap
    omega
  · have a1 := h.win
    unfold Apart at a1 ⊢
    omega
  · have a1 := h.reg
    unfold Apart at a1 ⊢
    omega
  · have a1 := h.col t' ht' k hk
    unfold Apart at a1 ⊢
    omega

/-- The row's anonymous tables: `.33` (a zero cell), `.34` (`KECCAK_CELLS`), `.36` (`FREE_LIMB`), `.37` to `.39`
(the reads of `DEREF`, `JUMP` and the others). -/
def anL (n : String) : Label := ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7." ++ n
abbrev anA [Labels] (n : String) : BitVec 64 := (Labels.label (anL n)).toBitVec

/-- `outputs`' length. -/
def outN (m : MachineData) : Nat := (cw m 40).toNat
/-- `prog[pc]`'s tag. -/
def opTag (m : MachineData) (R : Nat) : Nat := (wordN m.dmem (opA m R) 1).toNat
/-- The tags a table's rows may hold: `KECCAK`'s, else (but `SET`) `XOR`, `MUL`, `DEREF` or `JUMP`. -/
def TagOk (tab g : Nat) : Prop := if tab = 5 then g = 5 else tab = 2 ∨ (g ≤ 4 ∧ g ≠ 2)
/-- `KECCAK`'s free limb's cell. -/
def freeCell (m : MachineData) (R : Nat) : Nat :=
  (fpOf m R + offs m R (keccakCells (freeLimb (inOdd m R)).1).1 + (keccakCells (freeLimb (inOdd m R)).1).2) % 2 ^ 32
/-- The cells a row reads. -/
def cellsRead (m : MachineData) (R : Nat) : List Nat :=
  if tabOf m = 5 then [freeCell m R] else if tabOf m = 2 then [] else (readsT (tabOf m)).map fun e => cellOf m R e.1
/-- A cell in its page, if its page exists (`Memory::word`'s bounds check). -/
def InPage (m : MachineData) (x : Nat) : Prop := x / 65536 < pagesN m → x % 65536 < cellsN m (x / 65536)

/-- The objects the row reads, at the entry: `&n_rows`, `self`, `&table`, `skip`'s ends, `padding` (the vector), the
table's trace rows (the vector, its words), `gpow`, `padding`'s words, `program`, the stacked bytecode, the switch
tables; `mem`, its pages, `prog`, `outputs`, the anonymous tables and `F64::inv`'s. -/
def objs [Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(cw m 8, 8), (cw m 16, 40), (cw m 24, 1), (cw m 48, 8), (cw m 56, 8), (cw m 64, 24), (rowsE m, 24),
    (rowsP m, 4 * rowsN m), (gpowP m, 8 * gpowN m), (padP m, 8 * padN m), (fw m 32, 128),
    (pw m 112, 8 * (pw m 120).toNat), (swA "", 6), (swA ".803", 6), (swA ".804", 6), (swA ".805", 6),
    (swA ".806", 6), (fw m 8, 24), (pagesP m, 24 * pagesN m), (pw m 8, 40 * plen m), (cw m 32, 200 * outN m),
    (anA "33", 24), (anA "34", 416), (anA "36", 32), (anA "37", 48), (anA "38", 72), (anA "39", 48),
    ((Labels.label F64Inv.tL).toBitVec, 128)]

/-- **The row's precondition**: the objects read, apart; the table, its bounds (the Rust's indexing), the width. -/
structure BPr [Labels] (m : MachineData) : Prop where
  ro : ∀ x (h : x < (objs m).length), RO m ((objs m)[x]'h).1 ((objs m)[x]'h).2
  apart : ∀ x y (hx : x < y) (h : y < (objs m).length),
    Apart ((objs m)[x]'(Nat.lt_trans hx h)).1 ((objs m)[x]'(Nat.lt_trans hx h)).2 ((objs m)[y]'h).1 ((objs m)[y]'h).2
  tab : tabOf m < 6
  width : widthOf m = tget widthT (tabOf m)
  rowsLen : rl m * nRows m ≤ rowsN m
  cnt : ∀ R < nRows m, ∀ q < cntN (tabOf m), rw m R (2 + q) < gpowN m
  chunk : ∀ t, InT m t → lenOf m t ≤ 4096
  pcfp : ∀ R < nRows m, pcOf m R < gpowN m ∧ fpOf m R < gpowN m
  opnd : ∀ R < nRows m, ∀ q, q + 2 < tget opEndT (tabOf m) → (4 + q) * plen m + pcOf m R < (pw m 120).toNat
  skLt : skS m < widthOf m
  padPos : 0 < padN m
  skPad : skS m ≤ padN m
  skEnd : skE m ≤ padN m
  padLen : padN m - skE m = widthOf m - skS m
  pcLt : ∀ R < nRows m, pcOf m R < plen m
  tag : ∀ R < nRows m, TagOk (tabOf m) (opTag m R)
  odd : tabOf m = 5 → ∀ R < nRows m, inOdd m R < 2
  outLen : tabOf m = 5 → ∀ R < nRows m, R < outN m
  cells : ∀ q < pagesN m, RO m (word m.dmem (pageE m q + BitVec.ofNat 64 8)) (24 * cellsN m q)
  cellOk : ∀ R < nRows m, ∀ x ∈ cellsRead m R, InPage m x
  lab : ∀ n ∈ ["33", "37", "38", "39"], (anA n).toNat < 2 ^ 32

section
variable [Labels] {m : MachineData} (hr : BPr m)
include hr

theorem BPr.nR : RO m (cw m 8) 8 := hr.ro 0 (by simp [objs])
theorem BPr.self : RO m (cw m 16) 40 := hr.ro 1 (by simp [objs])
theorem BPr.tabR : RO m (cw m 24) 1 := hr.ro 2 (by simp [objs])
theorem BPr.skSR : RO m (cw m 48) 8 := hr.ro 3 (by simp [objs])
theorem BPr.skER : RO m (cw m 56) 8 := hr.ro 4 (by simp [objs])
theorem BPr.padR : RO m (cw m 64) 24 := hr.ro 5 (by simp [objs])
theorem BPr.rowsER : RO m (rowsE m) 24 := hr.ro 6 (by simp [objs])
theorem BPr.rows : RO m (rowsP m) (4 * rowsN m) := hr.ro 7 (by simp [objs])
theorem BPr.gpow : RO m (gpowP m) (8 * gpowN m) := hr.ro 8 (by simp [objs])
theorem BPr.padDR : RO m (padP m) (8 * padN m) := hr.ro 9 (by simp [objs])
theorem BPr.prog : RO m (fw m 32) 128 := hr.ro 10 (by simp [objs])
theorem BPr.stk : RO m (pw m 112) (8 * (pw m 120).toNat) := hr.ro 11 (by simp [objs])
theorem BPr.sw0 : RO m (swA "") 6 := hr.ro 12 (by simp [objs])
theorem BPr.sw1 : RO m (swA ".803") 6 := hr.ro 13 (by simp [objs])
theorem BPr.sw2 : RO m (swA ".804") 6 := hr.ro 14 (by simp [objs])
theorem BPr.sw3 : RO m (swA ".805") 6 := hr.ro 15 (by simp [objs])
theorem BPr.sw4 : RO m (swA ".806") 6 := hr.ro 16 (by simp [objs])
theorem BPr.memR : RO m (fw m 8) 24 := hr.ro 17 (by simp [objs])
theorem BPr.pages : RO m (pagesP m) (24 * pagesN m) := hr.ro 18 (by simp [objs])
theorem BPr.progA : RO m (pw m 8) (40 * plen m) := hr.ro 19 (by simp [objs])
theorem BPr.outs : RO m (cw m 32) (200 * outN m) := hr.ro 20 (by simp [objs])
theorem BPr.zR : RO m (anA "33") 24 := hr.ro 21 (by simp [objs])
theorem BPr.kcR : RO m (anA "34") 416 := hr.ro 22 (by simp [objs])
theorem BPr.flR : RO m (anA "36") 32 := hr.ro 23 (by simp [objs])
theorem BPr.r37 : RO m (anA "37") 48 := hr.ro 24 (by simp [objs])
theorem BPr.r38 : RO m (anA "38") 72 := hr.ro 25 (by simp [objs])
theorem BPr.r39 : RO m (anA "39") 48 := hr.ro 26 (by simp [objs])
theorem BPr.invR : RO m (Labels.label F64Inv.tL).toBitVec 128 := hr.ro 27 (by simp [objs])

theorem BPr.rowsGpow : Apart (rowsP m) (4 * rowsN m) (gpowP m) (8 * gpowN m) :=
    hr.apart 7 8 (by decide) (by simp [objs])
theorem BPr.sp1 : Apart (cw m 48) 8 (cw m 64) 24 := hr.apart 3 5 (by decide) (by simp [objs])
theorem BPr.sp2 : Apart (cw m 56) 8 (cw m 64) 24 := hr.apart 4 5 (by decide) (by simp [objs])

end

end

end

end X86.Pilot.NC10RowPre
