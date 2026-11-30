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

/-- The objects the row reads, at the entry: `&n_rows`, `self`, `&table`, `skip`'s ends, `padding` (the vector), the
table's trace rows (the vector, its words), `gpow`, `padding`'s words, `program`, the stacked bytecode, the switch
tables. -/
def objs [Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(cw m 8, 8), (cw m 16, 40), (cw m 24, 1), (cw m 48, 8), (cw m 56, 8), (cw m 64, 24), (rowsE m, 24),
    (rowsP m, 4 * rowsN m), (gpowP m, 8 * gpowN m), (padP m, 8 * padN m), (fw m 32, 128),
    (pw m 112, 8 * (pw m 120).toNat), (swA "", 6), (swA ".803", 6), (swA ".804", 6), (swA ".805", 6),
    (swA ".806", 6)]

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

theorem BPr.rowsGpow : Apart (rowsP m) (4 * rowsN m) (gpowP m) (8 * gpowN m) :=
    hr.apart 7 8 (by decide) (by simp [objs])
theorem BPr.sp1 : Apart (cw m 48) 8 (cw m 64) 24 := hr.apart 3 5 (by decide) (by simp [objs])
theorem BPr.sp2 : Apart (cw m 56) 8 (cw m 64) 24 := hr.apart 4 5 (by decide) (by simp [objs])

end

end

end

end X86.Pilot.NC10RowPre
