module

public import X86.Pilot.ExecScalarsJt

/-!
# `cpu::execute::execute_scalars`: the read-only tables placed by the image

`ImgOk m`: the image loaded, each item at its address in the binary (`AtBinary`), and every item apart from the stack
window, the allocator's registry and the program's bytes the fetch reads, as the end statement's `Args` states them
(`stackImage`, `gImage`). `jtOk_img` derives `JtOk` from it: each table's placement (no wrap, apart, aligned, below
`2^32`) from its item's address in the binary, decided (`itemOk`, `apartI`, `alignI`).
-/

namespace X86.Pilot.ExecScalarsImg

open X86 X86.Alloc X86.AllocModel X86.Code X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsJt

@[expose] public section

/-- The item at `l` found, ending below `2 ^ 64`, at least `n > 0` bytes. -/
noncomputable def itemOk (l : Label) (n : Nat) : Bool :=
  match image.find l with
  | some (ds, a) => decide (a + usizes ds < 2 ^ 64) && decide (n ≤ usizes ds) && decide (0 < n)
  | none => false

/-- The item at `l` found, ending below `2 ^ 64` after `n` bytes (its directives not evaluated). -/
noncomputable def addrI (l : Label) (n : Nat) : Bool :=
  match image.find l with
  | some (_, a) => decide (a + n < 2 ^ 64)
  | none => false

/-- The item at `l`, ending below `2 ^ 64`, at least `n` bytes. -/
def ItemP (l : Label) (n : Nat) : Prop :=
  ∃ ds a, image.find l = some (ds, a) ∧ a + usizes ds < 2 ^ 64 ∧ n ≤ usizes ds

/-- The items at `l` and `l'` apart over `n` and `n'` bytes. -/
noncomputable def apartI (l l' : Label) (n n' : Nat) : Bool :=
  match image.find l, image.find l' with
  | some (_, a), some (_, b) => decide (a + n ≤ b ∨ b + n' ≤ a)
  | _, _ => false

/-- The item at `l` ends by `2 ^ 32` after `n` bytes. -/
noncomputable def lowI (l : Label) (n : Nat) : Bool :=
  match image.find l with
  | some (_, a) => decide (a + n ≤ 2 ^ 32)
  | none => false

/-- The item at `l` is `16`-byte aligned. -/
noncomputable def alignI (l : Label) : Bool :=
  match image.find l with
  | some (_, a) => decide (a < 2 ^ 64 ∧ a % 2 ^ 4 = 0)
  | none => false

theorem item_of {l : Label} {n : Nat} (h : itemOk l n = true) : ItemP l n := by
  unfold itemOk at h
  split at h
  · rename_i ds a hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨ds, a, hf, h.1.1, h.1.2⟩
  · cases h

theorem addr_of {l : Label} {n : Nat} (h : addrI l n = true) :
    ∃ ds a, image.find l = some (ds, a) ∧ a + n < 2 ^ 64 := by
  unfold addrI at h
  split at h
  · rename_i ds a hf
    simp only [decide_eq_true_eq] at h
    exact ⟨ds, a, hf, h⟩
  · cases h

theorem usizes_of : ∀ {ds : List Directive} {bs : List UInt8}, constBytes ds = some bs → usizes ds = bs.length
  | [], bs, h => by cases h; rfl
  | .label _ :: ds, bs, h => by
    have := usizes_of (ds := ds) h
    simp only [usizes, List.map_cons, List.sum_cons, usize] at this ⊢
    omega
  | .byteArray arr :: ds, bs, h => by
    obtain ⟨bs', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    have := usizes_of h1
    simp only [usizes, List.map_cons, List.sum_cons, usize] at this ⊢
    rw [this, List.length_append, Array.length_toList]
    rfl
  | .instr _ :: _, _, h => by cases h
  | .word _ _ :: _, _, h => by cases h

/-- A large item: its size from its bytes, its address decided alone. -/
theorem big_of {l : Label} {bs : List UInt8} (hc : (image.find l).bind (constBytes ·.1) = some bs)
    (ha : addrI l bs.length = true) : ItemP l bs.length := by
  obtain ⟨ds, a, hf, hlt⟩ := addr_of ha
  rw [hf] at hc
  have hu := usizes_of (ds := ds) hc
  exact ⟨ds, a, hf, by omega, by omega⟩

variable [XHost]

theorem lab_nat (hb : image.AtBinary) {l : Label} {ds : List Directive} {a : Nat} (hf : image.find l = some (ds, a))
    (ha : a < 2 ^ 64) : (Labels.label l).toBitVec.toNat = a := by
  rw [DataTree.All.find hb hf, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega

theorem nw_of (hb : image.AtBinary) {l : Label} {n : Nat} (h : ItemP l n) :
    NoWrap (Labels.label l).toBitVec n := by
  obtain ⟨ds, a, hf, h1, h2⟩ := h
  rw [NoWrap, lab_nat hb hf (by omega)]
  omega

/-- An item's part apart from a range every item is apart from. -/
theorem ap_of {B : BitVec 64} {nB : Nat}
    (hA : image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) B nB) {l : Label} {n : Nat}
    (h : ItemP l n) : Apart (Labels.label l).toBitVec n B nB := by
  obtain ⟨ds, a, hf, -, h2⟩ := h
  exact (DataTree.All.find hA hf).mono h2 (Nat.le_refl _)

theorem apart_of (hb : image.AtBinary) {l l' : Label} {n n' : Nat} (h : apartI l l' n n' = true)
    (h1 : addrI l 0 = true) (h2 : addrI l' 0 = true) :
    Apart (Labels.label l).toBitVec n (Labels.label l').toBitVec n' := by
  obtain ⟨ds, a, hf, ha⟩ := addr_of h1
  obtain ⟨ds', b, hf', hb'⟩ := addr_of h2
  unfold apartI at h
  rw [hf, hf'] at h
  simp only [decide_eq_true_eq] at h
  rw [Apart, lab_nat hb hf (by omega), lab_nat hb hf' (by omega)]
  exact h

theorem low_of (hb : image.AtBinary) {l : Label} {n : Nat} (h : lowI l n = true) (h1 : addrI l 0 = true) :
    (Labels.label l).toBitVec.toNat + n ≤ 2 ^ 32 := by
  obtain ⟨ds, a, hf, ha⟩ := addr_of h1
  unfold lowI at h
  rw [hf] at h
  simp only [decide_eq_true_eq] at h
  rw [lab_nat hb hf (by omega)]
  exact h

theorem al_of (hb : image.AtBinary) {l : Label} (h : alignI l = true) : (Labels.label l).toBitVec.toNat % 16 = 0 := by
  unfold alignI at h
  split at h
  · rename_i ds a hf
    refine DataTree.AtBinary.aligned hb (k := 4) ?_
    rw [hf]
    exact congrArg some h
  · cases h

variable [AllocModel]

/-- **The image's placement** the loop's tables need: loaded, each item at its address in the binary, every item apart
from the stack window, the allocator's registry, the program's header and its records. -/
structure ImgOk (m : MachineData) : Prop where
  img : ImageLoaded m
  atB : image.AtBinary
  w : image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (Wn m) nWn
  g : image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) base size
  p : image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (progP m) 24
  r : ∀ pc < (ctx m).nops, image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (opA m pc) 40

omit [XHost] [AllocModel] in
theorem data_size (b : ByteArray) : b.data.size = b.size := by cases b; rfl

omit [XHost] [AllocModel] in
/-- The tables' items, decided. -/
theorem items : itemOk jtL 48 = true ∧ itemOk ".LCPI301_0" 16 = true ∧ itemOk MemCell.Ld 24 = true ∧
    itemOk F128Inv.tL 16 = true ∧ itemOk F64Inv.tL 128 = true ∧ addrI GPow.loL 524288 = true ∧
    addrI GPow.hiL 524288 = true ∧ itemOk GPow.mL 8 = true ∧ itemOk LanesOfCells.tL 832 = true ∧
    itemOk ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu7execute15execute_scalars" 3 = true ∧
    itemOk ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.34" 416 = true ∧ itemOk KeccakF.rcL 192 = true := by
  decide +kernel

omit [XHost] [AllocModel] in
theorem pairs : apartI GPow.loL GPow.hiL 524288 524288 = true ∧
    apartI ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu7execute15execute_scalars"
      ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.34" 3 416 = true ∧ lowI MemCell.Ld 24 = true ∧
    alignI ".LCPI301_0" = true ∧ alignI F128Inv.tL = true ∧ addrI GPow.loL 0 = true ∧ addrI GPow.hiL 0 = true ∧
    addrI ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu7execute15execute_scalars" 0 = true ∧
    addrI ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.34" 0 = true ∧ addrI MemCell.Ld 0 = true := by
  decide +kernel

/-- **`JtOk` from the image's placement.** -/
theorem jtOk_img {m : MachineData} (h : ImgOk m) : JtOk m := by
  obtain ⟨i1, i2, i3, i4, i5, a6, a7, i8, i9, i10, i11, i12⟩ := items
  have e6 : (X86.Tables.gLow.data.toList ++ []).length = 524288 := by
    rw [List.append_nil, Array.length_toList, data_size, X86.Tables.gLow_size]
  have e7 : (X86.Tables.gHigh.data.toList ++ []).length = 524288 := by
    rw [List.append_nil, Array.length_toList, data_size, X86.Tables.gHigh_size]
  have i6 : ItemP GPow.loL 524288 := e6 ▸ big_of (l := GPow.loL) rfl (by rw [e6]; exact a6)
  have i7 : ItemP GPow.hiL 524288 := e7 ▸ big_of (l := GPow.hiL) rfl (by rw [e7]; exact a7)
  replace i1 := item_of i1
  replace i2 := item_of i2
  replace i3 := item_of i3
  replace i4 := item_of i4
  replace i5 := item_of i5
  replace i8 := item_of i8
  replace i9 := item_of i9
  replace i10 := item_of i10
  replace i11 := item_of i11
  replace i12 := item_of i12
  obtain ⟨p1, p2, p3, p4, p5, q6, q7, q10, q11, q3⟩ := pairs
  have hb := h.atB
  exact jtOk_of h.img (nw_of hb i1) (ap_of h.w i1) (ap_of h.g i1) (ap_of h.p i1) (fun pc hpc => ap_of (h.r pc hpc) i1)
    (nw_of hb i2) (al_of hb p4) (ap_of h.w i2) (ap_of h.g i2) (low_of hb p3 q3) (ap_of h.w i3) (ap_of h.g i3)
    (nw_of hb i4) (al_of hb p5) (ap_of h.w i4) (ap_of h.g i4) (nw_of hb i5) (ap_of h.w i5) (ap_of h.g i5)
    (nw_of hb i6) (nw_of hb i7) (nw_of hb i8) (ap_of h.w i6) (ap_of h.w i7) (ap_of h.w i8) (ap_of h.g i6)
    (ap_of h.g i7) (ap_of h.g i8) (apart_of hb p1 q6 q7) (nw_of hb i9) (ap_of h.w i9) (ap_of h.g i9)
    (nw_of hb i10) (ap_of h.w i10) (ap_of h.g i10) (nw_of hb i11) (ap_of h.w i11) (ap_of h.g i11)
    (apart_of hb p2 q10 q11) (nw_of hb i12) (ap_of h.w i12) (ap_of h.g i12)

end

end X86.Pilot.ExecScalarsImg
