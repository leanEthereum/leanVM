module

public import X86.Pilot.TensorDefs

/-!
# `whir_induce::tensor`: facts the steps share

`s`'s element kept (`x_of`), its region (`sElem`), the capacity test (`grow_iff`), a born block's bytes outside every
range of the entry's data memory (`blk_out`).
-/

namespace X86.Pilot.Tensor

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

section
variable [AllocModel]

/-- `s[i]`'s bytes. -/
theorem sElem {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < nOf m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (sOf m + BitVec.ofNat 64 (8 * i)) 8 ∧ NoWrap (sOf m + BitVec.ofNat 64 (8 * i)) 8 ∧
      (sOf m + BitVec.ofNat 64 (8 * i)).toNat = (sOf m).toNat + 8 * i := by
  have sN := hpre.sNw
  unfold NoWrap at sN
  have e : (sOf m + BitVec.ofNat 64 (8 * i)).toNat = (sOf m).toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  refine ⟨?_, by unfold NoWrap; omega, e⟩
  exact (mapped_sub hpre.sMap hpre.sNw (by omega) (by omega)).of_kept hk

/-- A byte of `s` is outside `Fr`. -/
theorem s_out {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < 8 * nOf m) :
    ¬Fr m (sOf m + BitVec.ofNat 64 j) := by
  obtain ⟨hW, -, hs0, hr8⟩ := hpre.nat
  have sN := hpre.sNw
  have sW := hpre.sW
  have sG := hpre.sG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0
  unfold Apart at sW sG
  have e : (sOf m + BitVec.ofNat 64 j).toNat = (sOf m).toNat + j := toNat_add_ofNat _ _ (by omega)
  rintro (h | h | h)
  · have := hpre.sMap j hj
    rw [h] at this
    exact absurd this (by decide)
  · rw [inRange_iff b0, e] at h
    omega
  · rw [inRange_iff (hpre.stk.wNw.mono (by omega)), e] at h
    omega

/-- **`s[i]` as at the entry**, through a frame within `Fr`. -/
theorem x_of {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < nOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m)) : word d (sOf m + BitVec.ofNat 64 (8 * i)) = xAt m i :=
  hf.word fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact s_out hpre (by omega)

/-- A byte of a born block is not a byte of a range of data memory at the entry. -/
theorem blk_out {m : MachineData} {d : DataMem} {p a : BitVec 64} {c n : Nat} (hb : Blk m d p c)
    (hm : Mapped m.dmem a n) {j : Nat} (hj : j < n) : ¬InRange p (c * 8) (a + BitVec.ofNat 64 j) :=
  born_not hb.born (hm j hj)

omit [AllocModel] in
theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hm _ hq
  rwa [e] at this

/-- **A born block's words through a frame** of bytes that were data memory at the entry. -/
theorem vals_keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {c n : Nat} (hb : Blk m d p c)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → (m.dmem.get? q).isSome) (hn : n ≤ c) :
    vals d' p n = vals d p n := by
  unfold vals
  refine List.map_congr_left fun j hj => hf.word fun t ht hx => ?_
  have hj' := List.mem_range.mp hj
  have := hX _ hx
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb.born _ (by omega)] at this
  exact absurd this (by decide)

/-- The frame's first `o` bytes were data memory at the entry. -/
theorem frame_in {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 104) {q : BitVec 64}
    (hq : InRange (B m) o q) : (m.dmem.get? q).isSome :=
  have hs96 : Stk 96 m := Stk.mono hpre.stk (by have := hpre.stk.sp; omega)
  mapped_in (hs96.frame.1.mono ho) hq

/-- **`Core` through a step that writes the return slot only** (and the registry kept). -/
theorem Core.slot {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {c ln : Nat} {d d' : MachineData}
    (hc : Core m i p c ln d) (hf : SameOutside d.dmem d'.dmem (InRange (B m) 8))
    (hcf : CallFrame m (B m) (ws m) d') (hr14 : reg d' .r14 = reg d .r14) (hl : ∀ q, live d'.dmem q = live d.dmem q)
    (hk : Kept d.dmem d'.dmem) : Core m i p c ln d' := by
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  have hRn : NoWrap (B m) 104 := (Stk.mono hpre.stk (fr := 96) (by omega)).frame.2
  have hRn' := hRn
  unfold NoWrap at hRn'
  have hwd : ∀ o, 8 ≤ o → o + 8 ≤ 104 → word d'.dmem (B m + BitVec.ofNat 64 o) =
      word d.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    hf.word (a := B m + BitVec.ofNat 64 o) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hRn.mono (by decide)),
        toNat_add_ofNat _ _ (by omega)]
      omega
  refine ⟨hc.lt, hr14.trans hc.r14, hcf, (hwd 8 (by decide) (by decide)).trans hc.w8,
    (hwd 16 (by decide) (by decide)).trans hc.w16, (hwd 24 (by decide) (by decide)).trans hc.w24,
    (hwd 32 (by decide) (by decide)).trans hc.w32, (hwd 40 (by decide) (by decide)).trans hc.w40,
    hc.blk.keep hl hk, (hc.fr.trans hf).mono fun q hq => hq.elim id fun h => ?_⟩
  exact .inr (.inr (inW_of hpre (a := B m) (n := 8) (by omega) (by omega) h))

/-- **`Core` through a step whose frame misses the locals** and lies in `Fr`. -/
theorem Core.frame {m : MachineData} {i : Nat} {p : BitVec 64} {c ln : Nat} {d d' : MachineData}
    (hc : Core m i p c ln d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hXw : ∀ j, 8 ≤ j → j < 48 → ¬X (B m + BitVec.ofNat 64 j)) (hXF : ∀ q, X q → Fr m q)
    (hcf : CallFrame m (B m) (ws m) d') (hr14 : reg d' .r14 = reg d .r14) (hl : ∀ q, live d'.dmem q = live d.dmem q)
    (hk : Kept d.dmem d'.dmem) : Core m i p c ln d' := by
  have hwd : ∀ o, 8 ≤ o → o + 8 ≤ 48 → word d'.dmem (B m + BitVec.ofNat 64 o) =
      word d.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    hf.word (a := B m + BitVec.ofNat 64 o) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hXw _ (by omega) (by omega)
  exact ⟨hc.lt, hr14.trans hc.r14, hcf, (hwd 8 (by decide) (by decide)).trans hc.w8,
    (hwd 16 (by decide) (by decide)).trans hc.w16, (hwd 24 (by decide) (by decide)).trans hc.w24,
    (hwd 32 (by decide) (by decide)).trans hc.w32, (hwd 40 (by decide) (by decide)).trans hc.w40,
    hc.blk.keep hl hk, (hc.fr.trans hf).mono fun q hq => hq.elim id (hXF q)⟩

/-- **`Core` through such a step into the next outer element.** -/
theorem Core.move {m : MachineData} {i : Nat} {p : BitVec 64} {c ln : Nat} {d d' : MachineData}
    (hc : Core m i p c ln d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hXw : ∀ j, 8 ≤ j → j < 48 → ¬X (B m + BitVec.ofNat 64 j)) (hXF : ∀ q, X q → Fr m q)
    (hcf : CallFrame m (B m) (ws m) d') (hl : ∀ q, live d'.dmem q = live d.dmem q) (hk : Kept d.dmem d'.dmem)
    {i' : Nat} (hi' : i' < nOf m) (hr14 : reg d' .r14 = sOf m + BitVec.ofNat 64 (8 * i')) {ln' : Nat}
    (hln : ln' = ln) : Core m i' p c ln' d' := by
  subst hln
  have hwd : ∀ o, 8 ≤ o → o + 8 ≤ 48 → word d'.dmem (B m + BitVec.ofNat 64 o) =
      word d.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    hf.word (a := B m + BitVec.ofNat 64 o) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hXw _ (by omega) (by omega)
  exact ⟨hi', hr14, hcf, (hwd 8 (by decide) (by decide)).trans hc.w8,
    (hwd 16 (by decide) (by decide)).trans hc.w16, (hwd 24 (by decide) (by decide)).trans hc.w24,
    (hwd 32 (by decide) (by decide)).trans hc.w32, (hwd 40 (by decide) (by decide)).trans hc.w40,
    hc.blk.keep hl hk, (hc.fr.trans hf).mono fun q hq => hq.elim id (hXF q)⟩

end

/-- **The capacity test**: `len > cap - len`, for `len <= cap`. -/
theorem grow_iff [Labels] {E : Env} {b : Bool} {c L : Nat} (hc : c < 2 ^ 64) (hL : L ≤ c)
    (hx : E.regs .rbx = BitVec.ofNat 64 c) (hp : E.regs .rbp = BitVec.ofNat 64 L)
    (h : (SBool.and (.not (.cmp .ult .W64 (.reg .rbp) (.bin .sub .W64 (.reg .rbx) (.reg .rbp))))
      (.not (.cmp .eq .W64 (.reg .rbp) (.bin .sub .W64 (.reg .rbx) (.reg .rbp))))).eval E = b) :
    b = true ↔ c < 2 * L := by
  have hsub : (BinOp.apply .sub .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 L)).toNat = c - L := by
    rw [X86.Cfg.subN hL, BitVec.toNat_ofNat]
    omega
  simp only [SBool.eval, Sym.eval, hx, hp, GrowAmortized.ult_eq, GrowAmortized.eq_eq, hsub, BitVec.toNat_ofNat] at h
  rw [← h]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

end

end X86.Pilot.Tensor
