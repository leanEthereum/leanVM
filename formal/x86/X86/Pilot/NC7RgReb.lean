module

public import X86.Pilot.NC7Round1
public import X86.Pilot.NC7RgLoc

/-!
# `New_call_7`: a task run as a range of its own

At task `g`'s head with memory `d`, the entry `reb m d g` (RSI `g`, memory `d`) starts a range at `g`: its frame
`XT (reb m d g) g'` holds every byte of `d` but the frame, the slots from `g` and the registry, so the earlier
slots, their blocks and every block live at the head stay as they are through the task. `PreR` holds there
(`preR_reb`) given the entry's `PreRC` (`PreR` with the closure apart from the slots), the head's facts `Hd` and the
closure as at the entry; the head converts (`th_reb`), and the task's end converts back (`th_back`, `x593_back`).
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1
  X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Round1

@[expose] public section

/-- Task `g`'s entry: RSI `g`, memory `d`. -/
def reb (m : MachineData) (d : DataMem) (g : Nat) : MachineData :=
  { m with regs := m.regs.set64 .rsi (BitVec.ofNat 64 g), dmem := d }

section
variable {m : MachineData} {d : DataMem} {g : Nat}

theorem reb_reg {r : Reg64} (h : Reg64.rsi ≠ r) : reg (reb m d g) r = reg m r := get64_set64_ne _ _ h
theorem reb_rsp : rspOf (reb m d g) = rspOf m := get64_set64_ne m.regs _ (by decide : Reg64.rsi ≠ .rsp)
theorem reb_dmem : (reb m d g).dmem = d := rfl
theorem reb_G : G (reb m d g) = G m := by unfold G; rw [reb_rsp]
theorem reb_clo : clo (reb m d g) = clo m := reb_reg (r := .rdi) (by decide)
theorem reb_e : eOf (reb m d g) = eOf m := by unfold eOf; rw [reb_reg (r := .rdx) (by decide)]
theorem reb_s (hg : g < 2 ^ 64) : sOf (reb m d g) = g := by
  unfold sOf reg
  rw [show (reb m d g).regs = m.regs.set64 .rsi (BitVec.ofNat 64 g) from rfl, get64_set64_self, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hg]

theorem slot_g (hs : sOf m ≤ g) : slot m g = slot m (sOf m) + BitVec.ofNat 64 (24 * (g - sOf m)) := by
  have h := slot_add hs 0
  rwa [BitVec.add_zero, Nat.add_zero] at h

theorem mapped_bytes {a : BitVec 64} {bs : List UInt8} (h : BytesAt m.dmem a bs) : Mapped m.dmem a bs.length :=
  fun i hi => by rw [h i hi]; rfl

end

variable [AllocModel]

theorem reb_WB {m : MachineData} {d : DataMem} {g : Nat} : WB (reb m d g) = WB m := by unfold WB; rw [reb_rsp]

/-- Task `g`'s head: the slots before `g` written, memory `d` kept and framed, the return address in place. -/
structure Hd (m : MachineData) (g : Nat) (d : DataMem) : Prop where
  lo : sOf m ≤ g
  hi : g < eOf m
  kept : Kept m.dmem d
  frame : SameOutside m.dmem d (XT m g)
  ret : word d (rspOf m) = word m.dmem (rspOf m)

variable [XHostV]

/-- `PreR`, the closure apart from the slots. -/
structure PreRC (m : MachineData) : Prop extends PreR m where
  oC : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (clo m) 32

section
variable {m : MachineData} {d : DataMem} {g : Nat}

theorem slot_nat (hpre : Pre m) (hs : sOf m ≤ g) (he : g < eOf m) :
    (slot m g).toNat = (slot m (sOf m)).toNat + 24 * (g - sOf m) := by
  have h := hpre.oNw
  unfold NoWrap at h
  rw [slot_g hs, toNat_add_ofNat _ _ (by have := Nat.mul_le_mul_left 24 (Nat.sub_lt_sub_right hs he); omega)]

/-- A range apart from the slots is apart from those from `g`. -/
theorem sub_ap (hpre : Pre m) (hs : sOf m ≤ g) (he : g < eOf m) {a : BitVec 64} {n : Nat}
    (h : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) a n) : Apart (slot m g) (24 * (eOf m - g)) a n := by
  have e := slot_nat hpre hs he
  unfold Apart at h ⊢
  rw [e]
  have : 24 * (g - sOf m) + 24 * (eOf m - g) = 24 * (eOf m - sOf m) := by omega
  omega

theorem sub_ap' (hpre : Pre m) (hs : sOf m ≤ g) (he : g < eOf m) {a : BitVec 64} {n : Nat}
    (h : Apart a n (slot m (sOf m)) (24 * (eOf m - sOf m))) : Apart a n (slot m g) (24 * (eOf m - g)) :=
  (sub_ap hpre hs he h.symm).symm

/-- A byte of a region the entry reads and no step writes: as at the entry. -/
theorem same_get (hpre : Pre m) (hd : Hd m g d) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) (hn : NoWrap a n)
    (hW : Apart (WB m) (WIN + 41720) a n) (hO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) a n)
    (hR : Apart base size a n) {i : Nat} (hi : i < n) :
    d.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) :=
  hd.frame _ (notXT hpre hm hn hW hO hR (Nat.le_of_lt hd.hi) i hi)

theorem same_word (hpre : Pre m) (hd : Hd m g d) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) (hn : NoWrap a n)
    (hW : Apart (WB m) (WIN + 41720) a n) (hO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) a n)
    (hR : Apart base size a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same_get hpre hd hm hn hW hO hR (by omega)

theorem same_bytes (hpre : Pre m) (hd : Hd m g d) {a : BitVec 64} {bs : List UInt8} {n : Nat} (hl : bs.length = n)
    (hb : BytesAt m.dmem a bs) (hn : NoWrap a n) (hW : Apart (WB m) (WIN + 41720) a n)
    (hO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) a n) (hR : Apart base size a n) : BytesAt d a bs :=
  fun i hi => (same_get hpre hd (hl ▸ mapped_bytes hb) hn hW hO hR (hl ▸ hi)).trans (hb i hi)

/-! ## The entry's values at task `g`'s entry -/

theorem cw (hpre : PreRC m) (hd : Hd m g d) {o : Nat} (ho : o + 8 ≤ 32) :
    word d (clo m + BitVec.ofNat 64 o) = word m.dmem (clo m + BitVec.ofNat 64 o) :=
  same_word hpre.toPre hd hpre.cMap hpre.cNw hpre.fC hpre.oC hpre.rC ho

theorem e_dP (hpre : PreRC m) (hd : Hd m g d) : depthP (reb m d g) = depthP m := by
  have h := cw hpre hd (o := 0) (by decide)
  rw [BitVec.add_zero] at h
  exact (congrArg (word d) reb_clo).trans h

theorem e_iP (hpre : PreRC m) (hd : Hd m g d) : inpP (reb m d g) = inpP m :=
  (congrArg (fun a => word d (a + BitVec.ofNat 64 8)) reb_clo).trans (cw hpre hd (by decide))

theorem e_kP (hpre : PreRC m) (hd : Hd m g d) : keepP (reb m d g) = keepP m :=
  (congrArg (fun a => word d (a + BitVec.ofNat 64 16)) reb_clo).trans (cw hpre hd (by decide))

theorem e_oP (hpre : PreRC m) (hd : Hd m g d) : outP (reb m d g) = outP m :=
  (congrArg (fun a => word d (a + BitVec.ofNat 64 24)) reb_clo).trans (cw hpre hd (by decide))

theorem e_inW (hpre : PreRC m) (hd : Hd m g d) {i : Nat} (hi : i < 4) : inW (reb m d g) i = inW m i := by
  show word d (inpP (reb m d g) + _) = _
  rw [e_iP hpre hd]
  exact same_word hpre.toPre hd hpre.iMap hpre.iNw hpre.fI hpre.oI hpre.rI (by omega)

theorem e_depth (hpre : PreRC m) (hd : Hd m g d) : depthOf (reb m d g) = depthOf m := by
  show (word d (depthP (reb m d g))).toNat = _
  rw [e_dP hpre hd]
  have h := same_word hpre.toPre hd hpre.dMap hpre.dNw hpre.fD hpre.oD hpre.rD (o := 0) (by decide)
  rw [BitVec.add_zero] at h
  rw [h]
  rfl

theorem e_keepB (hpre : PreRC m) (hd : Hd m g d) : keepB (reb m d g) = keepB m := by
  show (d.get? (keepP (reb m d g))).getD 0 = _
  rw [e_kP hpre hd]
  have h := same_get hpre.toPre hd hpre.kMap hpre.kNw hpre.fK hpre.oK hpre.rK (i := 0) (by decide)
  rw [BitVec.add_zero] at h
  rw [h]
  rfl

theorem e_keep (hpre : PreRC m) (hd : Hd m g d) : keepOf (reb m d g) = keepOf m := by
  unfold keepOf
  rw [e_keepB hpre hd]

theorem e_len (hpre : PreRC m) (hd : Hd m g d) : lenOf (reb m d g) = lenOf m := by
  unfold lenOf
  rw [e_depth hpre hd, e_keep hpre hd]

theorem e_dataP (hpre : PreRC m) (hd : Hd m g d) : dataP (reb m d g) = dataP m := by
  unfold dataP
  rw [e_inW hpre hd (i := 0) (by decide), e_inW hpre hd (i := 1) (by decide)]

theorem e_dataN (hpre : PreRC m) (hd : Hd m g d) : dataN (reb m d g) = dataN m := by
  unfold dataN
  rw [e_inW hpre hd (i := 0) (by decide), e_inW hpre hd (i := 1) (by decide), e_inW hpre hd (i := 2) (by decide)]

theorem e_slot (hpre : PreRC m) (hd : Hd m g d) (g' : Nat) : slot (reb m d g) g' = slot m g' := by
  unfold slot
  rw [e_oP hpre hd]

/-- The data's word `j`, inside the data. -/
theorem e_data (hpre : PreRC m) (hd : Hd m g d) {j : Nat} (hj : 8 * j + 8 ≤ dataN m) :
    word d (dataP m + BitVec.ofNat 64 (8 * j)) = word m.dmem (dataP m + BitVec.ofNat 64 (8 * j)) :=
  same_word hpre.toPre hd hpre.xMap hpre.xNw hpre.fX hpre.oX hpre.rX hj

/-- The inputs' first 25 lanes as at the entry. -/
theorem e_inp (hpre : PreRC m) (hd : Hd m g d) : ∀ i l, l < 25 → inpOf (reb m d g) i l = inpOf m i l := by
  intro i l hl
  have h0 := e_inW hpre hd (i := 0) (by decide)
  have h1 := e_inW hpre hd (i := 1) (by decide)
  have h2 := e_inW hpre hd (i := 2) (by decide)
  have h3 := e_inW hpre hd (i := 3) (by decide)
  have hc := hpre.cnt
  unfold inpOf
  rw [h0, h1, h2, h3]
  by_cases hz : inW m 0 ≠ 0
  · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]
    unfold committed
    by_cases hi : i < (inW m 3).toNat
    · simp only [hi, ↓reduceIte]
      obtain ⟨c1, c2⟩ := hc hz
      have hl' := Nat.mul_le_mul_right (inW m 2).toNat (show l ≤ 24 by omega)
      have e := e_data hpre hd (j := l * (inW m 2).toNat + i) (by
        unfold dataN; simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]; omega)
      unfold dataP at e
      simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte] at e
      exact e
    · simp only [hi, ↓reduceIte]
  · simp only [hz, ↓reduceIte]
    unfold rows
    by_cases hi : i < (inW m 2).toNat
    · simp only [hi, ↓reduceIte]
      have e := e_data hpre hd (j := 25 * i + l) (by unfold dataN; simp only [hz, ↓reduceIte]; omega)
      unfold dataP at e
      simp only [hz, ↓reduceIte] at e
      exact e
    · simp only [hi, ↓reduceIte]

theorem e_outW (hpre : PreRC m) (hd : Hd m g d) (g' j : Nat) : outW (reb m d g) g' j = outW m g' j := by
  unfold outW
  rw [e_depth hpre hd, e_keep hpre hd]
  exact outWord_congr (e_inp hpre hd) _ _ _ _

omit [XHostV] in
theorem e_wsX (hd : Hd m g d) : wsX (reb m d g) = wsX m := by
  unfold wsX
  rw [reb_reg (r := .rbx) (by decide), reb_reg (r := .r12) (by decide), reb_reg (r := .r13) (by decide),
    reb_reg (r := .r14) (by decide), reb_reg (r := .r15) (by decide), reb_reg (r := .rbp) (by decide), reb_rsp,
    reb_dmem, hd.ret]

theorem e_wsG (hpre : PreRC m) (hd : Hd m g d) (g' : Nat) : wsG (reb m d g) g' = wsG m g' := by
  unfold wsG wsE
  rw [e_wsX hd, e_oP hpre hd, e_kP hpre hd, e_iP hpre hd, e_dP hpre hd, reb_reg (r := .rdx) (by decide)]

end

end

end X86.Pilot.NC7Rg
