module

public import X86.Pilot.NC37H5

/-!
# `induce_basis`' tables task: slot `i` written

`bs_slot`: a step writing output slot `i` (and nothing else) with `Vec { cL, pL, L8 }` and `Vec { nH, pH, nH }` over the
query's `low` and `high` blocks turns `Bs` for `s..i` into `Bs` for `s..i + 1`.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem inRange_add' {q : BitVec 64} {n o t : Nat} (hq : NoWrap q n) (ho : o + 8 ≤ n) (ht : t < 8) :
    InRange q n (q + BitVec.ofNat 64 o + BitVec.ofNat 64 t) := by
  rw [← add_ofNat_add]
  exact inRange_add hq (by omega)

/-- Slot `i`'s bytes are output bytes. -/
theorem slot_out {m : MachineData} (hpre : Pre m) {i : Nat} (hsi : sOf m ≤ i) (hie : i < eOf m) {a : BitVec 64}
    (h : InRange (outE m i) 48 a) : InRange (outE m (sOf m)) (48 * (i + 1 - sOf m)) a := by
  have hn := hpre.oNw
  unfold NoWrap at hn
  have e1 := outE_nat hpre hsi hie
  have hl : 48 * (i - sOf m + 1) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  have hl2 : 48 * (i + 1 - sOf m) = 48 * (i - sOf m) + 48 := by
    rw [show i + 1 - sOf m = i - sOf m + 1 by omega, Nat.mul_succ]
  rw [inRange_iff (by omega_only [e1, hn, hl]), e1] at h
  rw [inRange_iff (by omega_only [hn, hl, hl2]), hl2]
  omega_only [h]

/-- Slot `i`'s bytes miss the outputs `s..i`. -/
theorem slot_not_out {m : MachineData} (hpre : Pre m) {i : Nat} (hsi : sOf m ≤ i) (hie : i < eOf m) {a : BitVec 64}
    (h : InRange (outE m i) 48 a) : ¬InRange (outE m (sOf m)) (48 * (i - sOf m)) a := by
  have hn := hpre.oNw
  unfold NoWrap at hn
  have e1 := outE_nat hpre hsi hie
  have hl : 48 * (i - sOf m + 1) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  rw [inRange_iff (by omega_only [e1, hn, hl]), e1] at h
  rw [inRange_iff (by omega_only [hn, hl])]
  omega_only [h]

/-- **Slot `i` written**: `Bs` for `s..i + 1`. -/
theorem bs_slot {m : MachineData} (hpre : Pre m) {i : Nat} (hsi : sOf m ≤ i) (hie : i < eOf m) {d d' : MachineData}
    (hbs : Bs m i d) {cL : Nat} {pL pH : BitVec 64} (hfb : FB m i [(pL, cL * 8), (pH, nH m * 16)] d.dmem)
    (hc63 : cL * 8 < 2 ^ 63) (hle : L8 m ≤ cL) (hlv : vals d.dmem pL (L8 m) = lowL m i)
    (hhw : ∀ j < nH m, ∀ h < 2, word d.dmem (pH + BitVec.ofNat 64 (16 * j + 8 * h)) = hiW m i j h)
    (hcf : CallFrame m (B m) (ws m) d') (hf : SameOutside d.dmem d'.dmem (InRange (outE m i) 48))
    (hk : Kept d.dmem d'.dmem)
    (hw : WordsAt d'.dmem (outE m i) [(0, BitVec.ofNat 64 cL), (8, pL), (16, BitVec.ofNat 64 (L8 m)),
      (24, BitVec.ofNat 64 (nH m)), (32, pH), (40, BitVec.ofNat 64 (nH m))]) :
    Bs m (i + 1) d' := by
  have hkm := hbs.cf.kept
  have wNw := hpre.stk.wNw
  rw [show W 664 m = Wn m from rfl] at wNw
  have hS : ∀ a, InRange (outE m i) 48 a → (m.dmem.get? a).isSome ∧ ¬InRange base size a ∧
      ¬InRange (Wn m) (stack + 672) a := fun a h => by
    have ho' : InRange (outE m (sOf m)) (48 * (eOf m - sOf m)) a := by
      have h2 := slot_out hpre hsi hie h
      have hn := hpre.oNw
      unfold NoWrap at hn
      have hl : 48 * (i + 1 - sOf m) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
      rw [inRange_iff (by omega_only [hn, hl])] at h2 ⊢
      omega_only [h2, hl]
    exact ⟨mapped_at hpre.oMap ho', not_both hpre.oG hpre.oNw base_nw ho', not_both hpre.oW hpre.oNw wNw ho'⟩
  have hlvd : ∀ a, live d'.dmem a = live d.dmem a := live_nreg hf fun a h => (hS a h).2.1
  have hblk : ∀ {q : BitVec 64} {n : Nat}, Blk m d.dmem q n → ∀ a, InRange q n a → ¬InRange (outE m i) 48 a :=
    fun hb a ha hx => by
      have := (hS a hx).1
      rw [blk_none hb ha] at this
      exact absurd this (by decide)
  have hwd : ∀ o, o + 8 ≤ 48 → ∀ v, (o, v) ∈ ([(0, BitVec.ofNat 64 cL), (8, pL), (16, BitVec.ofNat 64 (L8 m)),
      (24, BitVec.ofNat 64 (nH m)), (32, pH), (40, BitVec.ofNat 64 (nH m))] : List (Nat × BitVec 64)) →
      word d'.dmem (outE m i + BitVec.ofNat 64 o) = v := fun o _ v hv => hw (o, v) hv
  have hcap : capL m d'.dmem i = cL := by
    unfold capL
    rw [show outE m i = outE m i + BitVec.ofNat 64 0 from (add_ofNat_zero _).symm,
      hwd 0 (by decide) (BitVec.ofNat 64 cL) (by simp),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hc63])]
  have hpL : ptrL m d'.dmem i = pL := hwd 8 (by decide) pL (by simp)
  have hpH : ptrH m d'.dmem i = pH := hwd 32 (by decide) pH (by simp)
  have hbk : bk m d'.dmem i = [(pL, cL * 8), (pH, nH m * 16)] := by unfold bk; rw [hcap, hpL, hpH]
  have mL : (pL, cL * 8) ∈ [(pL, cL * 8), (pH, nH m * 16)] := by simp
  have mH : (pH, nH m * 16) ∈ [(pL, cL * 8), (pH, nH m * 16)] := by simp
  have hBL := hfb.blk _ mL
  have hBH := hfb.blk _ mH
  have hd2 := hbs.done.keep2 hpre (Nat.le_of_lt hie) hf (fun a ha hx => slot_not_out hpre hsi hie hx ha)
    (fun i' h1 h2 x hx a ha => hblk (bk_base hbs.done h1 h2 hx).2.1 a ha)
    (fun i' h1 h2 x hx => (bk_base hbs.done h1 h2 hx).2.1.map.of_kept hk) (fun _ _ _ x _ => hlvd x.1)
  have hbkd : ∀ i', sOf m ≤ i' → i' < i → bk m d'.dmem i' = bk m d.dmem i' := fun i' h1 h2 =>
    bk_gen hpre hf (Nat.le_of_lt hie) (fun a ha hx => slot_not_out hpre hsi hie hx ha) h1 h2
  have hslot : Slot m d'.dmem i := by
    refine ⟨by rw [hcap]; exact hc63, by rw [hcap]; exact hle, by rw [hcap, hpL]; exact hBL.keep hk (hlvd _),
      hwd 16 (by decide) (BitVec.ofNat 64 (L8 m)) (by simp), ?_, hwd 24 (by decide) (BitVec.ofNat 64 (nH m)) (by simp),
      by rw [hpH]; exact hBH.keep hk (hlvd _),
      hwd 40 (by decide) (BitVec.ofNat 64 (nH m)) (by simp), fun j hj h hh => ?_, ?_⟩
    · rw [hpL, vals_of (fun o ho => hf.word fun t ht => hblk hBL _ (inRange_add' hBL.nw ho ht))
        (by have : L8 m * 8 ≤ cL * 8 := Nat.mul_le_mul_right _ hle; omega)]
      exact hlv
    · rw [hpH, hf.word fun t ht => hblk hBH _ (inRange_add' hBH.nw (by
        have : 16 * (j + 1) ≤ 16 * nH m := Nat.mul_le_mul_left _ hj
        omega_only [this, hh]) ht)]
      exact hhw j hj h hh
    · rw [hcap, hpL, hpH]
      exact (List.pairwise_cons.mp hfb.pw).1 (pH, nH m * 16) (by simp)
  refine ⟨hcf, hbs.fw.keep hf fun p hp j hj hx => ?_, ⟨fun i' h1 h2 => ?_, fun i1 i2 h1 h12 h2 x hx y hy => ?_⟩,
    (hbs.fr.trans hf).mono fun a h => ?_, fun a ha => (hlvd a).trans (hbs.lv a ha)⟩
  · have hpl := fw_le p hp
    exact (hS _ hx).2.2 (win_wide (by omega) (fr_win hpre (o := p.1) (n := 8) (by omega)
      (inRange_add (NoWrap.shift (frame_ok hpre (Kept.refl _)).2 (by omega) (by decide)) hj)))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
    · exact hd2.slot i' h1 h2
    · exact hslot
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
    · exact hd2.ap i1 i2 h1 h12 h2 x hx y hy
    · rw [hbkd i1 h1 h12] at hx
      rw [hbk] at hy
      exact hfb.sap i1 h1 h12 x hx y hy
  · rcases h with (h | h | h | h) | h
    · refine .inl ?_
      have hn := hpre.oNw
      unfold NoWrap at hn
      have hl : 48 * (i + 1 - sOf m) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
      have hl2 : 48 * (i - sOf m) ≤ 48 * (i + 1 - sOf m) := Nat.mul_le_mul_left _ (by omega)
      rw [inRange_iff (by omega_only [hn, hl, hl2])] at h
      rw [inRange_iff (by omega_only [hn, hl])]
      omega_only [h, hl2]
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl (slot_out hpre hsi hie h)

end

end

end X86.Pilot.NC37Model
