module

public import X86.Pilot.DispatchView
public import X86.Pilot.Filled32

/-!
# `filled::<[u8; 32]>`'s dispatch family

`filled(n, value)` dispatches `New_call_34` (`Filled32`) over `0..n` with the closure `[&value, out]` at RDX. The
family (`fam`): no stack below the task's return address, the closure and the value read, range `s..e`'s slots
written, bounded by `n` (as `TransposeDispatch.famB`); its result each slot holding the value's four words. `At`: the
dispatch entry's closure, value and slots mapped and apart. `tasks`: `Tasks` from `Filled32`'s contract; `preF`:
`dispatch`'s precondition but the stack's facts; `slots`: every slot below `n` on the join.
-/

namespace X86.Pilot.FillFam

open X86 X86.Sym X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

/-- The value's address and the slots' (the closure's two words). -/
def vP (m : MachineData) : BitVec 64 := word m.dmem (dataOf m)
def lP (m : MachineData) : BitVec 64 := word m.dmem (dataOf m + BitVec.ofNat 64 8)

/-- Range `s..e`'s slots. -/
def slotR (m : MachineData) (s e : Nat) : BitVec 64 → Prop := InRange (lP m + BitVec.ofNat 64 (32 * s)) (32 * (e - s))

/-- **The family.** -/
def fam : Family where
  S := 0
  ro := fun m p => InRange (dataOf m) 16 p ∨ InRange (vP m) 32 p
  out := fun m s e p => e ≤ nOf m ∧ slotR m s e p
  post := fun m s e _ m1' => ∀ t, s ≤ t → t < e → ∀ j < 4,
    word m1'.dmem (lP m + BitVec.ofNat 64 (32 * t + 8 * j)) = word m.dmem (vP m + BitVec.ofNat 64 (8 * j))

/-- The dispatch entry's closure, value and slots. -/
structure At (m : MachineData) : Prop where
  cMap : Mapped m.dmem (dataOf m) 16
  cNw : NoWrap (dataOf m) 16
  vMap : Mapped m.dmem (vP m) 32
  vNw : NoWrap (vP m) 32
  lMap : Mapped m.dmem (lP m) (32 * nOf m)
  lNw : NoWrap (lP m) (32 * nOf m)
  lc : Apart (lP m) (32 * nOf m) (dataOf m) 16
  lv : Apart (lP m) (32 * nOf m) (vP m) 32

section
variable {m m1 : MachineData} {s e : Nat}

/-- A range's slots within all of them, as numbers. -/
theorem slot_nat (hA : At m) (he : e ≤ nOf m) {p : BitVec 64} (h : slotR m s e p) :
    (lP m).toNat + 32 * s ≤ p.toNat ∧ p.toNat < (lP m).toNat + 32 * s + 32 * (e - s) ∧ s < e := by
  have hn := hA.lNw
  unfold NoWrap at hn
  rcases Nat.lt_or_ge s e with hlt | hle
  · have hle : 32 * s + 32 * (e - s) ≤ 32 * nOf m := by omega
    have e1 : (lP m + BitVec.ofNat 64 (32 * s)).toNat = (lP m).toNat + 32 * s := toNat_add_ofNat _ _ (by omega)
    unfold slotR at h
    rw [inRange_iff (by omega), e1] at h
    exact ⟨h.1, h.2, by omega⟩
  · unfold slotR InRange at h
    rw [show e - s = 0 by omega] at h
    omega

theorem slot_in (hA : At m) (he : e ≤ nOf m) {p : BitVec 64} (h : slotR m s e p) : InRange (lP m) (32 * nOf m) p := by
  have hn := hA.lNw
  unfold NoWrap at hn
  have := slot_nat hA he h
  rw [inRange_iff hn]
  omega

theorem slot_ro (hA : At m) (he : e ≤ nOf m) {p : BitVec 64} (h : slotR m s e p) : ¬fam.ro m p := by
  have hn := hA.lNw
  have hc := hA.cNw
  have hv := hA.vNw
  have lc := hA.lc
  have lv := hA.lv
  unfold NoWrap at hn hc hv
  unfold Apart at lc lv
  have := slot_in hA he h
  rw [inRange_iff hn] at this
  rintro (h1 | h1)
  · rw [inRange_iff hc] at h1; omega
  · rw [inRange_iff hv] at h1; omega

theorem cw0 (hA : At m) (hi : TaskIn fam m s e m1) : word m1.dmem (m1.regs.get64 .rdi) = vP m := by
  have := word_of_agree (o := 0) hA.cNw (by decide) fun p hp => hi.shared p (.inl (.inl hp))
  rw [BitVec.add_zero] at this
  rw [show m1.regs.get64 .rdi = dataOf m from hi.data, this]
  rfl

theorem cw8 (hA : At m) (hi : TaskIn fam m s e m1) :
    word m1.dmem (m1.regs.get64 .rdi + BitVec.ofNat 64 8) = lP m := by
  rw [show m1.regs.get64 .rdi = dataOf m from hi.data]
  exact word_of_agree hA.cNw (by decide) fun p hp => hi.shared p (.inl (.inl hp))

theorem sOf_eq (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) : Filled32.sOf m1 = s := by
  have hn := hA.lNw
  unfold NoWrap at hn
  unfold Filled32.sOf
  rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
  have : nOf m < 2 ^ 64 := (reg m .rdi).isLt
  show s % 2 ^ 64 = s
  omega

theorem eOf_eq (hi : TaskIn fam m s e m1) (he : e ≤ nOf m) : Filled32.eOf m1 = e := by
  unfold Filled32.eOf
  rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
  have : nOf m < 2 ^ 64 := (reg m .rdi).isLt
  show e % 2 ^ 64 = e
  omega

theorem out_eq (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) :
    Filled32.outOf m1 = lP m + BitVec.ofNat 64 (32 * s) := by
  unfold Filled32.outOf Filled32.baseOf
  rw [cw8 hA hi, sOf_eq hA hi hs he]

/-- **The task's precondition** at a range's entry. -/
theorem pre_of (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) : Filled32.Pre m1 := by
  have hk := hi.stack
  have knw := stack_nw hk
  obtain ⟨-, -, kmap⟩ := hk
  have hw : stackWin 0 m1 = rspOf m1 := by unfold stackWin; exact BitVec.sub_zero _
  change NoWrap (stackWin 0 m1) 8 at knw
  change Mapped m1.dmem (stackWin 0 m1) 8 at kmap
  rw [hw] at knw kmap
  have hcell : Filled32.cellOf m1 = vP m := cw0 hA hi
  have hout := out_eq hA hi hs he
  have hn : 32 * (Filled32.eOf m1 - Filled32.sOf m1) = 32 * (e - s) := by rw [sOf_eq hA hi hs he, eOf_eq hi he]
  have lnw := hA.lNw
  unfold NoWrap at lnw
  have hsub : 32 * s + 32 * (e - s) ≤ 32 * nOf m := by omega
  have oNw : NoWrap (lP m + BitVec.ofNat 64 (32 * s)) (32 * (e - s)) := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have oIn : ∀ p, InRange (lP m + BitVec.ofNat 64 (32 * s)) (32 * (e - s)) p → fam.out m s e p := fun p hp =>
    ⟨he, hp⟩
  have kA : ∀ (a : BitVec 64) (n : Nat), 0 < n → (∀ p, InRange a n p → fam.ro m p ∨ fam.out m s e p) →
      Apart a n (rspOf m1) 8 := fun a n hn0 hin =>
    apart_of_notIn hn0 (by decide) fun p hp hk' =>
      hi.apart p (show InRange (stackWin 0 m1) 8 p by rw [hw]; exact hk') (hin p hp)
  refine ⟨kmap, knw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show m1.regs.get64 .rdi = dataOf m from hi.data]
    exact mapped_of_agree hA.cMap hA.cNw fun p hp => hi.shared p (.inl (.inl hp))
  · rw [show m1.regs.get64 .rdi = dataOf m from hi.data]; exact hA.cNw
  · rw [hcell]; exact mapped_of_agree hA.vMap hA.vNw fun p hp => hi.shared p (.inl (.inr hp))
  · rw [hcell]; exact hA.vNw
  · rw [show m1.regs.get64 .rdi = dataOf m from hi.data]
    exact kA _ _ (by decide) fun p hp => .inl (.inl hp)
  · rw [hcell]; exact kA _ _ (by decide) fun p hp => .inl (.inr hp)
  · rw [hout, hn]
    refine mapped_of_agree (fun i hi' => ?_) oNw fun p hp => hi.shared p (.inr (oIn p hp))
    have := hA.lMap (32 * s + i) (by omega)
    rwa [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc] at this
  · rw [hout, hn]; exact oNw
  · rw [hout, hn]
    rcases Nat.eq_zero_or_pos (32 * (e - s)) with h0 | h0
    · unfold Apart; rw [h0]; omega
    · exact kA _ _ h0 fun p hp => .inr (oIn p hp)
  · rw [hout, hn, hcell]
    rcases Nat.eq_zero_or_pos (32 * (e - s)) with h0 | h0
    · unfold Apart; rw [h0]; omega
    · exact frame_apart_out hA.lv hA.lNw hsub h0

/-- **The task's postcondition is its return in the family.** -/
theorem out_of (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) {m1' : MachineData}
    (hq : Filled32.Post m1 m1') : TaskOut fam m s e m1 m1' := by
  have hs1 := sOf_eq hA hi hs he
  have he1 := eOf_eq hi he
  have hcell : Filled32.cellOf m1 = vP m := cw0 hA hi
  have hbase : Filled32.baseOf m1 = lP m := cw8 hA hi
  have hout := out_eq hA hi hs he
  obtain ⟨hw, hf, hsv⟩ := hq
  refine ⟨fun t h1 h2 j hj => ?_, hf.mono fun p hp => .inl ⟨he, ?_⟩, hsv⟩
  · rw [← hbase, hw t (by omega) (by omega) j hj, hcell]
    exact word_of_agree hA.vNw (by omega) fun p hp => hi.shared p (.inl (.inr hp))
  · rw [hout, hs1, he1] at hp
    exact hp

end

section
variable [XHostV]

/-- **`Tasks` from `Filled32`'s contract** at the closure's code pointer. -/
theorem tasks {m : MachineData} {a : Int64} (h34 : Spec a Filled32.Pre Filled32.Post) (hc : callOf m = a)
    (hA : At m) : Tasks fam m := by
  subst hc
  exact tasks_of h34 (fun _ _ _ hs he hi => pre_of hA hi hs he) fun _ _ _ _ hs he hi hq => out_of hA hi hs he hq

/-- **`dispatch`'s precondition** from the entry's stack facts. -/
theorem preF {D : Nat} {m : MachineData} (hA : At m) (hst : StackOk m D) (hal : (rspOf m).toNat % 16 = 8)
    (hdf : m.df = false) (hap : ∀ p, InRange (stackWin D m) (D + 8) p → ¬(fam.ro m p ∨ fam.out m 0 (nOf m) p))
    (ht : Tasks fam m) : Pre D fam m := by
  refine ⟨hst, hal, hdf, hap, fun s e p hs he ho => ⟨⟨Nat.le_refl _, ?_⟩, slot_ro hA ho.1 ho.2⟩,
    fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => ?_, ht⟩
  · have hn := hA.lNw
    unfold NoWrap at hn
    have := slot_nat hA ho.1 ho.2
    unfold slotR
    rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, inRange_iff hn]
    omega
  · have a1 := slot_nat hA ho1.1 ho1.2
    have a2 := slot_nat hA ho2.1 ho2.2
    have : 32 * s1 + 32 * (e1 - s1) ≤ 32 * s2 := by omega
    omega

end

/-- **Every slot below `n`** on the join. -/
theorem slots {m m' : MachineData} (hA : At m) (hj : Joined fam m m') :
    ∀ t, t < nOf m → ∀ j < 4,
      word m'.dmem (lP m + BitVec.ofNat 64 (32 * t + 8 * j)) = word m.dmem (vP m + BitVec.ofNat 64 (8 * j)) := by
  refine Joined.each hj (Res := fun t d => ∀ j < 4,
    word d (lP m + BitVec.ofNat 64 (32 * t + 8 * j)) = word m.dmem (vP m + BitVec.ofNat 64 (8 * j)))
    (fun s e m1 m1' _ _ _ hout t h1 h2 => hout.1 t h1 h2) fun s e t d d' h1 h2 he hag hr j hj => ?_
  rw [← hr j hj]
  have hn := hA.lNw
  unfold NoWrap at hn
  have hle : 32 * t + 32 ≤ 32 * nOf m := by omega
  refine word_congr fun i hi => hag _ ⟨he, ?_⟩
  unfold slotR
  have e1 : (lP m + BitVec.ofNat 64 (32 * s)).toNat = (lP m).toNat + 32 * s := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e1]; omega), e1, BitVec.add_assoc, ← BitVec.ofNat_add,
    toNat_add_ofNat _ _ (by omega)]
  omega

end

end X86.Pilot.FillFam
