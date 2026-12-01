module

public import X86.Pilot.DispatchView
public import X86.Pilot.Filled16b

/-!
# `Witness::prove`'s tables: `filled`'s dispatch family for an `F128`

`Tables::new` fills each table by `dispatch(len, New_call_2, &[&v, Q])` (`parallel::filled`): range `s..e`'s
outputs its slots of `Q` (16 bytes each, empty past `len`), its result the value's two words in each slot (`fF`).
What the dispatch entry knows (`FD`) gives the tasks' contracts from `New_call_2`'s (`fTasks`) and, on the join,
every slot (`fJoin`). The 16-byte copy of `LayoutBuildQfFam`.
-/

namespace X86.Pilot.WitPFill

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

theorem inOff {B : BitVec 64} {a b n : Nat} (ha : a ≤ b) (hb : b < a + n) :
    InRange (B + BitVec.ofNat 64 a) n (B + BitVec.ofNat 64 b) := by
  unfold InRange
  have := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A byte of a range, its offset from the buffer. -/
theorem outIdx {B p : BitVec 64} {a n : Nat} (h : InRange (B + BitVec.ofNat 64 a) n p) (hn : a + n < 2 ^ 64) :
    a ≤ (p - B).toNat ∧ (p - B).toNat < a + n := by
  unfold InRange at h
  have := B.isLt
  have := p.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

/-- Slot `i`'s bytes at offset `o < 16` in range `s..e`. -/
theorem slotIn {G : BitVec 64} {s e i o j : Nat} (h1 : s ≤ i) (h2 : i < e) (hj : o + j < 16) :
    InRange (G + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) (G + BitVec.ofNat 64 (16 * i + o) + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inOff (by omega) (by omega)

/-- The task's inputs: the closure, the value. -/
def fRo (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (dataOf m0) 16 p ∨ InRange (word m0.dmem (dataOf m0)) 16 p

/-- **`filled`'s dispatch family**, 16-byte slots. -/
def fF : Family where
  S := 0
  ro := fRo
  out := fun m0 s e p => e ≤ nOf m0 ∧
    InRange (word m0.dmem (dataOf m0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) p
  post := fun m0 s e _ m1' => ∀ t, s ≤ t → t < e →
    word m1'.dmem (word m0.dmem (dataOf m0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 (16 * t)) =
        word m0.dmem (word m0.dmem (dataOf m0)) ∧
      word m1'.dmem (word m0.dmem (dataOf m0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 (16 * t + 8)) =
        word m0.dmem (word m0.dmem (dataOf m0) + BitVec.ofNat 64 8)

/-- **What the dispatch entry knows**: the closure holds the value's cell `C` and `Q`, `n` tasks, the inputs data
memory and apart, the slots data memory apart from the inputs. -/
structure FD (d : MachineData) (C Q : BitVec 64) (n : Nat) : Prop where
  cell : word d.dmem (dataOf d) = C
  base : word d.dmem (dataOf d + BitVec.ofNat 64 8) = Q
  nn : nOf d = n
  nb : 16 * n < 2 ^ 63
  cMap : Mapped d.dmem (dataOf d) 16
  cNw : NoWrap (dataOf d) 16
  vMap : Mapped d.dmem C 16
  vNw : NoWrap C 16
  oMap : Mapped d.dmem Q (16 * n)
  oNw : NoWrap Q (16 * n)
  oRo : ∀ p, InRange Q (16 * n) p → ¬fRo d p

section
variable {d m1 : MachineData} {C Q : BitVec 64} {n s e : Nat}

theorem f_se (hD : FD d C Q n) (hi : TaskIn fF d s e m1) (hs : s < e) (he : e ≤ nOf d) :
    Filled16b.sOf m1 = s ∧ Filled16b.eOf m1 = e ∧ Filled16b.baseOf m1 = Q ∧ Filled16b.cellOf m1 = C := by
  have hn := hD.nb
  rw [hD.nn] at he
  have hd : m1.regs.get64 .rdi = dataOf d := hi.data
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Filled16b.sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
    show s % 2 ^ 64 = s
    omega
  · unfold Filled16b.eOf
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
    show e % 2 ^ 64 = e
    omega
  · unfold Filled16b.baseOf
    rw [hd, ← hD.base]
    exact word_of_agree (o := 8) hD.cNw (by decide) fun p hp => hi.shared p (.inl (.inl hp))
  · unfold Filled16b.cellOf
    rw [hd, ← hD.cell]
    have := word_of_agree (o := 0) hD.cNw (by decide) fun p hp => hi.shared p (.inl (.inl hp))
    rwa [BitVec.add_zero] at this

/-- **The task's precondition at every range's entry.** -/
theorem f_pre (hD : FD d C Q n) (hi : TaskIn fF d s e m1) (hs : s < e) (he : e ≤ nOf d) : Filled16b.Pre m1 := by
  obtain ⟨hs1, he1, hb1, hc1⟩ := f_se hD hi hs he
  have he' := he
  rw [hD.nn] at he'
  have hn := hD.nb
  have hk := hi.stack
  have knw := stack_nw hk
  obtain ⟨-, -, kmap⟩ := hk
  have e0 : stackWin 0 m1 = rspOf m1 := BitVec.sub_zero _
  change NoWrap (stackWin 0 m1) 8 at knw
  rw [e0] at knw
  have kmap' : Mapped m1.dmem (rspOf m1) 8 := by
    change Mapped m1.dmem (rspOf m1 - BitVec.ofNat 64 0) 8 at kmap
    rwa [BitVec.sub_zero] at kmap
  have hout : Filled16b.outOf m1 = Q + BitVec.ofNat 64 (16 * s) := by
    unfold Filled16b.outOf
    rw [hb1, hs1]
  have hsz : 16 * (Filled16b.eOf m1 - Filled16b.sOf m1) = 16 * (e - s) := by rw [hs1, he1]
  have hd : m1.regs.get64 .rdi = dataOf d := hi.data
  have ag : ∀ p, fRo d p → m1.dmem.get? p = d.dmem.get? p := fun p hp => hi.shared p (.inl hp)
  have hOut : ∀ p, InRange (Q + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) p → fF.out d s e p := fun p hp =>
    ⟨he, by show InRange (word d.dmem (dataOf d + _) + _) _ p; rw [hD.base]; exact hp⟩
  have kA : ∀ (a : BitVec 64) (k : Nat), 0 < k → (∀ p, InRange a k p → fRo d p ∨ fF.out d s e p) →
      Apart a k (rspOf m1) 8 := fun a k hk0 hin =>
    apart_of_notIn hk0 (by decide) fun p hp hk =>
      hi.apart p (by change InRange (stackWin 0 m1) 8 p; rw [e0]; exact hk) (hin p hp)
  have onw : NoWrap (Q + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := by
    have := hD.oNw
    unfold NoWrap at this ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have oM : Mapped d.dmem (Q + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := hD.oMap.shift (by omega)
  have hsub : ∀ p, InRange (Q + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) p → InRange Q (16 * n) p := fun p hp => by
    have h := outIdx hp (by omega)
    unfold InRange
    omega
  refine ⟨kmap', knw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]; exact mapped_of_agree hD.cMap hD.cNw fun p hp => ag p (.inl hp)
  · rw [hd]; exact hD.cNw
  · rw [hc1]; exact mapped_of_agree hD.vMap hD.vNw fun p hp => ag p (.inr (by rw [hD.cell]; exact hp))
  · rw [hc1]; exact hD.vNw
  · rw [hd]; exact kA _ _ (by decide) fun p hp => .inl (.inl hp)
  · rw [hc1]; exact kA _ _ (by decide) fun p hp => .inl (.inr (by rw [hD.cell]; exact hp))
  · rw [hout, hsz]; exact mapped_of_agree oM onw fun p hp => hi.shared p (.inr (hOut p hp))
  · rw [hout, hsz]; exact onw
  · rw [hout, hsz]
    rcases Nat.eq_zero_or_pos (16 * (e - s)) with h0 | h0
    · unfold Apart; omega
    · exact kA _ _ h0 fun p hp => .inr (hOut p hp)
  · rw [hout, hsz, hc1]
    rcases Nat.eq_zero_or_pos (16 * (e - s)) with h0 | h0
    · unfold Apart; omega
    · exact apart_of_notIn h0 (by decide) fun p hp hv =>
        hD.oRo p (hsub p hp) (.inr (by rw [hD.cell]; exact hv))

/-- **The task's postcondition is its return in the family.** -/
theorem f_out (hD : FD d C Q n) (hi : TaskIn fF d s e m1) (hs : s < e) (he : e ≤ nOf d) {m1' : MachineData}
    (hq : Filled16b.Post m1 m1') : TaskOut fF d s e m1 m1' := by
  obtain ⟨hs1, he1, hb1, hc1⟩ := f_se hD hi hs he
  have hv0 : word m1.dmem C = word d.dmem C := by
    have := word_of_agree (o := 0) hD.vNw (by decide) fun p hp => hi.shared p (.inl (.inr (by
      rw [hD.cell]; exact hp)))
    rwa [BitVec.add_zero] at this
  have hv8 : word m1.dmem (C + BitVec.ofNat 64 8) = word d.dmem (C + BitVec.ofNat 64 8) :=
    word_of_agree (o := 8) hD.vNw (by decide) fun p hp => hi.shared p (.inl (.inr (by rw [hD.cell]; exact hp)))
  obtain ⟨hw, hf, hsv⟩ := hq
  refine ⟨fun t h1 h2 => ?_, hf.mono fun p hp => ?_, hsv⟩
  · obtain ⟨w0, w8⟩ := hw t (by omega) (by omega)
    rw [hb1, hc1] at w0 w8
    rw [hD.base, hD.cell]
    exact ⟨w0.trans hv0, w8.trans hv8⟩
  · refine .inl ⟨he, ?_⟩
    show InRange (word d.dmem (dataOf d + _) + _) _ p
    unfold Filled16b.outOf at hp
    rw [hb1, hs1, he1] at hp
    rw [hD.base]
    exact hp

end

section
variable [XHostV]

/-- **`Tasks` from `New_call_2`'s contract.** -/
theorem fTasks {d : MachineData} {C Q : BitVec 64} {n : Nat}
    (h2 : Spec (Labels.label X86.Code.F.New_call_bc1a32db.sym) Filled16b.Pre Filled16b.Post) (hD : FD d C Q n)
    (hc : callOf d = Labels.label X86.Code.F.New_call_bc1a32db.sym) : Tasks fF d := by
  have h' : Spec (callOf d) Filled16b.Pre Filled16b.Post := by rw [hc]; exact h2
  exact tasks_of h' (fun _ _ _ hs he hi => f_pre hD hi hs he) fun _ _ _ _ hs he hi hq => f_out hD hi hs he hq

end

/-- **Every slot below the length** on the join: the value's two words. -/
theorem fJoin {d d' : MachineData} {C Q : BitVec 64} {n : Nat} (hD : FD d C Q n) (hj : Joined fF d d') :
    ∀ i < n, word d'.dmem (Q + BitVec.ofNat 64 (16 * i)) = word d.dmem C ∧
      word d'.dmem (Q + BitVec.ofNat 64 (16 * i + 8)) = word d.dmem (C + BitVec.ofNat 64 8) := by
  intro i hi
  refine hj.each (Res := fun i dd => word dd (Q + BitVec.ofNat 64 (16 * i)) = word d.dmem C ∧
      word dd (Q + BitVec.ofNat 64 (16 * i + 8)) = word d.dmem (C + BitVec.ofNat 64 8))
    (fun s e m1 m1' _ _ _ hout t h1 h2 => ?_) (fun s e t dd dd' h1 h2 he hag hr => ?_) i (by rw [hD.nn]; exact hi)
  · have := hout.1 t h1 h2
    rwa [hD.base, hD.cell] at this
  · obtain ⟨r0, r8⟩ := hr
    have hs : ∀ o j, o + j < 16 → dd'.get? (Q + BitVec.ofNat 64 (16 * t + o) + BitVec.ofNat 64 j) =
        dd.get? (Q + BitVec.ofNat 64 (16 * t + o) + BitVec.ofNat 64 j) := fun o j hoj => hag _ ⟨he, by
      show InRange (word d.dmem (dataOf d + _) + _) _ _
      rw [hD.base]
      exact slotIn h1 h2 hoj⟩
    refine ⟨?_, ?_⟩
    · rw [← r0]
      refine word_congr fun j hj => ?_
      have := hs 0 j (by omega)
      rwa [Nat.add_zero] at this
    · rw [← r8]
      exact word_congr fun j hj => hs 8 j (by omega)

end

end X86.Pilot.WitPFill
