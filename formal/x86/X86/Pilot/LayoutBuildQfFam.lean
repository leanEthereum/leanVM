module

public import X86.Pilot.LayoutBuildDisp
public import X86.Pilot.Filled

/-!
# `cpu::layout::build`: `filled`'s dispatch family

`dispatch(len, New_call_21, &[&v, Q])`'s tasks (`qfF`): no stack below the return address, inputs the closure's two
words and the value, range `s..e`'s outputs its slots of `Q` (empty past `len`), its result the value in each slot.
What the dispatch entry knows (`QfD`) gives the tasks' contracts from `New_call_21`'s (`qfTasks`) and, on the join,
every slot (`qfJoin`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

/-- The task's inputs: the closure, the value. -/
def qfRo (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (dataOf m0) 16 p ∨ InRange (word m0.dmem (dataOf m0)) 8 p

/-- **`filled`'s dispatch family.** -/
def qfF : Family where
  S := 0
  ro := qfRo
  out := fun m0 s e p => e ≤ nOf m0 ∧
    InRange (word m0.dmem (dataOf m0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) p
  post := fun m0 s e _ m1' => ∀ t, s ≤ t → t < e →
    word m1'.dmem (word m0.dmem (dataOf m0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 (8 * t)) =
      word m0.dmem (word m0.dmem (dataOf m0))

/-- **What the dispatch entry knows**: the closure holds the value's cell `C` and `Q`, `n` tasks, the inputs data
memory and apart, the slots data memory apart from the inputs, the task's code pointer. -/
structure QfD (d : MachineData) (C Q : BitVec 64) (n : Nat) : Prop where
  cell : word d.dmem (dataOf d) = C
  base : word d.dmem (dataOf d + BitVec.ofNat 64 8) = Q
  nn : nOf d = n
  nb : 8 * n < 2 ^ 63
  cMap : Mapped d.dmem (dataOf d) 16
  cNw : NoWrap (dataOf d) 16
  vMap : Mapped d.dmem C 8
  vNw : NoWrap C 8
  cv : Apart (dataOf d) 16 C 8
  oMap : Mapped d.dmem Q (8 * n)
  oNw : NoWrap Q (8 * n)
  oRo : ∀ p, InRange Q (8 * n) p → ¬qfRo d p

section
variable {d m1 : MachineData} {C Q : BitVec 64} {n s e : Nat}

theorem qf_se (hD : QfD d C Q n) (hi : TaskIn qfF d s e m1) (hs : s < e) (he : e ≤ nOf d) :
    Filled.sOf m1 = s ∧ Filled.eOf m1 = e ∧ Filled.baseOf m1 = Q ∧ Filled.cellOf m1 = C ∧
      Filled.valOf m1 = word d.dmem C := by
  have hn := hD.nb
  rw [hD.nn] at he
  have hd : m1.regs.get64 .rdi = dataOf d := hi.data
  have hc : Filled.cellOf m1 = C := by
    unfold Filled.cellOf
    rw [hd, ← hD.cell]
    have := word_of_agree (o := 0) hD.cNw (by decide) fun p hp => hi.shared p (.inl (.inl hp))
    rwa [BitVec.add_zero] at this
  refine ⟨?_, ?_, ?_, hc, ?_⟩
  · unfold Filled.sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
    show s % 2 ^ 64 = s
    omega
  · unfold Filled.eOf
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
    show e % 2 ^ 64 = e
    omega
  · unfold Filled.baseOf
    rw [hd, ← hD.base]
    exact word_of_agree (o := 8) hD.cNw (by decide) fun p hp => hi.shared p (.inl (.inl hp))
  · unfold Filled.valOf
    rw [hc]
    have := word_of_agree (o := 0) hD.vNw (Nat.le_refl _) fun p hp => hi.shared p (.inl (.inr (by
      rw [hD.cell]; exact hp)))
    rw [BitVec.add_zero] at this
    exact this

theorem qf_sub (hD : QfD d C Q n) (hs : s < e) (he : e ≤ n) {p : BitVec 64}
    (hp : InRange (Q + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) p) : InRange Q (8 * n) p := by
  have := hD.nb
  have h := outIdx hp (by omega)
  unfold InRange
  omega

/-- **The task's precondition at every range's entry.** -/
theorem qf_pre (hD : QfD d C Q n) (hi : TaskIn qfF d s e m1) (hs : s < e) (he : e ≤ nOf d) : Filled.Pre m1 := by
  obtain ⟨hs1, he1, hb1, hc1, -⟩ := qf_se hD hi hs he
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
  have hout : Filled.outOf m1 = Q + BitVec.ofNat 64 (8 * s) := by
    unfold Filled.outOf
    rw [hb1, hs1]
  have hsz : 8 * (Filled.eOf m1 - Filled.sOf m1) = 8 * (e - s) := by rw [hs1, he1]
  have hd : m1.regs.get64 .rdi = dataOf d := hi.data
  have ag : ∀ p, qfRo d p → m1.dmem.get? p = d.dmem.get? p := fun p hp => hi.shared p (.inl hp)
  have hOut : ∀ p, InRange (Q + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) p → qfF.out d s e p := fun p hp =>
    ⟨he, by show InRange (word d.dmem (dataOf d + _) + _) _ p; rw [hD.base]; exact hp⟩
  have kA : ∀ (a : BitVec 64) (k : Nat), 0 < k → (∀ p, InRange a k p → qfRo d p ∨ qfF.out d s e p) →
      Apart a k (rspOf m1) 8 := fun a k hk0 hin =>
    apart_of_notIn hk0 (by decide) fun p hp hk =>
      hi.apart p (by change InRange (stackWin 0 m1) 8 p; rw [e0]; exact hk) (hin p hp)
  have onw : NoWrap (Q + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) := by
    have := hD.oNw
    unfold NoWrap at this ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have oM : Mapped d.dmem (Q + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) := hD.oMap.shift (by omega)
  refine ⟨kmap', knw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]; exact mapped_of_agree hD.cMap hD.cNw fun p hp => ag p (.inl hp)
  · rw [hd]; exact hD.cNw
  · rw [hc1]; exact mapped_of_agree hD.vMap hD.vNw fun p hp => ag p (.inr (by rw [hD.cell]; exact hp))
  · rw [hc1]; exact hD.vNw
  · rw [hd]; exact kA _ _ (by decide) fun p hp => .inl (.inl hp)
  · rw [hc1]; exact kA _ _ (by decide) fun p hp => .inl (.inr (by rw [hD.cell]; exact hp))
  · rw [hd, hc1]; exact hD.cv
  · rw [hout, hsz]; exact mapped_of_agree oM onw fun p hp => hi.shared p (.inr (hOut p hp))
  · rw [hout, hsz]; exact onw
  · rw [hout, hsz]
    rcases Nat.eq_zero_or_pos (8 * (e - s)) with h0 | h0
    · unfold Apart; omega
    · exact kA _ _ h0 fun p hp => .inr (hOut p hp)

/-- **The task's postcondition is its return in the family.** -/
theorem qf_out (hD : QfD d C Q n) (hi : TaskIn qfF d s e m1) (hs : s < e) (he : e ≤ nOf d) {m1' : MachineData}
    (hq : Filled.Post m1 m1') : TaskOut qfF d s e m1 m1' := by
  obtain ⟨hs1, he1, hb1, -, hv1⟩ := qf_se hD hi hs he
  obtain ⟨hw, hf, hsv⟩ := hq
  refine ⟨fun t h1 h2 => ?_, hf.mono fun p hp => ?_, hsv⟩
  · have := hw t (by omega) (by omega)
    rw [hb1, hv1] at this
    show word m1'.dmem (word d.dmem (dataOf d + _) + _) = word d.dmem (word d.dmem (dataOf d))
    rw [hD.base, hD.cell, this]
  · refine .inl ⟨he, ?_⟩
    show InRange (word d.dmem (dataOf d + _) + _) _ p
    unfold Filled.outOf at hp
    rw [hb1, hs1, he1] at hp
    rw [hD.base]
    exact hp

end

section
variable [XHostV]

/-- **`Tasks` from `New_call_21`'s contract.** -/
theorem qfTasks {d : MachineData} {C Q : BitVec 64} {n : Nat}
    (h21 : Spec (Labels.label X86.Code.F.New_call_02b4ebba.sym) Filled.Pre Filled.Post) (hD : QfD d C Q n)
    (hc : callOf d = Labels.label X86.Code.F.New_call_02b4ebba.sym) : Tasks qfF d := by
  have h' : Spec (callOf d) Filled.Pre Filled.Post := by rw [hc]; exact h21
  exact tasks_of h' (fun _ _ _ hs he hi => qf_pre hD hi hs he) fun _ _ _ _ hs he hi hq => qf_out hD hi hs he hq

end

/-- **Every slot below the length** on the join: the value. -/
theorem qfJoin {d d' : MachineData} {C Q : BitVec 64} {n : Nat} (hD : QfD d C Q n) (hj : Joined qfF d d') :
    ∀ i < n, word d'.dmem (Q + BitVec.ofNat 64 (8 * i)) = word d.dmem C := by
  intro i hi
  refine hj.each (Res := fun i dd => word dd (Q + BitVec.ofNat 64 (8 * i)) = word d.dmem C)
    (fun s e m1 m1' _ _ _ hout t h1 h2 => ?_) (fun s e t dd dd' h1 h2 he hag hr => ?_) i (by rw [hD.nn]; exact hi)
  · have := hout.1 t h1 h2
    rwa [hD.base, hD.cell] at this
  · rw [← hr]
    exact word_congr fun j hj => hag _ ⟨he, by
      show InRange (word d.dmem (dataOf d + _) + _) _ _
      rw [hD.base]
      exact slotIn h1 h2 hj⟩

end

end X86.Pilot.LayoutBuild
