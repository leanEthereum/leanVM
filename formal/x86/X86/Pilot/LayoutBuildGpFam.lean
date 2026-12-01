module

public import X86.Pilot.LayoutBuildDisp
public import X86.Pilot.GPowersTask

/-!
# `cpu::layout::build`: `g_powers`' dispatch family

`dispatch(count, New_call_40, &[G])`'s tasks (`gpF`): stack 152, inputs the closure's word and `g_pow`'s tables,
range `s..e`'s outputs its slots of `G` (empty past `count`), its result `g_pow(t as u32)` in slot `t`. What the
dispatch entry knows (`GpD`) gives the tasks' contracts from `New_call_40`'s (`gpTasks`) and, on the join, every slot
(`gpJoin`). The tables' facts at the entry (`GpTab`) are what the precondition's `TP` must give.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

theorem apartNot {a b p : BitVec 64} {n k : Nat} (hA : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n p) (h2 : InRange b k p) : False := by
  have e1 := (inRange_iff ha).mp h1
  have e2 := (inRange_iff hb).mp h2
  unfold Apart at hA
  omega

section
variable [XHostV]

/-- The task's inputs: the closure's word, `g_pow`'s tables. -/
def gpRo (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (dataOf m0) 8 p ∨ InRange GPow.loT 524288 p ∨ InRange GPow.hiT 524288 p ∨ InRange GPow.mT 8 p

/-- **`g_powers`' dispatch family.** -/
def gpF : Family where
  S := 152
  ro := gpRo
  out := fun m0 s e p => e ≤ nOf m0 ∧ InRange (word m0.dmem (dataOf m0) + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) p
  post := fun m0 s e _ m1' => ∀ t, s ≤ t → t < e →
    word m1'.dmem (word m0.dmem (dataOf m0) + BitVec.ofNat 64 (8 * t)) = GPowersTask.gpowE m0 (t % 2 ^ 32)

/-- **What the dispatch entry knows**: the closure holds `G`, `n` tasks, the inputs data memory, the slots data memory
apart from the inputs, the task's code pointer. -/
structure GpD (d : MachineData) (G : BitVec 64) (n : Nat) : Prop where
  clo : word d.dmem (dataOf d) = G
  nn : nOf d = n
  n32 : n ≤ 2 ^ 32
  cMap : Mapped d.dmem (dataOf d) 8
  cNw : NoWrap (dataOf d) 8
  lMap : Mapped d.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped d.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mAt : BytesAt d.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  oMap : Mapped d.dmem G (8 * n)
  oNw : NoWrap G (8 * n)
  oRo : ∀ p, InRange G (8 * n) p → ¬gpRo d p
  call : callOf d = Labels.label X86.Code.F.New_call_390ccfe5.sym

section
variable {d m1 : MachineData} {G : BitVec 64} {n s e : Nat}

theorem gp_se (hD : GpD d G n) (hi : TaskIn gpF d s e m1) (hs : s < e) (he : e ≤ nOf d) :
    GPowersTask.sOf m1 = s ∧ GPowersTask.eOf m1 = e ∧ GPowersTask.baseOf m1 = G := by
  have hn := hD.n32
  rw [hD.nn] at he
  refine ⟨?_, ?_, ?_⟩
  · unfold GPowersTask.sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
    show s % 2 ^ 64 = s
    omega
  · unfold GPowersTask.eOf
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
    show e % 2 ^ 64 = e
    omega
  · unfold GPowersTask.baseOf
    rw [show m1.regs.get64 .rdi = dataOf d from hi.data, ← hD.clo]
    have := word_of_agree (o := 0) hD.cNw (Nat.le_refl _) fun p hp => hi.shared p (.inl (.inl hp))
    rwa [BitVec.add_zero] at this

/-- The range's slots inside the buffer. -/
theorem gp_sub (hD : GpD d G n) (hs : s < e) (he : e ≤ n) {p : BitVec 64}
    (hp : InRange (G + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) p) : InRange G (8 * n) p := by
  have := hD.n32
  have h := outIdx hp (by omega)
  unfold InRange
  omega

theorem gp_tab (hD : GpD d G n) (hi : TaskIn gpF d s e m1) {i : Nat} (hi' : i < 65536) :
    GPow.gLo m1 i = GPow.gLo d i ∧ GPow.gHi m1 i = GPow.gHi d i :=
  ⟨word_of_agree (o := 8 * i) hD.lNw (by omega) fun p hp => hi.shared p (.inl (.inr (.inl hp))),
    word_of_agree (o := 8 * i) hD.hNw (by omega) fun p hp => hi.shared p (.inl (.inr (.inr (.inl hp))))⟩

/-- **The task's precondition at every range's entry.** -/
theorem gp_pre (hD : GpD d G n) (hi : TaskIn gpF d s e m1) (hs : s < e) (he : e ≤ nOf d) :
    GPowersTask.Pre m1 := by
  obtain ⟨hs1, he1, hb1⟩ := gp_se hD hi hs he
  have he' := he
  rw [hD.nn] at he'
  have hn := hD.n32
  have hk := hi.stack
  have knw := stack_nw hk
  obtain ⟨klo, -, kmap⟩ := hk
  have hout : GPowersTask.outOf m1 = G + BitVec.ofNat 64 (8 * s) := by
    unfold GPowersTask.outOf
    rw [hb1, hs1]
  have hsz : 8 * (GPowersTask.eOf m1 - GPowersTask.sOf m1) = 8 * (e - s) := by rw [hs1, he1]
  have hclo : m1.regs.get64 .rdi = dataOf d := hi.data
  have ag : ∀ p, gpRo d p → m1.dmem.get? p = d.dmem.get? p := fun p hp => hi.shared p (.inl hp)
  have hOut : ∀ p, InRange (G + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) p → gpF.out d s e p := fun p hp =>
    ⟨he, by show InRange (word d.dmem (dataOf d) + _) _ p; rw [hD.clo]; exact hp⟩
  have kA : ∀ (a : BitVec 64) (k : Nat), 0 < k → (∀ p, InRange a k p → gpRo d p ∨ gpF.out d s e p) →
      Apart a k (GPowersTask.F m1) 160 := fun a k hk0 hin =>
    apart_of_notIn hk0 (by decide) fun p hp hk => hi.apart p hk (hin p hp)
  have onw : NoWrap (G + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) := by
    have := hD.oNw
    unfold NoWrap at this ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have oM : Mapped d.dmem (G + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) :=
    hD.oMap.shift (by omega)
  have oT : ∀ (a : BitVec 64) (k : Nat), 0 < k → (∀ p, InRange a k p → gpRo d p) →
      Apart (G + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) a k := fun a k hk0 hin =>
    apart_of_notIn (by omega) hk0 fun p hp ha => hD.oRo p (gp_sub hD hs he' hp) (hin p ha)
  refine ⟨klo, hi.align, kmap, knw, ?_, ?_, ?_, ?_, hD.lNw, ?_, hD.hNw, ?_, hD.mNw, ?_, ?_, ?_, hD.lh, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hclo]; exact mapped_of_agree hD.cMap hD.cNw fun p hp => ag p (.inl hp)
  · rw [hclo]; exact hD.cNw
  · rw [hclo]; exact kA _ _ (by decide) fun p hp => .inl (.inl hp)
  · exact mapped_of_agree hD.lMap hD.lNw fun p hp => ag p (.inr (.inl hp))
  · exact mapped_of_agree hD.hMap hD.hNw fun p hp => ag p (.inr (.inr (.inl hp)))
  · intro i hi'
    rw [ag _ (.inr (.inr (.inr (inRange_self hD.mNw (by simpa [GPow.mBytes] using hi')))))]
    exact hD.mAt i hi'
  · exact kA _ _ (by decide) fun p hp => .inl (.inr (.inl hp))
  · exact kA _ _ (by decide) fun p hp => .inl (.inr (.inr (.inl hp)))
  · exact kA _ _ (by decide) fun p hp => .inl (.inr (.inr (.inr hp)))
  · rw [hout, hsz]; exact mapped_of_agree oM onw fun p hp => hi.shared p (.inr (hOut p hp))
  · rw [hout, hsz]; exact onw
  · rw [hout, hsz]
    rcases Nat.eq_zero_or_pos (8 * (e - s)) with h0 | h0
    · unfold Apart; omega
    · exact kA _ _ h0 fun p hp => .inr (hOut p hp)
  · rw [hout, hsz]
    rcases Nat.eq_zero_or_pos (8 * (e - s)) with h0 | h0
    · unfold Apart; omega
    · exact oT _ _ (by decide) fun p hp => .inr (.inl hp)
  · rw [hout, hsz]
    rcases Nat.eq_zero_or_pos (8 * (e - s)) with h0 | h0
    · unfold Apart; omega
    · exact oT _ _ (by decide) fun p hp => .inr (.inr (.inl hp))
  · rw [hout, hsz]
    rcases Nat.eq_zero_or_pos (8 * (e - s)) with h0 | h0
    · unfold Apart; omega
    · exact oT _ _ (by decide) fun p hp => .inr (.inr (.inr hp))

/-- **The task's postcondition is its return in the family.** -/
theorem gp_out (hD : GpD d G n) (hi : TaskIn gpF d s e m1) (hs : s < e) (he : e ≤ nOf d) {m1' : MachineData}
    (hq : GPowersTask.Post m1 m1') : TaskOut gpF d s e m1 m1' := by
  obtain ⟨hs1, he1, hb1⟩ := gp_se hD hi hs he
  obtain ⟨hw, hf, hsv⟩ := hq
  refine ⟨fun t h1 h2 => ?_, hf.mono fun p hp => ?_, hsv⟩
  · have := hw t (by omega) (by omega)
    unfold GPowersTask.slotA at this
    rw [hb1] at this
    show word m1'.dmem (word d.dmem (dataOf d) + _) = _
    rw [hD.clo, this]
    exact GPowersTask.gpowE_congr (fun i hi' => (gp_tab hD hi hi').1) (fun i hi' => (gp_tab hD hi hi').2)
      (Nat.mod_lt _ (by decide))
  · rcases hp with hp | hp
    · refine .inl ⟨he, ?_⟩
      show InRange (word d.dmem (dataOf d) + _) _ p
      unfold GPowersTask.outOf at hp
      rw [hb1, hs1, he1] at hp
      rw [hD.clo]
      exact hp
    · exact .inr hp

end

/-- **`Tasks` from `New_call_40`'s contract.** -/
theorem gpTasks {d : MachineData} {G : BitVec 64} {n : Nat}
    (h40 : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post) (hD : GpD d G n) :
    Tasks gpF d := by
  have h' : Spec (callOf d) GPowersTask.Pre GPowersTask.Post := by rw [hD.call]; exact h40
  exact tasks_of h' (fun _ _ _ hs he hi => gp_pre hD hi hs he) fun _ _ _ _ hs he hi hq => gp_out hD hi hs he hq

/-- **Every slot below the count** on the join. -/
theorem gpJoin {d d' : MachineData} {G : BitVec 64} {n : Nat} (hD : GpD d G n) (hj : Joined gpF d d') :
    ∀ i < n, word d'.dmem (G + BitVec.ofNat 64 (8 * i)) = GPowersTask.gpowE d (i % 2 ^ 32) := by
  intro i hi
  refine hj.each (Res := fun i dd => word dd (G + BitVec.ofNat 64 (8 * i)) = GPowersTask.gpowE d (i % 2 ^ 32))
    (fun s e m1 m1' _ _ _ hout t h1 h2 => ?_) (fun s e t dd dd' h1 h2 he hag hr => ?_) i (by rw [hD.nn]; exact hi)
  · have := hout.1 t h1 h2
    rwa [hD.clo] at this
  · rw [← hr]
    exact word_congr fun j hj => hag _ ⟨he, by
      show InRange (word d.dmem (dataOf d) + _) _ _
      rw [hD.clo]
      exact slotIn h1 h2 hj⟩

end

end

end X86.Pilot.LayoutBuild
