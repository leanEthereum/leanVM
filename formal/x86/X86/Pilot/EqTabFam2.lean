module

public import X86.Pilot.EqTabFam

/-!
# `multilinear::eq_table`'s dispatch: the task's contract on every range, the join
-/

namespace X86.Pilot.EqTabFam

open X86 X86.Sym X86.Pilot.DispatchKit

@[expose] public section

section
variable [XHostV] {m m1 : MachineData} {s e : Nat}

/-- **The task's precondition at every range's entry.** -/
theorem pre_of (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC38.Pre m1 := by
  have hS := same hA hi
  have hs1 := sOf_eq hA hi hs he
  have he1 := eOf_eq hA hi he
  obtain ⟨onw, -⟩ := out_part hA hs he
  have hk := hi.stack
  have knw := stack_nw hk
  obtain ⟨klo, -, kmap⟩ := hk
  have hout : NC38.outOf m1 = rowA m s := by unfold NC38.outOf NC38.rowA rowA; rw [hS.outP, hs1]
  have hn : 16 * (NC38.eOf m1 - NC38.sOf m1) = 16 * (e - s) := by rw [hs1, he1]
  have hclo : NC38.clo m1 = dataOf m := hi.data
  have ag : ∀ p, inp m p → m1.dmem.get? p = m.dmem.get? p := fun p hp ↦ hi.shared p (.inl hp)
  have agO : ∀ p, InRange (rowA m s) (16 * (e - s)) p → m1.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hi.shared p (.inr hp)
  have kA : ∀ (a : BitVec 64) (n : Nat), 0 < n → (∀ p, InRange a n p → inp m p ∨
      InRange (rowA m s) (16 * (e - s)) p) → Apart a n (NC38.F m1) 24 := fun a n hn0 hin ↦
    apart_of_notIn hn0 (by decide) fun p hp hk ↦ hi.apart p hk (hin p hp)
  have oPart : ∀ (a : BitVec 64) (n : Nat), Apart (outP m) (16 * nOf m) a n →
      Apart (rowA m s) (16 * (e - s)) a n := fun a n h ↦ by
    have := frame_apart_out (o := 16 * s) (k := 16 * (e - s)) h hA.oNw (by
      have : 16 * s + 16 * (e - s) = 16 * e := by omega
      have : 16 * e ≤ 16 * nOf m := by omega
      omega) (by omega)
    exact this
  have oM : Mapped m.dmem (rowA m s) (16 * (e - s)) := fun i hi' ↦ by
    have := hA.oMap (16 * s + i) (by
      have : 16 * s + 16 * (e - s) = 16 * e := by omega
      have : 16 * e ≤ 16 * nOf m := by omega
      omega)
    unfold rowA
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have aP0 : 0 < 16 * aLen m := by have := hA.aPos; omega
  have bP0 : 0 < 16 * bLen m := by have := hA.bnz; omega
  refine ⟨klo, kmap, knw, ?_, ?_, ?_, mapped_of_agree hA.tMap hA.tNw fun p hp ↦ ag p (.inr (.inr (.inr (.inr
    (.inr hp))))), hA.tNw, ?_, ?_, hA.tAl, (kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inr (.inr (.inr (.inr hp))))))
    |>.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hclo]; exact mapped_of_agree hA.cMap hA.cNw fun p hp ↦ ag p (.inl hp)
  · rw [hclo]; exact hA.cNw
  · rw [hclo]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inl hp)
  · have := word_of_agree (o := 0) hA.tNw (by decide) fun p hp ↦ ag p (.inr (.inr (.inr (.inr (.inr hp)))))
    simp only [BitVec.add_zero] at this
    exact this.trans hA.t0
  · exact (word_of_agree hA.tNw (by decide) fun p hp ↦ ag p (.inr (.inr (.inr (.inr (.inr hp)))))).trans hA.t1
  · rw [hclo]; exact hA.cT
  · rw [hS.aH]; exact mapped_of_agree hA.ahMap hA.ahNw fun p hp ↦ ag p (.inr (.inl hp))
  · rw [hS.aH]; exact hA.ahNw
  · rw [hS.aH]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inl hp))
  · rw [hS.bH]; exact mapped_of_agree hA.bhMap hA.bhNw fun p hp ↦ ag p (.inr (.inr (.inl hp)))
  · rw [hS.bH]; exact hA.bhNw
  · rw [hS.bH]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inr (.inl hp)))
  · rw [hS.aH, hS.bH]; exact hA.ab
  · rw [hS.aP, hS.aLen]; exact mapped_of_agree hA.aMap hA.aNw fun p hp ↦ ag p (.inr (.inr (.inr (.inl hp))))
  · rw [hS.aP, hS.aLen]; exact hA.aNw
  · rw [hS.aP, hS.aLen]; exact kA _ _ aP0 fun p hp ↦ .inl (.inr (.inr (.inr (.inl hp))))
  · rw [hS.aP, hS.aLen, hS.aH]; exact hA.aA
  · rw [hS.aP, hS.aLen, hS.bH]; exact hA.aB
  · rw [hS.bP, hS.bLen]; exact mapped_of_agree hA.bMap hA.bNw fun p hp ↦ ag p (.inr (.inr (.inr (.inr (.inl hp)))))
  · rw [hS.bP, hS.bLen]; exact hA.bNw
  · rw [hS.bP, hS.bLen]; exact kA _ _ bP0 fun p hp ↦ .inl (.inr (.inr (.inr (.inr (.inl hp)))))
  · rw [hout, hn]; exact mapped_of_agree oM onw agO
  · rw [hout, hn]; exact onw
  · rw [hout, hn]; exact kA _ _ (by omega) fun p hp ↦ .inr hp
  · rw [hout, hn, hS.aH]; exact oPart _ _ hA.oA
  · rw [hout, hn, hS.bH]; exact oPart _ _ hA.oB
  · rw [hout, hn, hS.aP, hS.aLen]; exact oPart _ _ hA.oAd
  · rw [hout, hn, hS.bP, hS.bLen]; exact oPart _ _ hA.oBd
  · intro i h1 h2
    rw [hs1] at h1
    rw [he1] at h2
    rw [hS.aLen]
    exact hA.aIdx i (by omega)
  · rw [hS.bLen]; exact hA.bnz

/-- **The task's postcondition is its return in the family.** -/
theorem out_of (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) {m1' : MachineData}
    (hq : NC38.Post m1 m1') : TaskOut fam m s e m1 m1' := by
  have hs1 := sOf_eq hA hi hs he
  have he1 := eOf_eq hA hi he
  have hS := same hA hi
  have hout : NC38.outOf m1 = rowA m s := by unfold NC38.outOf NC38.rowA rowA; rw [hS.outP, hs1]
  obtain ⟨hrows, hf, hsv⟩ := hq
  refine ⟨fun i h1 h2 ↦ hrows i (by omega) (by omega), hf.mono fun p hp ↦ ?_, hsv⟩
  unfold NC38.Xr at hp
  rw [hout, hs1, he1] at hp
  exact hp

/-- **`Tasks` from `New_call_38`'s contract** at the closure's code pointer. -/
theorem tasks {a : Int64} (h38 : Spec a NC38.Pre NC38.Post) (hc : callOf m = a) (hA : At m) : Tasks fam m := by
  subst hc
  exact tasks_of h38 (fun _ _ _ hs he hi ↦ pre_of hA hi hs he) fun _ _ _ _ hs he hi hq ↦ out_of hA hi hs he hq

/-- **Every entry below `1 << n`** on the join. -/
theorem rows {m' : MachineData} (hA : At m) (hj : Joined fam m m') : ∀ i, i < nOf m → RowAt m m'.dmem i := by
  refine hj.each (Res := fun i d ↦ RowAt m d i)
    (fun _ _ _ _ _ he hi ho i h1 h2 ↦ rowAt_of hA hi he h2 (ho.1 i h1 h2))
    fun s e i d d' h1 h2 he hag hr ↦ ?_
  obtain ⟨r1, r2⟩ := hr
  have hw : ∀ o, o + 8 ≤ 16 → word d' (rowA m i + BitVec.ofNat 64 o) = word d (rowA m i + BitVec.ofNat 64 o) :=
    fun o ho ↦ by
      obtain ⟨onw, -⟩ := out_part hA (s := s) (e := e) (by omega) he
      have hra := rowA_add m h1
      rw [← hra, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact word_of_agree onw (by omega) hag
  have e0 := hw 0 (by omega)
  rw [BitVec.add_zero] at e0
  exact ⟨e0.trans r1, (hw 8 (by omega)).trans r2⟩

end

/-! ## The family bounded by `n_tasks` (`DispatchKit.Pre.disj` asks every two ranges apart) -/

/-- **The family, bounded by `n_tasks`.** -/
def famB [XHostV] : Family where
  S := 16
  ro := inp
  out := fun m s e p ↦ e ≤ nOf m ∧ InRange (rowA m s) (16 * (e - s)) p
  post := fam.post

section
variable [XHostV] {m m1 m1' : MachineData} {s e : Nat}

theorem taskIn_of (he : e ≤ nOf m) (h : TaskIn famB m s e m1) : TaskIn fam m s e m1 :=
  ⟨h.data, h.start, h.stop, h.stack, h.align, h.df,
    fun p hp ↦ h.shared p (hp.elim .inl fun hp ↦ .inr ⟨he, hp⟩),
    fun p hk hp ↦ h.apart p hk (hp.elim .inl fun hp ↦ .inr ⟨he, hp⟩)⟩

theorem taskOut_to (he : e ≤ nOf m) (h : TaskOut fam m s e m1 m1') : TaskOut famB m s e m1 m1' :=
  ⟨h.1, h.2.1.mono fun _ hp ↦ hp.elim (fun hp ↦ .inl ⟨he, hp⟩) .inr, h.2.2⟩

theorem taskOut_of (h : TaskOut famB m s e m1 m1') : TaskOut fam m s e m1 m1' :=
  ⟨h.1, h.2.1.mono fun _ hp ↦ hp.elim (fun hp ↦ .inl hp.2) .inr, h.2.2⟩

/-- **`Tasks` of the bounded family** from `New_call_38`'s contract. -/
theorem tasksB {a : Int64} (h38 : Spec a NC38.Pre NC38.Post) (hc : callOf m = a) (hA : At m) : Tasks famB m :=
  fun s e hs he m1 hm1 ↦
    Eventually.mono (tasks h38 hc hA s e hs he m1 (taskIn_of he hm1)) fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, taskOut_to he h3⟩

/-- The bounded family's join is `fam`'s. -/
theorem joined_of {m' : MachineData} (h : Joined famB m m') : Joined fam m m' := by
  obtain ⟨ts, hts, hall⟩ := h
  refine ⟨ts, hts, fun t ht ↦ ?_⟩
  have he := (hts.1 t ht).2
  obtain ⟨m1, m1', hin, hout, hag⟩ := hall t ht
  exact ⟨m1, m1', taskIn_of he hin, taskOut_of hout, fun p hp ↦ hag p ⟨he, hp⟩⟩

end

end

end X86.Pilot.EqTabFam
