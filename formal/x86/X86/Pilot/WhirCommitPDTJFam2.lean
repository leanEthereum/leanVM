module

public import X86.Pilot.WhirCommitPDTJFam
public import X86.Pilot.NC26RgDefs
public import X86.Pilot.DispatchAllocRg

/-!
# `New_call_26`'s dispatch family: the return, the tasks, the join

`post_of`: `NC26.Post` is the range's return in `NC26Fam.fam`; `tasks`: `TasksA` from `New_call_26`'s contract;
`preA`: `dispatch`'s precondition from the stack's facts; `res`: every task's runs on the join.
-/

namespace X86.Pilot.TJF

open X86 X86.Sym X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.NC26Fam
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV] {m : MachineData} {c : BitVec 64} {cn : Nat}

theorem cs_pos (hA : At m c cn) : 0 < csA m := by rw [hA.pw]; exact Nat.two_pow_pos _

omit [AllocModel] [XHostV] in
theorem task_lt {t j : Nat} (ht : t < nOf m) (hj : j < csA m) :
    csA m * t + j < csA m * nOf m := by
  have : csA m * (t + 1) ≤ csA m * nOf m := Nat.mul_le_mul_left _ ht
  rw [Nat.mul_succ] at this
  omega

/-- A word of run `cs t + j` lies in it. -/
theorem run_byte (hA : At m c cn) {t j w b : Nat} (ht : t < nOf m) (hj : j < csA m) (hw : w < rlA m (csA m * t))
    (hb : b < 8) : InRange (rpA m (csA m * t + j)) (8 * rlA m (csA m * t + j))
      (rpA m (csA m * t + j) + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_self (run_nw hA (task_lt ht hj)) (by rw [hA.lenEq t ht j hj]; omega)

variable {s e : Nat} {m1 m1' : MachineData}

/-- **The task's postcondition is its return in the family.** -/
theorem post_of (hA : At m c cn) (hi : TaskInA fam m s e m1) (hs : s < e) (he : e ≤ nOf m)
    (hq : NC26.Post m1 m1') : TaskOutA fam m s e m1 m1' := by
  have hcs := csE hA hi
  have hsN := sE hi hs he
  have heN := eE hi he
  obtain ⟨hd, hf, hrk, hsv⟩ := hq
  refine ⟨fun t h1 h2 j hj w hw => ?_, hf.mono fun p hp => ?_, hrk, hsv⟩
  · have htn : t < nOf m := by omega
    have hk := task_lt htn hj
    have hk0 := task_lt htn (cs_pos hA)
    rw [Nat.add_zero] at hk0
    have hkt : csA m * t + j < totA m := Nat.lt_of_lt_of_le hk hA.full
    have hkt0 : csA m * t < totA m := Nat.lt_of_lt_of_le hk0 hA.full
    have h := hd t (by rw [hsN]; exact h1) (by rw [heN]; exact h2) j (by rw [hcs]; exact hj) w
      (by rw [hcs, rlE hA hi hkt0]; exact hw)
    rw [hcs, rpE hA hi hkt] at h
    rw [h]
    unfold NC26.outW NC26.P NC26.tw NC26.idx NC26.v0 outA
    rw [hcs, gE hA hi, layNE hA hi, nrNE hA hi, selfE hA hi]
    have hX : SameOutside m.dmem m1.dmem (fun p => ¬fam.ro m p) := fun p hp =>
      hi.toIn.shared p (.inl (Classical.not_not.mp hp))
    rw [NC26.preP_tw (tw := TransformCache.twv m1.dmem (selfA m)) (tw' := TransformCache.twv m.dmem (selfA m))
      (gA m) fun i hi' x => TransformCache.twv_congr hX
        (fun b hb hx => hx (.inr (.inr (.inr (.inr (.inl (inRange_self hA.self.nw hb)))))))
        (fun b hb hx => hx (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi', inRange_self (hA.rows i hi').rNw hb⟩)))))))
        x]
    refine Lay.colF_congr _ _ _ (2 ^ gA m) (fun x hx => (Lay.preP_mem (gA m) (Nat.le_refl _) x hx).2)
      (fun k hk => ?_) j (by rw [← hA.pw]; exact hj)
    rw [← hA.pw] at hk
    have hkk := task_lt htn hk
    rw [rpE hA hi (Nat.lt_of_lt_of_le hkk hA.full)]
    refine word_congr fun b hb => ?_
    have := run_byte hA htn hk hw hb
    exact hi.toIn.shared _ (.inr ⟨he, _, by
      have : csA m * s ≤ csA m * t := Nat.mul_le_mul_left _ h1
      omega, by
      have : csA m * (t + 1) ≤ csA m * e := Nat.mul_le_mul_left _ h2
      rw [Nat.mul_succ] at this
      omega, this⟩)
  · rcases hp with ⟨k, h1, h2, hk⟩ | hp | hp | hp
    · rw [hcs, hsN] at h1
      rw [hcs, heN] at h2
      have hkt : k < totA m := by
        have : csA m * e ≤ csA m * nOf m := Nat.mul_le_mul_left _ he
        have := hA.full
        omega
      rw [rpE hA hi hkt, rlE hA hi hkt] at hk
      exact .inl ⟨he, k, h1, h2, hk⟩
    · refine .inr (.inl ?_)
      show InRange (NC26.K m1) (stack + 272 + 8) p
      unfold InRange at hp ⊢
      omega
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr hp))

/-- **`TasksA` from `New_call_26`'s contract** at the closure's code pointer. -/
theorem tasks (hA : At m c cn) (h26 : Spec (callOf m) NC26.Pre NC26.Post) : TasksA fam m :=
  tasksA_of h26 (fun _ _ _ hs he hi => pre_of hA hi hs he) fun _ _ _ _ hs he hi hq => post_of hA hi hs he hq

/-- **`TasksRg` from `New_call_26`'s contract keeping `RegInv`** at the closure's code pointer. -/
theorem tasksRg (hA : At m c cn) (h26 : Spec (callOf m) NC26.Pre NC26.PostRg) : DispatchAllocRg.TasksRg fam m :=
  DispatchAllocRg.tasksRg_of h26 (fun _ _ _ hs he hi => pre_of hA hi hs he) fun _ _ _ _ hs he hi hq =>
    post_of hA hi hs he hq

/-- **`dispatch`'s precondition** from the stack's facts. -/
theorem preA {D : Nat} (hA : At m c cn) (hst : StackOk m (D + fam.S)) (hal : (rspOf m).toNat % 16 = 8)
    (hdf : m.df = false)
    (hap : ∀ p, InRange (stackWin (D + fam.S) m) (D + fam.S + 8) p → ¬(fam.ro m p ∨ fam.out m 0 (nOf m) p))
    (hwr : Apart (stackWin (D + fam.S) m) (D + fam.S + 8) base size) (ht : TasksA fam m) : APre D fam m := by
  refine ⟨hst, hal, hdf, hap, fun s e p hs he ho => ⟨?_, ro_notC hA (out_in hA ho)⟩,
    fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => ?_, hwr, fun p hp hx => ?_, ht⟩
  · obtain ⟨-, k, -, hk, hp⟩ := ho
    exact ⟨Nat.le_refl _, k, Nat.zero_le _, Nat.lt_of_lt_of_le hk (Nat.mul_le_mul_left _ he), hp⟩
  · obtain ⟨-, k, -, hk, hp⟩ := ho1
    obtain ⟨-, k', hk', hk2, hp'⟩ := ho2
    have hle' : csA m * e1 ≤ csA m * s2 := Nat.mul_le_mul_left _ hle
    have hkn : k < csA m * nOf m := by
      have : csA m * e1 ≤ csA m * nOf m := Nat.mul_le_mul_left _ (by omega)
      omega
    have hkn' : k' < csA m * nOf m := Nat.lt_of_lt_of_le hk2 (Nat.mul_le_mul_left _ he)
    have hap' := hA.disj k k' hkn hkn' (by omega)
    have a1 := in_nat (run_nw hA hkn) hp
    have a2 := in_nat (run_nw hA hkn') hp'
    unfold Apart at hap'
    omega
  · rcases hx with hx | hx
    · exact ro_notG hA hp hx
    · have := out_in hA hx
      have hb := in_nat base_nw hp
      have := hA.cG
      unfold Apart at this
      omega

/-- **Every task's runs** on the join. -/
theorem res {m' : MachineData} (hA : At m c cn) (hj : AJoined fam m m') :
    ∀ t < nOf m, ∀ j < csA m, ∀ w < rlA m (csA m * t),
      word m'.dmem (rpA m (csA m * t + j) + BitVec.ofNat 64 (8 * w)) = outA m t j w :=
  AJoined.each hj (Res := fun t => ∀ j < csA m, ∀ w < rlA m (csA m * t),
      word m'.dmem (rpA m (csA m * t + j) + BitVec.ofNat 64 (8 * w)) = outA m t j w)
    fun tr r h1 h2 htr i hi1 hi2 j hj w hw => by
      rw [← htr.ret.1 i hi1 hi2 j hj w hw]
      refine word_congr fun b hb => htr.out _ ⟨h2, _, ?_, ?_, run_byte hA (by omega) hj hw hb⟩
      · have : csA m * tr.1 ≤ csA m * i := Nat.mul_le_mul_left _ hi1
        omega
      · have : csA m * (i + 1) ≤ csA m * tr.2 := Nat.mul_le_mul_left _ hi2
        rw [Nat.mul_succ] at this
        omega

end

end

end X86.Pilot.TJF
