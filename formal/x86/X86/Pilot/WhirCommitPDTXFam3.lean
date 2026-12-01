module

public import X86.Pilot.WhirCommitPDTXFam2
public import X86.Pilot.NC26RgDefs
public import X86.Pilot.DispatchAllocRg

/-!
# `New_call_27`'s dispatch family: the return, the tasks, the join

`post_of`: `NC27.PostK R` is the range's return in `NC27Fam.fam R`; `tasks`: `TasksA` from `newCall27K`'s contract;
`preA`: `dispatch`'s precondition from the stack's facts; `res`: every task's block and digests on the join.
-/

namespace X86.Pilot.TXF

open X86 X86.Sym X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.NC27Fam
open X86.Pilot.HashManyCall (Tabs TabsAp)
open X86.Pilot.TJF (nin ap_sub in_nat w0)
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV] {R : Nat} {m : MachineData} {c1 c2 : BitVec 64} {n1 n2 : Nat} {s e : Nat}
  {m1 m1' : MachineData}

theorem blk_byte (hA : At R m c1 n1 c2 n2) {t i b : Nat} (ht : t < nOf m) (hi : i < bNA m R) (hb : b < 8) :
    InRange (bTA m t) (8 * bNA m R) (bTA m t + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_self (sub_nw hA.c1N (hA.bin t ht)) (by omega)

theorem ro_map (hA : At R m c1 n1 c2 n2) {p : BitVec 64} (hp : (fam R).ro m p) : (m.dmem.get? p).isSome := by
  have h := ro_not hA (Z := fun q => (m.dmem.get? q).isSome = false)
    (fun _ _ hr q hq hz => by
      obtain ⟨i, hi, rfl⟩ := inRange_rep hq
      have := hr.map i hi
      rw [hz] at this
      exact absurd this (by decide))
    (fun q hq hz => by
      have ht := hA.tabs
      rcases hq with hq | hq | hq | hq <;> obtain ⟨i, hi, rfl⟩ := inRange_rep hq
      · rw [ht.rcAt i (by rw [HashManyCall.rc_len]; exact hi)] at hz; simp at hz
      · rw [ht.m0At i (by rw [HashManyCall.m0_len]; exact hi)] at hz; simp at hz
      · rw [ht.m1At i (by rw [HashManyCall.m1_len]; exact hi)] at hz; simp at hz
      · rw [ht.eAt i (by rw [HashManyCall.e_len]; exact hi)] at hz; simp at hz) hp
  simpa using h

/-- **The task's postcondition is its return in the family.** -/
theorem post_of (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) (hs : s < e) (he : e ≤ nOf m)
    (hq : NC27.PostK R m1 m1') : TaskOutA (fam R) m s e m1 m1' := by
  have hsN := sE hi hs he
  have heN := eE hi he
  obtain ⟨hd, hf, hrk, hsv⟩ := hq
  have hX : SameOutside m.dmem m1.dmem (fun p => ¬(fam R).ro m p) := fun p hp =>
    hro hi (Classical.not_not.mp hp)
  refine ⟨fun t h1 h2 => ?_, hf.mono fun p hp => ?_, hrk, hsv⟩
  · have ht : t < nOf m := by omega
    obtain ⟨hb, ho⟩ := hd t (by rw [hsN]; exact h1) (by rw [heN]; exact h2)
    refine ⟨fun i hi' => ?_, fun i hi' j hj => ?_⟩
    · have h := hb i (by rw [bNE hA hi]; exact hi')
      rw [bTE hA hi ht] at h
      rw [h]
      unfold NC27.TT TTA NC27.tw
      rw [selfE hA hi, nnNE hA hi, splE hA hi, bTE hA hi ht,
        TransformCache.tic_tw _ (TransformCache.twv m.dmem (selfA m)) _ R (splN m) (fun j hj x =>
          TransformCache.twv_congr hX (fun b hb hx => hx (.inr (.inr (.inr (.inr (.inl (inRange_self hA.self.nw
            hb)))))))
            (fun b hb hx => hx (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, hj, inRange_self (hA.rows j hj).nw hb⟩)))))))
            x)]
      refine TransformCache.tic_congr _ _ _ _ _ _ _ (fun k hk => ?_) _ (by unfold bNA at hi'; exact hi')
      exact word_congr fun b hb' => hi.toIn.shared _ (.inr (outB he h1 h2 (blk_byte hA ht (by unfold bNA; exact hk)
        hb')))
    · have h := ho i hi' j hj
      rw [oTE hA hi ht, bTE hA hi ht, hsE hA hi] at h
      exact h
  · rcases hp with ⟨t, h1, h2, hk⟩ | hp | hp | hp
    · rw [hsN] at h1
      rw [heN] at h2
      have ht : t < nOf m := by omega
      rw [bTE hA hi ht, bNE hA hi, oTE hA hi ht] at hk
      exact .inl ⟨he, t, h1, h2, hk⟩
    · refine .inr (.inl ?_)
      show InRange (NC27.K R m1) (NC27.wsz R + 128 + 8) p
      unfold InRange at hp ⊢
      omega
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr hp))

/-- **`TasksA` from `New_call_27`'s contract** at the closure's code pointer. -/
theorem tasks (hA : At R m c1 n1 c2 n2) (h27 : Spec (callOf m) (NC27.Pre R) (NC27.PostK R)) : TasksA (fam R) m :=
  tasksA_of h27 (fun _ _ _ hs he hi => pre_of hA hi hs he) fun _ _ _ _ hs he hi hq => post_of hA hi hs he hq

theorem out_ap (hA : At R m c1 n1 c2 n2) {s1 e1 s2 e2 : Nat} (hle : e1 ≤ s2) {p : BitVec 64}
    (ho1 : (fam R).out m s1 e1 p) (ho2 : (fam R).out m s2 e2 p) : False := by
  obtain ⟨he1, t, -, ht, hp⟩ := ho1
  obtain ⟨he2, t', ht', ht2, hp'⟩ := ho2
  have h1 : t < nOf m := by omega
  have h2 : t' < nOf m := by omega
  have hne : t ≠ t' := by omega
  have bn1 := sub_nw hA.c1N (hA.bin t h1)
  have bn2 := sub_nw hA.c1N (hA.bin t' h2)
  have on1 := sub_nw hA.c2N (hA.oin t h1)
  have on2 := sub_nw hA.c2N (hA.oin t' h2)
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · exact nIn (hA.bb t t' h1 h2 hne) bn1 bn2 hp hp'
  · exact nIn (ap_sub (ap_sub hA.c12.symm (hA.bin t h1)).symm (hA.oin t' h2)) bn1 on2 hp hp'
  · exact nIn (ap_sub (ap_sub hA.c12.symm (hA.bin t' h2)).symm (hA.oin t h1)) bn2 on1 hp' hp
  · exact nIn (hA.oo t t' h1 h2 hne) on1 on2 hp hp'

/-- **`TasksRg` from `New_call_27`'s contract keeping `RegInv`** at the closure's code pointer. -/
theorem tasksRg (hA : At R m c1 n1 c2 n2) (h27 : Spec (callOf m) (NC27.Pre R) (NC27.PostKRg R)) :
    DispatchAllocRg.TasksRg (fam R) m :=
  DispatchAllocRg.tasksRg_of h27 (fun _ _ _ hs he hi => pre_of hA hi hs he) fun _ _ _ _ hs he hi hq =>
    post_of hA hi hs he hq

/-- **`dispatch`'s precondition** from the stack's facts. -/
theorem preA {D : Nat} (hA : At R m c1 n1 c2 n2) (hst : StackOk m (D + (fam R).S)) (hal : (rspOf m).toNat % 16 = 8)
    (hdf : m.df = false)
    (hap : ∀ p, InRange (stackWin (D + (fam R).S) m) (D + (fam R).S + 8) p →
      ¬((fam R).ro m p ∨ (fam R).out m 0 (nOf m) p))
    (hwr : Apart (stackWin (D + (fam R).S) m) (D + (fam R).S + 8) base size) (ht : TasksA (fam R) m) :
    APre D (fam R) m := by
  refine ⟨hst, hal, hdf, hap, fun s e p hs he ho => ⟨?_, ro_notO hA ho⟩,
    fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => out_ap hA hle ho1 ho2, hwr, fun p hp hx => ?_, ht⟩
  · obtain ⟨-, k, -, hk, hp⟩ := ho
    exact ⟨Nat.le_refl _, k, Nat.zero_le _, by omega, hp⟩
  · rcases hx with hx | hx
    · exact ro_notG hA hp hx
    · have hb := in_nat base_nw hp
      rcases blk_in hA hx with h | h
      · have := hA.c1G; unfold Apart at this; omega
      · have := hA.c2G; unfold Apart at this; omega

/-- **Every task's block and digests** on the join, the bytes `fam` reads kept. -/
theorem res {m' : MachineData} (hA : At R m c1 n1 c2 n2) (hj : AJoined (fam R) m m')
    (hro' : ∀ p, (fam R).ro m p → m'.dmem.get? p = m.dmem.get? p) :
    ∀ t < nOf m, (∀ i < bNA m R, word m'.dmem (bTA m t + BitVec.ofNat 64 (8 * i)) = TTA m R t i) ∧
      ∀ i < 2 ^ R, ∀ j < 4, word m'.dmem (oTA m t + BitVec.ofNat 64 (32 * i + 8 * j)) =
        (X86.Model.Keccak.lane (LeafHash.leafH m'.dmem (hsA m) (bTA m t) i) j).toBitVec :=
  AJoined.each hj (Res := fun t => (∀ i < bNA m R, word m'.dmem (bTA m t + BitVec.ofNat 64 (8 * i)) = TTA m R t i) ∧
      ∀ i < 2 ^ R, ∀ j < 4, word m'.dmem (oTA m t + BitVec.ofNat 64 (32 * i + 8 * j)) =
        (X86.Model.Keccak.lane (LeafHash.leafH m'.dmem (hsA m) (bTA m t) i) j).toBitVec)
    fun tr r h1 h2 htr t ht1 ht2 => by
      have hp := htr.ret.1 t ht1 ht2
      have htn : t < nOf m := by omega
      have hon := sub_nw hA.c2N (hA.oin t htn)
      have hR := Nat.two_pow_pos R
      have hrr : ∀ p, (fam R).ro m p → r.2.dmem.get? p = m.dmem.get? p := fun p hp' => by
        have hw : ¬TaskWA (fam R) m tr.1 tr.2 r.1 p := fun hw => by
          rcases hw with hw | hw | hw | hw
          · exact ro_notO hA hw hp'
          · exact htr.entry.toIn.apart p hw (.inl hp')
          · exact ro_notG hA hw hp'
          · have := ro_map hA hp'
            rw [← htr.entry.toIn.shared p (.inl hp'), hw] at this
            exact absurd this (by decide)
        rw [htr.ret.2.1 p hw]
        exact htr.entry.toIn.shared p (.inl hp')
      have hf : SameOutside r.2.dmem m'.dmem (fun p => ¬((fam R).ro m p ∨ (fam R).out m tr.1 tr.2 p)) :=
        fun p hp' => by
          rcases Classical.not_not.mp hp' with h | h
          · rw [hro' p h, hrr p h]
          · exact htr.out p h
      have hrb : LeafHash.rbOf r.2.dmem (hsA m) = 8 * nnN m := by
        unfold LeafHash.rbOf
        rw [word_of_agree (o := 200) hA.hs.nw (by decide) fun q hq => hrr q (.inr (.inr (.inr (.inr (.inr (.inr
          (.inr (.inr (.inr (.inl hq))))))))))]
        exact hA.rb
      refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
      · rw [← hp.1 i hi]
        exact word_congr fun b hb => htr.out _ (outB h2 ht1 ht2 (blk_byte hA htn hi hb))
      · rw [TfB.leafH_congr hf (fun o ho hx => hx (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          (inRange_self hA.hs.nw ho))))))))))))) (fun o ho hx => hx (.inr (outB h2 ht1 ht2 ?_))), ← hp.2 i hi j hj]
        · refine word_congr fun b hb => htr.out _ (outO h2 ht1 ht2 ?_)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact inRange_self hon (by unfold NC27.oN; have := Nat.mul_le_mul_left 32 (Nat.succ_le_of_lt hi); omega)
        · rw [hrb] at ho
          rw [hrb, BitVec.add_assoc, ← BitVec.ofNat_add]
          refine inRange_self (sub_nw hA.c1N (hA.bin t htn)) ?_
          have h1 : nnN m * i + nnN m ≤ nnN m * 2 ^ R := by
            have := Nat.mul_le_mul_left (nnN m) (Nat.succ_le_of_lt hi); rw [Nat.mul_succ] at this; exact this
          unfold bNA
          rw [Nat.mul_assoc 8 (nnN m) i]
          omega

end

end

end X86.Pilot.TXF
