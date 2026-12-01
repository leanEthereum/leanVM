module

public import X86.Pilot.GrpOrdInner

/-!
# `child::group_order`: a turn of the insertion

`noSwap`: entry `j - 1` not larger, member `i` stays at `j`: 88. `swapped`: what the swap leaves (`P64`). `inner`: the
seven leaves.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **No swap**: member `i` at `j`, its place in the order; 88. -/
theorem noSwap {k : Nat} {m : MachineData} (h : Pre m) {ob : BitVec 64} {i j : Nat} {st : MachineState}
    (hA : At64 k m ob i j st) {S : SState} (hS : w64N S = true) {st1 : MachineState}
    (hm : Match (E64 m ob j st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + 88))
    (hg : gtE (srt (elOf m) i (j - 1)) (elOf m i) = false) : At88 k m ob i st1 := by
  have hwf := wf64 h hA
  unfold w64N at hS
  ok_split hS with hmem hsp hr hks
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hks
  obtain ⟨kax, kbx, kcx, kbp, kdi, k8, k9, k10, k11, k12, k13, k14⟩ := hks
  have hd := Match.dmem_eq hm hwf hmem
  have hj1 := hA.j1
  have hstop : stopAt (srt (elOf m) i) (elOf m i) i = j := by
    rw [hA.stop]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact stopAt_ngt hg
  refine ⟨hpc, hA.lt, (hm.regs _ _ hsp).trans (eval_ptr rfl 16), (hm.regs _ _ kax).trans hA.rax,
    (hm.regs _ _ kdi).trans hA.rdi, (hm.regs _ _ k8).trans hA.r8, (hm.regs _ _ k9).trans hA.r9,
    (hm.regs _ _ k10).trans hA.r10, (hm.regs _ _ k11).trans hA.r11, (hm.regs _ _ k12).trans hA.r12,
    (hm.regs _ _ k13).trans (hA.r13.trans (sub_one (by have := hA.ji; omega)).symm),
    (hm.regs _ _ k14).trans hA.r14, by rw [hd]; exact hA.e24, by rw [hd]; exact hA.e88, by rw [hd]; exact hA.len,
    hA.mem.congr hd hm.df, ?_⟩
  rw [hd]
  show OrdAt _ ob (insAt (srt (elOf m) i) (stopAt (srt (elOf m) i) (elOf m i) i) (elOf m i)) (i + 1)
  rw [hstop]
  exact hA.srtd

/-- What the swap leaves. -/
structure P64 (m : MachineData) (ob : BitVec 64) (i j : Nat) (d d' : MachineData) : Prop where
  mem : MemS m ob d'
  rsp : rspOf d' = B m + BitVec.ofNat 64 16
  rcx : reg d' .rcx = BitVec.ofNat 64 (24 * (j - 1))
  ks : ∀ r ∈ [Reg64.rax, .rbx, .rbp, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14], reg d' r = reg d r
  e24 : word d'.dmem (B m + BitVec.ofNat 64 24) = word d.dmem (B m + BitVec.ofNat 64 24)
  e72 : word d'.dmem (B m + BitVec.ofNat 64 72) = word d.dmem (B m + BitVec.ofNat 64 72)
  e88 : word d'.dmem (B m + BitVec.ofNat 64 88) = word d.dmem (B m + BitVec.ofNat 64 88)
  srtd : OrdAt d'.dmem ob (insAt (srt (elOf m) i) (j - 1) (elOf m i)) (i + 1)

theorem swapped {k : Nat} {m : MachineData} (h : Pre m) {ob : BitVec 64} {i j : Nat} {st : MachineState}
    (hA : At64 k m ob i j st) {d' : MachineData} (hm : Match (E64 m ob j st.data) w64.S2 d') :
    P64 m ob i j st.data d' := by
  have hwf := wf64 h hA
  obtain ⟨ej, on, hb, hn, hF⟩ := e64 hA
  have hj1 := hA.j1
  have hji := hA.ji
  have hi := hA.lt
  have hn24 := h.n24
  have fo := ob_apart h hF hn
  have fn := h.frame.2.1
  unfold Apart at fo
  unfold NoWrap at fn
  let E := E64 m ob j st.data
  ok_split w64_ok with x1 x3 hsp hcx hks s0 s8 s16 s24 s32 s40 hww hr
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hks
  obtain ⟨kax, kbx, kbp, kdi, k8, k9, k10, k11, k12, k13, k14⟩ := hks
  have hX' : SameOutside st.data.dmem d'.dmem (fun q => InRange (B m + BitVec.ofNat 64 32) 24 q ∨
      InRange (ob + BitVec.ofNat 64 (24 * (j - 1))) 48 q) := by
    refine (hm.sameOutside_within hwf hww).mono fun q ⟨pr, hpr, b, sz, hb', q1, q2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact .inl ((inRange_iff ((h.frame.2.1.shift (o := 32) (n' := 24) (by decide) (by decide)))).mpr
        (by rw [toNat_add_ofNat _ _ (by omega_only [fn])]; dsimp only at q1 q2; omega_only [q1, q2]))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      dsimp only at q1 q2
      rw [ej] at q1 q2
      exact .inr ((inRange_iff (by rw [ej]; omega_only [on, hb])).mpr (by rw [ej]; omega_only [q1, q2]))
  have hX : SameOutside st.data.dmem d'.dmem (SW m ob) := hX'.mono fun q hq => by
    rcases hq with hq | hq
    · refine .inl ((inRange_iff ((h.frame.2.1.shift (o := 16) (n' := 40) (by decide) (by decide)))).mpr ?_)
      rw [inRange_iff ((h.frame.2.1.shift (o := 32) (n' := 24) (by decide) (by decide))),
        toNat_add_ofNat _ _ (by omega_only [fn])] at hq
      rw [toNat_add_ofNat _ _ (by omega_only [fn])]
      omega_only [hq]
    · rw [inRange_iff (by rw [ej]; omega_only [on, hb]), ej] at hq
      exact .inr (.inr ((inRange_iff hF.1).mpr (by omega_only [hq, hb])))
  obtain ⟨hM, -⟩ := MemS.keep h hn hA.mem hX (fun _ h => h) hm.df (hm.kept hwf)
  have kw : ∀ o, o + 8 ≤ 160 → (o + 8 ≤ 32 ∨ 56 ≤ o) →
      word d'.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho ho' => hX'.word fun jj hjj hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx
      · rw [fr_in h (by decide) (by decide) (by omega)] at hx; omega
      · rw [inRange_iff (by rw [ej]; omega_only [on, hb]), ej, toNat_add_ofNat _ _ (by omega_only [fn, ho, hjj])] at hx
        omega_only [hx, fo, ho, hjj, hb]
  obtain ⟨l0, l8, l16, l24, l32, l40⟩ := ld64 h hA
  have hw1 : ∀ o, o + 8 ≤ 48 → word d'.dmem (ob + BitVec.ofNat 64 (24 * (j - 1) + o)) =
      (loadSym w64.S2.mem 1 o 8).eval E := fun o ho => by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hm.word hwf (r := 1) (sz := 48) (by rw [hr]; rfl) rfl ho
  refine ⟨hM, (hm.regs _ _ hsp).trans (eval_ptr rfl 16), (hm.regs _ _ hcx).trans ?_, fun r hr' => ?_,
    kw 24 (by decide) (by decide), kw 72 (by decide) (by decide), kw 88 (by decide) (by decide), fun q hq => ?_⟩
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data .rcx) = _
    rw [hA.rcx]
    exact m24 hj1 (by omega_only [hji, hi, hn24])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hm.regs _ _ kax
    · exact hm.regs _ _ kbx
    · exact hm.regs _ _ kbp
    · exact hm.regs _ _ kdi
    · exact hm.regs _ _ k8
    · exact hm.regs _ _ k9
    · exact hm.regs _ _ k10
    · exact hm.regs _ _ k11
    · exact hm.regs _ _ k12
    · exact hm.regs _ _ k13
    · exact hm.regs _ _ k14
  · rw [insAt_swap _ _ (j - 1) q, show j - 1 + 1 = j by omega]
    by_cases q1 : q = j - 1
    · subst q1
      simp only [ite_true]
      refine ⟨(hw1 0 (by decide)).trans ?_, (hw1 8 (by decide)).trans ?_, (hw1 16 (by decide)).trans ?_⟩
      · rw [s0]; exact l24
      · rw [s8]; exact l32
      · rw [s16]; exact l40
    · by_cases q2 : q = j
      · subst q2
        simp only [q1, ite_false, ite_true]
        have e : ∀ o, 24 * q + o = 24 * (q - 1) + (24 + o) := fun o => by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [show 24 * q = 24 * (q - 1) + 24 by omega, hw1 24 (by decide), s24]; exact l0
        · rw [e 8, hw1 32 (by decide), s32]; exact l8
        · rw [e 16, hw1 40 (by decide), s40]; exact l16
      · simp only [q1, q2, ite_false]
        have hk : ∀ o, o + 8 ≤ 24 → word d'.dmem (ob + BitVec.ofNat 64 (24 * q + o)) =
            word st.data.dmem (ob + BitVec.ofNat 64 (24 * q + o)) := fun o ho => hX'.word fun jj hjj hx => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
          have e : (ob + BitVec.ofNat 64 (24 * q + o + jj)).toNat = ob.toNat + (24 * q + o + jj) :=
            toNat_add_ofNat _ _ (by omega_only [on, hi, hq, ho, hjj])
          rcases hx with hx | hx
          · rw [inRange_iff ((h.frame.2.1.shift (o := 32) (n' := 24) (by decide) (by decide))), e,
              toNat_add_ofNat _ _ (by omega_only [fn])] at hx
            omega_only [hx, fo, hi, hq, ho, hjj]
          · rw [inRange_iff (by rw [ej]; omega_only [on, hb]), e, ej] at hx
            omega_only [hx, q1, q2, ho, hjj, hj1]
        obtain ⟨a0, a8, a16⟩ := hA.srtd q hq
        exact ⟨(hk 0 (by decide)).trans a0, (hk 8 (by decide)).trans a8, (hk 16 (by decide)).trans a16⟩

end

end

end X86.Pilot.GrpOrd
