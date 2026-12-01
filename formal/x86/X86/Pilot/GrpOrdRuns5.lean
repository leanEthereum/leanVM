module

public import X86.Pilot.GrpOrdRuns4

/-!
# `child::group_order`: from 156

`post156`: what `w156`'s leaves past the store hold. `fromG`: the runs' head at `i + 1`, or 180; `grow_one` refuted.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- What `w156`'s leaves past the store hold. -/
structure P156 (m : MachineData) (ob rb : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  mem : MemR m ob rb d
  srtd : OrdAt d.dmem ob (ord m) (nOf m)
  done : RunsAt m d.dmem rb (runs (ord m) (i + 1)).length
  len : word d.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (runs (ord m) (i + 1)).length
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rax : reg d .rax = (ord m i).2.2
  cl : low .W8 (reg d .rcx) = BitVec.ofNat 8 1
  rbx : reg d .rbx = ob
  rsi : reg d .rsi = rb
  r8 : reg d .r8 = BitVec.ofNat 64 (gN m)
  r12 : reg d .r12 = BitVec.ofNat 64 (runs (ord m) (i + 1)).length
  r14 : reg d .r14 = BitVec.ofNat 64 (24 * nOf m)
  r15 : reg d .r15 = BitVec.ofNat 64 (24 * (i + 1))

theorem post156 {k : Nat} {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {i : Nat} {st : MachineState}
    (hA : AtG k m ob rb i st) {d : MachineData} (hm : Match (E156 k m rb (runs (ord m) i).length st.data) w156.S0 d) :
    P156 m ob rb i d := by
  obtain ⟨hpush, hl⟩ := lenG h hA
  have hwf := wf156 h hA
  have hg : gN m ≠ 0 := by omega
  obtain ⟨-, hF, -, -⟩ := hA.mem.blk.nz hg
  have p := hF.1
  have fn := h.frame.2.1
  unfold NoWrap at p fn
  have fo := AllocZeroed.fresh_apart hF (by omega) h.frame.1 (by decide) h.frame.2.1
  unfold Apart at fo
  have hn24 := h.n24
  have hgl := gN_le h
  let c := (runs (ord m) i).length
  let E := E156 k m rb c st.data
  have e : (rb + BitVec.ofNat 64 (16 * c)).toNat = rb.toNat + 16 * c := toNat_add_ofNat _ _ (by omega_only [p, hl])
  ok_split w156_ok with ax cx si bp sp r8 r12 r15 hks s48 s0 s8 hww hr
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hks
  obtain ⟨kbx, k14⟩ := hks
  have hX : SameOutside st.data.dmem d.dmem (fun q => InRange (B m + BitVec.ofNat 64 48) 8 q ∨
      InRange (rb + BitVec.ofNat 64 (16 * c)) 16 q) := by
    refine (hm.sameOutside_within hwf hww).mono fun q ⟨pr, hpr, b, sz, hb, q1, q2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ((inRange_iff ((h.frame.2.1.shift (o := 48) (n' := 8) (by decide) (by decide)))).mpr
        (by rw [toNat_add_ofNat _ _ (by omega_only [fn])]; dsimp only at q1 q2; omega_only [q1, q2]))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      dsimp only at q1 q2
      rw [e] at q1 q2
      exact .inr ((inRange_iff (by rw [e]; omega_only [p, hl])).mpr (by rw [e]; omega_only [q1, q2]))
  obtain ⟨hM, hw, hob⟩ := MemR.keep h hA.mem hX (fun q hq => by
      rcases hq with hq | hq
      · exact .inl hq
      · rw [inRange_iff (by rw [e]; omega_only [p, hl]), e] at hq
        exact .inr (.inl ((inRange_iff hF.1).mpr (by omega_only [hq, hl])))) hm.df (hm.kept hwf)
  have hn : nOf m ≠ 0 := by have := hA.lt; omega
  have hl1 : (runs (ord m) (i + 1)).length = c + 1 := by rw [hpush]; simp [c]
  have hreg : ∀ q s, w156.S0.reg q = some s → reg d q = s.eval E := fun q s hq => hm.regs q s hq
  have h12 : reg d .r12 = BitVec.ofNat 64 (runs (ord m) (i + 1)).length := by
    rw [hreg _ _ r12, hl1]
    show BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 1) = _
    rw [hA.r12, ofNat_add64]
  have hw1 : ∀ o, o + 8 ≤ 16 → word d.dmem (rb + BitVec.ofNat 64 (16 * c + o)) = (loadSym w156.S0.mem 1 o 8).eval E :=
    fun o ho => by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact hm.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl ho
  refine ⟨hM, ordKeep (fun j hj => hob hn j hj) hA.srtd, fun r hr => ?_,
    (hm.word hwf (r := 0) (sz := 160) (by rw [hr]; rfl) rfl (by decide)).trans
      (by rw [s48]; exact (hreg _ _ r12).symm.trans h12),
    (hreg _ _ sp).trans (eval_ptr rfl 16), (hreg _ _ ax).trans hA.r13,
    (congrArg (low .W8) (hreg _ _ cx)).trans ((lowMerge _ _).trans
      (by show low .W8 (BitVec.ofNat 64 1) = _; decide)), (hreg _ _ kbx).trans hA.rbx,
    (hreg _ _ si).trans hA.rbp, (hreg _ _ r8).trans ?_, h12, (hreg _ _ k14).trans hA.r14, (hreg _ _ r15).trans ?_⟩
  · rw [hl1] at hr
    by_cases hrc : r = c
    · subst hrc
      have hv : (runL m).getD c 0 = (ord m i).2.2 := by
        unfold runL
        rw [runs_getD (ord m) (show i + 1 ≤ nOf m from hA.lt) (by omega), hpush]
        exact getD_append_eq _ _
      refine ⟨?_, ?_⟩
      · rw [hv, show 16 * c = 16 * c + 0 from rfl, hw1 0 (by decide), s0]
        exact hA.rax
      · rw [hw1 8 (by decide), s8]
        rfl
    · have hrc' : r < c := by omega
      have k : ∀ o, o + 8 ≤ 16 → word d.dmem (rb + BitVec.ofNat 64 (16 * r + o)) =
          word st.data.dmem (rb + BitVec.ofNat 64 (16 * r + o)) := fun o ho => hX.word fun j hj hx => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        have e2 : (rb + BitVec.ofNat 64 (16 * r + o + j)).toNat = rb.toNat + (16 * r + o + j) :=
          toNat_add_ofNat _ _ (by omega_only [p, hl, hrc', ho, hj])
        rcases hx with hx | hx
        · rw [inRange_iff ((h.frame.2.1.shift (o := 48) (n' := 8) (by decide) (by decide))), e2,
            toNat_add_ofNat _ _ (by omega_only [fn])] at hx
          omega_only [hx, fo, hl, hrc', ho, hj]
        · rw [inRange_iff (by rw [e]; omega_only [p, hl]), e2, e] at hx
          omega_only [hx, hrc', ho, hj]
      exact ⟨(k 0 (by decide)).trans (hA.done r hrc').1, (k 8 (by decide)).trans (hA.done r hrc').2⟩
  · show E.load 0 16 8 = _
    rw [load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) (by decide)]
    exact hA.mem.vec (16, BitVec.ofNat 64 (gN m)) (by simp)
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .r15) = _
    rw [hA.r15, ofNat_add64]
    congr 1
    omega

end

end

end X86.Pilot.GrpOrd
