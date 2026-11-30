module

public import X86.Pilot.ExecScalarsSetupKit
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: byte `t` of two names of one length (`IOk`)

At `t` = the length the names would be equal, which `WitOk.dist` excludes (so `t` is below the length and the two
names' pointers differ: the bytes read are two apart addresses). `wI` from 37: the bytes equal, the next byte (37);
they differ, as `wJ`'s next `j`, `i` or the end.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

/-- At the length, or at one pointer, two names of one length would be equal. -/
theorem lt_ne {k : Nat} {m : MachineData} {i j t : Nat} {st : MachineState} (he : EP m) (hA : At37 k m i j t st) :
    t < nameL m i ∧ nameP m i ≠ nameP m j := by
  have hl := hA.lt
  obtain ⟨u, hu, hne⟩ := he.wit.dist i (by omega) j hl.1 hA.len.symm
  refine ⟨?_, fun e => hne (by unfold nameB; rw [e])⟩
  refine Nat.lt_of_le_of_ne hA.le fun e => hne (hA.eq u (by omega))

/-- **Byte `t` of both names** (`IOk`). -/
theorem iOk {k : Nat} (hp : Placed code k) : IOk k := by
  intro m i j t st he hA
  have hP := hA.pro
  have hl := hA.lt
  have hnw := he.wit.nw
  have hn : nStreams m < 2 ^ 64 := BitVec.isLt _
  obtain ⟨htL, hpn⟩ := lt_ne he hA
  have hLj := hA.len
  obtain ⟨hmI, hnwI, hagI⟩ := nameOk he hP hl.2 (by omega)
  obtain ⟨hmJ, hnwJ, hagJ⟩ := nameOk he hP (i := j) (by omega) (by omega)
  rw [hLj] at hmJ hnwJ hagJ
  unfold NoWrap at hnwI hnwJ
  have eI : (nameP m i + BitVec.ofNat 64 t).toNat = (nameP m i).toNat + t := toNat_add_ofNat _ _ (by omega)
  have eJ : (nameP m j + BitVec.ofNat 64 t).toNat = (nameP m j).toNat + t := toNat_add_ofNat _ _ (by omega)
  have hne : (nameP m i).toNat ≠ (nameP m j).toNat := fun e => hpn (BitVec.eq_of_toNat_eq e)
  have hmI1 : Mapped st.data.dmem (nameP m i + BitVec.ofNat 64 t) 1 := hmI.shift (by omega)
  have hmJ1 : Mapped st.data.dmem (nameP m j + BitVec.ofNat 64 t) 1 := hmJ.shift (by omega)
  let E := Env.ofMachine st.data [(nameP m j + BitVec.ofNat 64 t, 1), (nameP m i + BitVec.ofNat 64 t, 1)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨hmJ1, by unfold NoWrap; omega⟩, ⟨hmI1, by unfold NoWrap; omega⟩, trivial⟩ ?_
    refine List.pairwise_pair.mpr ?_
    show Apart (nameP m j + BitVec.ofNat 64 t) 1 (nameP m i + BitVec.ofNat 64 t) 1
    unfold Apart
    omega
  have hrdi : st.data.regs.get64 .rdi = nameP m j := hA.rdi
  have hrbp : st.data.regs.get64 .rbp = nameP m i := hA.rbp
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 t := hA.r8
  have hm : Match E SI st.data := by
    match_with using [SI] [hrdi, hrbp, hr8] []
  have hB0 : E.load 0 0 1 = nameB m j t := by
    rw [load_eqN (r := 0) rfl hmJ1 (by decide), add_ofNat_zero]
    exact (hagJ.sub (o := t) (k := 1) (by omega)).wdN (Nat.le_refl 1)
  have hB1 : E.load 1 0 1 = nameB m i t := by
    rw [load_eqN (r := 1) rfl hmI1 (by decide), add_ofNat_zero]
    exact (hagI.sub (o := t) (k := 1) (by omega)).wdN (Nat.le_refl 1)
  have hbJ : (nameB m j t).toNat < 2 ^ 8 := by
    obtain ⟨hm0, -, -⟩ := he.wit.name j (by omega)
    rw [hLj] at hm0
    exact wordN1_lt (hm0.shift (o := t) (n' := 1) (by omega))
  have hbI : (nameB m i t).toNat < 2 ^ 8 :=
    wordN1_lt ((he.wit.name i hl.2).1.shift (o := t) (n' := 1) (by omega))
  have cA := c48 (E := E) (w := wit m) (i := i) (j := j) hA.rsi hA.rdx hl.1 (by omega)
  have cT : (SBool.cmp .eq .W64 (.reg .r13) (.reg .r8)).eval E = decide (nameL m i = t) := by
    refine cEq ?_ ?_
    · show (st.data.regs.get64 .r13).toNat = _
      rw [show st.data.regs.get64 .r13 = _ from hA.r13, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    · show (st.data.regs.get64 .r8).toNat = _
      rw [hr8, BitVec.toNat_ofNat]
      have hL : nameL m i < 2 ^ 64 := BitVec.isLt _
      exact Nat.mod_eq_of_lt (by show t < 2 ^ 64; omega)
  have cR : (SBool.cmp .eq .W64 (.reg .rcx) (.reg .rbx)).eval E = decide (i + 1 = nStreams m) := by
    refine cEq ?_ ?_
    · show (st.data.regs.get64 .rcx).toNat = _
      rw [show st.data.regs.get64 .rcx = _ from hA.rcx, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by show i + 1 < 2 ^ 64; omega)
    · show (st.data.regs.get64 .rbx).toNat = _
      rw [show st.data.regs.get64 .rbx = _ from hP.rbx]
      rfl
  have f2 := wI_f2
  simp only [Bool.and_eq_true] at f2
  obtain ⟨n2, n3⟩ := f2
  walk_open hp wI hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- 166: the names equal
    exfalso
    have h1 := hc1.1
    simp only [cT, decide_eq_true_eq] at h1
    omega
  · -- 37: the bytes equal
    have h1 := cByte hB0 hB1 hbJ hbI hc1.1
    have h2 := hc1.2.1
    simp only [cT, decide_eq_false_iff_not] at h2
    have f := wI_f1
    simp only [Bool.and_eq_true, beq_iff_eq, keepS, List.all_cons, List.all_nil, Bool.and_true] at f
    obtain ⟨⟨g0, g1⟩, g2, g3, g4, g5, g6, g7, g8⟩ := f
    refine .done _ (.inl ⟨by omega, hpc1, pro_post hP hwf hm1 g0, hl, (reg_of hm1 g3).trans hA.rcx,
      (reg_of hm1 g2).trans hA.rax, (reg_of hm1 g4).trans hA.rdx, (reg_of hm1 g5).trans hA.rsi,
      (reg_of hm1 g6).trans hA.r13, (reg_of hm1 g7).trans hA.rbp, (reg_of hm1 g8).trans hA.rdi, ?_, hLj,
      by omega, fun u hu => ?_⟩)
    · rw [reg, reg_of hm1 g1]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r8) (BitVec.ofNat 64 1) = _
      rw [hr8]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      exact (Nat.add_mod t 1 _).symm
    · rcases Nat.lt_or_ge u t with hu' | hu'
      · exact hA.eq u hu'
      · rw [show u = t by omega]
        exact h1.symm
  · -- 31: the bytes differ, not the last `j`
    have h1 := hc1.1
    simp only [evalNot, cA, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    obtain ⟨p, r1, r2, r3, r4, r5⟩ := nxt hP hwf hm1 n2 hA.rcx hA.rax hA.rdx hA.rsi hA.r13
    exact .done _ (.inr (.inl ⟨by omega, hpc1, p, ⟨by omega, hl.2⟩, r1, r2, r3, r4, r5⟩))
  · -- 22: the bytes differ, the last `j`, not the last `i`
    have h1 := hc1.1
    have h2 := hc1.2.1
    simp only [evalNot, cA, cR, Bool.not_eq_true', Bool.not_eq_false', decide_eq_false_iff_not,
      decide_eq_true_eq] at h1 h2
    obtain ⟨p, r1, r2, -, -, -⟩ := nxt hP hwf hm1 n3 hA.rcx hA.rax hA.rdx hA.rsi hA.r13
    exact .done _ (.inr (.inr (.inl ⟨h2, by omega, hpc1, p, ⟨by omega, by omega⟩, r1, r2⟩)))
  · -- 50: the bytes differ, the last `j` and `i`
    have h1 := hc1.1
    have h2 := hc1.2.1
    simp only [evalNot, cA, cR, Bool.not_eq_false', decide_eq_true_eq] at h1 h2
    obtain ⟨p, -⟩ := nxt hP hwf hm1 n3 hA.rcx hA.rax hA.rdx hA.rsi hA.r13
    exact .done _ (.inr (.inr (.inr ⟨h2, h1, hpc1, p⟩)))

end

end X86.Pilot.ExecScalarsSetup
