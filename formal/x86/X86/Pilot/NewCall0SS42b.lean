module

public import X86.Pilot.NewCall0SS42a

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's head, part 2

`h492`: the leanSPHINCS raw order's header from the raw orders' pair. `h495`: its length checked (the panic refuted,
`PS.iLt`), its pointer. `h499`: the slot's raw-order entry (the signature's index), the signatures' header.
-/

namespace X86.Pilot.NewCall0SS42b

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XW42
  X86.Pilot.NewCall0XS42a X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit
  X86.Pilot.NewCall0SW42 X86.Pilot.NewCall0SS42a

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **492 to 495**: the leanSPHINCS raw order's header. -/
theorem h492 {k : Nat} (hp : Placed code k) (hpre : Pre m) (hP : PS m) {st : MachineState} (hY : Z492 k m i d0 st) :
    Eventually (stepX) (Z495 k m i d0) st := by
  have hB := hY.sb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have h0 : M0 m i d0 := ⟨hB.rng.2, hB.m0⟩
  have hro := hP.c64R
  let E := Env.ofMachine st.data [(R m, 3392), (cw m 64, 16)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  obtain ⟨hmR, -⟩ := mapR hpre hkm
  have hm : Match E (J 16 (.load 0 832 8)) st.data :=
    match_J hpre hB.rsp ((load_eq (r := 0) rfl hmR (by decide)).trans hB.cst.c832)
  ok_split w492_ok with ax kp sp mem
  walk_open hp w492 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
  refine .done _ ⟨hpc1, sb_dmem hB he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)), (reg_of hm1 ax).trans ?_,
    (reg_all hm1 kp (q := .rcx) (by simp)).trans hY.rcx⟩
  show E.load 1 8 8 = _
  rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) (by decide), ro_word hpre hro hB.fr h0 (o := 8) (by decide)]
  rfl

/-- **495 to 499**: the header's length checked, its pointer. -/
theorem h495 {k : Nat} (hp : Placed code k) (hpre : Pre m) (hP : PS m) {st : MachineState} (hY : Z495 k m i d0 st) :
    Eventually (stepX) (Z499 k m i d0) st := by
  have hB := hY.sb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have h0 : M0 m i d0 := ⟨hB.rng.2, hB.m0⟩
  have hro := hP.roR
  have hl := hP.iLt i hB.rng.1 hB.rng.2
  let E := Env.ofMachine st.data [(R m, 3392), (roS m, 24)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  have hm : Match E (J 24 (.reg .rax)) st.data := match_J hpre hB.rsp hY.rax
  have hw : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (roS m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) ho, ro_word hpre hro hB.fr h0 ho]
  have hlen : E.load 1 16 8 = BitVec.ofNat 64 (lenAt m.dmem (roS m)) := (hw 16 (by decide)).trans (toN _)
  have hll : lenAt m.dmem (roS m) < 2 ^ 64 := BitVec.isLt _
  ok_split w495_ok with ax r13 kp sp mem
  walk_open hp w495 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hc1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rcx) (E.load 1 16 8))) = true at hc1
    rw [hY.rcx, hlen, ult_ofNat (by omega) hll] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    omega
  · have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    exact .done _ ⟨hpc1, sb_dmem hB he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
      (reg_of hm1 ax).trans (hw 8 (by decide)), (reg_all hm1 kp (q := .rcx) (by simp)).trans hY.rcx,
      (reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm)⟩

/-- **499 to 501**: the slot's raw-order entry, the signatures' header. -/
theorem h499 {k : Nat} (hp : Placed code k) (hpre : Pre m) (hP : PS m) {st : MachineState} (hY : Z499 k m i d0 st) :
    Eventually (stepX) (Z501 k m i d0) st := by
  have hB := hY.sb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have h0 : M0 m i d0 := ⟨hB.rng.2, hB.m0⟩
  have hro := hP.roER i hB.rng.1 hB.rng.2
  let E := Env.ofMachine st.data [(R m, 3392),
    (ptrAt m.dmem (roS m) + BitVec.ofNat 64 (8 * sI m i), 8)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  obtain ⟨hmR, -⟩ := mapR hpre hkm
  have hm : Match E (J 8 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rcx) (.lit 8)))) st.data := by
    refine match_J hpre hB.rsp ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 8)) = _
    rw [hY.rcx, hY.rax, mulN, Nat.mul_comm]
    simp only [BinOp.apply, low_W64, ext_W64]
  ok_split w499_ok with ax cx kp sp mem
  walk_open hp w499 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
  refine .done _ ⟨hpc1, sb_dmem hB he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)), (reg_of hm1 ax).trans ?_,
    (reg_of hm1 cx).trans ((load_eq (r := 0) rfl hmR (by decide)).trans hB.cst.c1096),
    (reg_all hm1 kp (q := .r13) (by simp)).trans hY.r13⟩
  show E.load 1 0 8 = _
  rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) (by decide), ro_word hpre hro hB.fr h0 (o := 0) (by decide), add0]
  rfl

end

end X86.Pilot.NewCall0SS42b
