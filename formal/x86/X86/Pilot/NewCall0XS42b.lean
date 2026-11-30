module

public import X86.Pilot.NewCall0XS42a

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's head (42 to 153), part 2

`h128`: the raw order's header from its cell. `h129`: its length checked (the panic refuted, `PX.nXl`), its pointer.
`h132`: the slot's raw-order entry (the signature's index), the signatures' header.
-/

namespace X86.Pilot.NewCall0XS42b

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XSteps1
  X86.Pilot.NewCall0XW42 X86.Pilot.NewCall0XS42a

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **128 to 129**: the raw order's header. -/
theorem h128 {k : Nat} (hp : Placed code k) (hpre : Pre m) (hx : PX m) (h0 : M0 m i d0) {st : MachineState}
    (hY : Y128 k m i d0 st) : Eventually (stepX) (Y129 k m i d0) st := by
  have hB := hY.xb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have hro := hx.c64R
  let E := Env.ofMachine st.data [(R m, 3392), (cw m 64, 8)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  have hm : Match E (J 8 (.reg .rcx)) st.data := match_J hpre hB.rsp hY.rcx
  ok_split w128_ok with cx kp sp mem
  walk_open hp w128 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
  refine .done _ ⟨hpc1, xb_dmem hB he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
    (reg_all hm1 kp (q := .rax) (by simp)).trans hY.rax, (reg_of hm1 cx).trans ?_⟩
  show E.load 1 0 8 = _
  rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) (by decide), ro_word hpre hro hB.fr h0 (o := 0) (by decide), add0]
  rfl

/-- **129 to 132**: the raw order's length checked, its pointer. -/
theorem h129 {k : Nat} (hp : Placed code k) (hpre : Pre m) (hx : PX m) (hi : nC m ≤ i ∧ i < nC m + nX m)
    (h0 : M0 m i d0) {st : MachineState} (hY : Y129 k m i d0 st) : Eventually (stepX) (Y132 k m i d0) st := by
  have hB := hY.xb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have hro := hx.roR
  have hl := hx.nXl
  have hcx := hx.nCX
  let E := Env.ofMachine st.data [(R m, 3392), (roX m, 24)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  have hm : Match E (J 24 (.reg .rcx)) st.data := match_J hpre hB.rsp hY.rcx
  have hw : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (roX m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) ho, ro_word hpre hro hB.fr h0 ho]
  have hlen : E.load 1 16 8 = BitVec.ofNat 64 (lenAt m.dmem (roX m)) := (hw 16 (by decide)).trans (toN _)
  have hll : lenAt m.dmem (roX m) < 2 ^ 64 := BitVec.isLt _
  ok_split w129_ok with cx kp sp mem
  walk_open hp w129 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hc1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rax) (E.load 1 16 8))) = true at hc1
    rw [hY.rax, hlen, ult_ofNat (by omega) hll] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    omega
  · have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    exact .done _ ⟨hpc1, xb_dmem hB he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
      (reg_all hm1 kp (q := .rax) (by simp)).trans hY.rax, (reg_of hm1 cx).trans (hw 8 (by decide))⟩

/-- **132 to 134**: the slot's raw-order entry, the signatures' header. -/
theorem h132 {k : Nat} (hp : Placed code k) (hpre : Pre m) (hx : PX m) (hi : nC m ≤ i ∧ i < nC m + nX m)
    (h0 : M0 m i d0) {st : MachineState} (hY : Y132 k m i d0 st) : Eventually (stepX) (Y134 k m i d0) st := by
  have hB := hY.xb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have hro := hx.roER i hi.1 hi.2
  let E := Env.ofMachine st.data [(R m, 3392),
    (ptrAt m.dmem (roX m) + BitVec.ofNat 64 (8 * (i - nC m)), 8)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  obtain ⟨hmR, -⟩ := mapR hpre hkm
  have hm : Match E (J 8 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax) (.lit 8)))) st.data := by
    refine match_J hpre hB.rsp ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 8)) = _
    rw [hY.rcx, hY.rax, mulN, Nat.mul_comm]
    simp only [BinOp.apply, low_W64, ext_W64]
  ok_split w132_ok with ax cx kp sp mem
  walk_open hp w132 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
  refine .done _ ⟨hpc1, xb_dmem hB he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)), (reg_of hm1 ax).trans ?_,
    (reg_of hm1 cx).trans ((load_eq (r := 0) rfl hmR (by decide)).trans hB.cst.c1088)⟩
  show E.load 1 0 8 = _
  rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) (by decide), ro_word hpre hro hB.fr h0 (o := 0) (by decide), add0]
  rfl

end

end X86.Pilot.NewCall0XS42b
