module

public import NativeRustcVmX64.Bus.AccumulateSide.LoopKA
import all NativeRustcVmX64.Bus.AccumulateSide.Exec

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

private theorem ones_select (hp : Placed code k) (h : Pre L rows bl Fm SL m0) (hee : EqSpec)
    {j : Nat} (hj : j < SL.framework.size) {m : MachineData}
    (hst : St m0 noWrites (frontV SL m0 (cA SL m0) j) onesHead 8 m) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b8Offset) ∧
      St m0 noWrites (frontV SL m0 (cA SL m0) j) OFollow 8 d.data ∧
      NativeRustcVm.EWAt d.data.dmem (off (fb m0) 32) (fsel SL (ptA m0) j))
      ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  have hlen := h.fw.1
  let pa := off (stackArg m0 1) (16 + 16 * j)
  let rs := [(rspOf m0 + 8#64, 80), (pa, 16)]
  let ret := (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  let e := envRo m0 m rs ret
  let p := fpl SL j
  have hpl := fw_place h hj
  have hinP : In m0 pa 16 := In.sub h.slIn (by change 16 + 16 * j + 16 ≤ 968; omega) (by native_decide)
  have hwf : e.WFRo := wfRo h hst.fr.kept (by
    intro q hq; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h.argsIn.1
    · exact hinP.1)
  have h15 := hst.hd.reg (r := .r15) (i := 25) (by native_decide)
  have h11 := hst.hd.reg (r := .r11) (i := 8) (by native_decide)
  have h12 := hst.hd.reg (r := .r12) (i := 24) (by native_decide)
  have hm : Match e onesS m := hst.mt ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    (allOf_append argAliases_ok ⟨by
      change m.regs.get64 .r15 = pa + 0#64
      rw [h15, BitVec.add_zero]; rfl, trivial⟩)
  have x0 : e.load 2 0 8 = BitVec.ofNat 64 p.variableCount :=
    St.load h hst noWrites_outs h.slIn (rest := rs) (ret := ret) (r := 2)
      (j := 16 + 16 * j) (o' := 0) rfl (by change 16 + 16 * j + 0 + 8 ≤ 968; omega) hpl.2.2.1
  have x1 : e.load 2 8 8 = BitVec.ofNat 64 p.index :=
    St.load h hst noWrites_outs h.slIn (rest := rs) (ret := ret) (r := 2)
      (j := 16 + 16 * j) (o' := 8) rfl (by change 16 + 16 * j + 8 + 8 ≤ 968; omega)
      (by rw [← off_off]; exact hpl.2.2.2)
  have hr : exec b7 onesS = some (selFramework.out, .call eqLabel) := selFramework.run
  refine St.run h (rest := rs) (sz := [296, 80, 16]) (vs := fun _ ↦ 0) (ret := ret)
    (D0 := onesHead) (D' := OFollow) (o' := 0) rfl
    (infix_of b7_in_code (by simp [b7]) hp) hr (fun _ _ ↦ rfl) hst.fr hst.same
    (hst.hd.reg0 (by native_decide) rfl) (by native_decide) hwf hm
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    fun st hm' hpc hs _ ↦ ?_
  obtain ⟨gdi, gsi, gdx, gcx, gr8⟩ := selector_words (m0 := m0) hm' (z := Rg .r12) (d := .lit 8)
    (j := 32) h12 rfl rfl
    (hst.arg h noWrites_outs (i := 8) (by native_decide)) (show e.regs .r11 = stackArg m0 7 from h11)
    x0 x1 hpl.1 hpl.2.1 rfl rfl rfl rfl rfl
  refine call_selector h hee hs hpc (by native_decide) (by native_decide) (by native_decide) gdi gsi gdx gcx gr8
    fun d hd hx ↦ .done _ ⟨?_, hd, hx⟩
  change Host.addrOf (k + b7Offset + b7.length) = _
  rw [Nat.add_assoc, b7_next]

private theorem ones_add (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {j : Nat} (hj : j < SL.framework.size) {m : MachineData}
    (hst : St m0 noWrites (frontV SL m0 (cA SL m0) j) OFollow 8 m)
    (hsel : NativeRustcVm.EWAt m.dmem (off (fb m0) 32) (fsel SL (ptA m0) j)) :
    Eventually (step1 Host.exe) (fun d ↦
      (d.pc = Host.addrOf (k + b7Offset) ∧ j + 1 < SL.framework.size ∧
        St m0 noWrites (frontV SL m0 (cA SL m0) (j + 1)) onesHead 8 d.data) ∨
      (d.pc = Host.addrOf (k + b9Offset) ∧ j + 1 = SL.framework.size ∧
        St m0 noWrites (frontV SL m0 (cA SL m0) (j + 1)) frontDone 8 d.data))
      ⟨m, Host.addrOf (k + b8Offset)⟩ := by
  let rs := [(rspOf m0 + 8#64, 80)]
  let e := envRo m0 m rs 0
  let W := frontV SL m0 (cA SL m0) (j + 1)
  have hr : exec b8 aS = some (stepFramework.out, .cond cOnes label_6) := stepFramework.run
  refine St.run h (rest := rs) (sz := [296, 80]) (vs := fun _ ↦ 0) (ret := 0)
    (D0 := OFollow) (D' := onesFixed) (o' := 8) rfl
    (infix_of b8_in_code (by simp [b8]) hp) hr nofun hst.fr hst.same (hst.hd.reg0 (by native_decide) rfl)
    (by native_decide) (wfRo h hst.fr.kept (by intro q hq; cases List.mem_singleton.mp hq; exact h.argsIn.1))
    (hst.mt ⟨rfl, rfl, trivial⟩ trivial trivial argAliases_ok) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) fun st _ hpc hh hfresh ↦ ?_
  have h13 := hst.hd.reg (r := .r13) (i := 16) (by native_decide)
  have hbp := hst.hd.reg (r := .rbp) (i := 17) (by native_decide)
  have hbx := hst.hd.reg (r := .rbx) (i := 18) (by native_decide)
  have h14 := hst.hd.reg (r := .r14) (i := 23) (by native_decide)
  have h15 := hst.hd.reg (r := .r15) (i := 25) (by native_decide)
  have hout := loadEW (e := e) (r := 0) (j := 32) hsel
  have hstep := onesF_succ SL (ptA m0) j
  have hInc : 16#64 + m.regs.get64 .r15 = off (stackArg m0 1) (16 + 16 * (j + 1)) := by
    rw [h15]; change 16#64 + off (stackArg m0 1) (16 + 16 * j) = _
    rw [BitVec.add_comm, show off (stackArg m0 1) (16 + 16 * j) + 16#64 =
      off (off (stackArg m0 1) (16 + 16 * j)) 16 from rfl, off_off]
    congr 1
  have hMore : cOnes.eval e = decide (j + 1 ≠ SL.framework.size) := by
    change (!(decide (16#64 + m.regs.get64 .r15 = m.regs.get64 .r14))) = _
    rw [hInc, h14, ← decide_not]
    change decide (off (stackArg m0 1) (16 + 16 * (j + 1)) ≠
      off (stackArg m0 1) (16 + 16 * SL.framework.size)) = _
    have hb := h.slIn.1.1.2
    change (stackArg m0 1).toNat + 968 ≤ 2 ^ 64 at hb
    have hl := h.fw.1
    congr 1
    apply propext
    exact not_congr ((liftEq (a := stackArg m0 1) (i := 16 + 16 * (j + 1))
      (j := 16 + 16 * SL.framework.size) (by omega)).trans (by omega))
  have hnew : Holds [(fb m0, F + 8)] W
      (onesSum ++ [(Rg .r15, 25), (Rg .r11, 8)]) st.data := by
    refine holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_nil _ _ _)))))
    · rw [hfresh (Rg .r13) (bxor (Rg .r13) (bits 0 32)) rfl (by rfl)]
      change U (m.regs.get64 .r13 ^^^ e.load 0 32 8) = (onesF SL (ptA m0) (j + 1)).c0
      rw [h13, hout.1, hstep, add_c0, ← UInt64.toBitVec_xor]; rfl
    · rw [hfresh (Rg .rbp) (bxor (Rg .rbp) (bits 0 40)) rfl (by rfl)]
      change U (m.regs.get64 .rbp ^^^ e.load 0 40 8) = (onesF SL (ptA m0) (j + 1)).c1
      rw [hbp, hout.2.1, hstep, add_c1, ← UInt64.toBitVec_xor]; rfl
    · rw [hfresh (Rg .rbx) (bxor (Rg .rbx) (bits 0 48)) rfl (by rfl)]
      change U (m.regs.get64 .rbx ^^^ e.load 0 48 8) = (onesF SL (ptA m0) (j + 1)).c2
      rw [hbx, hout.2.2, hstep, add_c2, ← UInt64.toBitVec_xor]; rfl
    · rw [hfresh (Rg .r15) (plus (.lit 16) (Rg .r15)) rfl (by rfl)]; exact congrArg U hInc
    · rw [hfresh (Rg .r11) (bits 1 56) rfl (by rfl)]
      exact congrArg U (hst.arg h noWrites_outs (i := 7) (by native_decide))
  have hadd := St.add hh (V' := W) (fun q hq ↦ by
    have hmem : q.2 ∈ [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 23, 24] :=
      (by decide : ∀ q ∈ onesFixed, q.2 ∈ [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 23, 24]) q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with he | he | he | he | he | he | he | he | he | he | he | he <;> rw [he] <;> rfl) hnew
  simp only [PcOk] at hpc
  rw [hMore] at hpc
  by_cases hn : j + 1 = SL.framework.size
  · refine .done _ (.inr ⟨?_, hn, hadd.sub (D' := frontDone) (by native_decide)⟩)
    have hc : decide (j + 1 ≠ SL.framework.size) = false := decide_eq_false (not_not_intro hn)
    rw [hc] at hpc
    change st.pc = Host.addrOf (k + b8Offset + b8.length) at hpc
    rw [hpc]
    rw [Nat.add_assoc, b8_next]
  · refine .done _ (.inl ⟨?_, by omega, hadd.sub (D' := onesHead) (by native_decide)⟩)
    rw [hpc, decide_eq_true hn]; exact hp.label label_6_at

theorem ones_turn (hp : Placed code k) (h : Pre L rows bl Fm SL m0) (hee : EqSpec)
    {j : Nat} (hj : j < SL.framework.size) {m : MachineData}
    (hst : St m0 noWrites (frontV SL m0 (cA SL m0) j) onesHead 8 m) :
    Eventually (step1 Host.exe) (fun d ↦
      (d.pc = Host.addrOf (k + b7Offset) ∧ j + 1 < SL.framework.size ∧
        St m0 noWrites (frontV SL m0 (cA SL m0) (j + 1)) onesHead 8 d.data) ∨
      (d.pc = Host.addrOf (k + b9Offset) ∧ j + 1 = SL.framework.size ∧
        St m0 noWrites (frontV SL m0 (cA SL m0) (j + 1)) frontDone 8 d.data))
      ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  refine Eventually.bind (ones_select hp h hee hj hst) fun ⟨d, pc⟩ ⟨hpc, hd, hx⟩ ↦ ?_
  simp only at hpc hd hx; subst pc
  exact ones_add hp h hj hd hx

end
end NativeRustcVmX64.Bus.AccumulateSide
