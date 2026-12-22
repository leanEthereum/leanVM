module

public import NativeRustcVmX64.Bus.AccumulateSide.Vals
public import NativeRustcVmX64.Bus.AccumulateSide.TPre
import NativeRustcVmX64.Bus.AccumulateSide.Arith

/-! From the framework result to the first table turn. The two counts agree, and the padding sum starts at zero. -/

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.AccumulateSide
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

private abbrev capDec : Sym := .bin .sub .W64 (.load 2 64 8) (.lit 1)
private abbrev capTest : SBool :=
  (SBool.cmp .ult .W64 capDec (.lit 55)).not.and (SBool.cmp .eq .W64 capDec (.lit 55)).not
private abbrev capRcx : Sym :=
  .ite (SBool.cmp .ult .W64 (Lw 56) (.load 2 64 8)).not (.load 2 64 8) (Lw 56)

/-- The locations that the setup leaves unchanged, still using the framework's value indices. -/
private def kept : List (Sym × Nat) :=
  [(Lw 72, 3), (Lw 104, 14), (Lw 112, 15), (Lw 120, 13), (Lw 128, 5), (Lw 144, 1),
    (Rg .r13, 16), (Rg .rbp, 17), (Rg .rbx, 18), (Rg .r11, 8)]

public section

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

set_option maxHeartbeats 1000000 in
/-- The count guard is not taken, and the first table turn starts with the original forms. -/
theorem toTables (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hf : St m0 noWrites (frontV SL m0 (cA SL m0) SL.framework.size) frontDone 8 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b13Offset) ∧ TableAt h 0 st.data)
      ⟨m, Host.addrOf (k + b11Offset)⟩ := by
  let args := (rspOf m0 + 8#64, 80)
  let side := (stackArg m0 1, 968)
  let e := envRo m0 m [args, side] 0
  have hwf : e.WFRo := wfRo h hf.fr.kept fun p hp' ↦ by
    rcases (show p = args ∨ p = side by simpa using hp') with rfl | rfl
    · exact h.argsIn.1
    · exact h.slIn.1
  have hslarg : e.load 1 8 8 = stackArg m0 1 :=
    hf.arg h noWrites_outs (rest := [side]) (ret := 0) (vs := fun _ ↦ 0) (i := 1) (by native_decide)
  have hm : Match e slS m := hf.mt ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    (allOf_append argAliases_ok ⟨by
      change e.load 1 8 8 = stackArg m0 1 + BitVec.ofInt 64 0
      simpa only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using hslarg, trivial⟩)
  have hlo := h.blen
  have hhi : bl.length ≤ 56 := h.sl_size ▸ h.tb.1
  have hc : e.load 2 64 8 = BitVec.ofNat 64 bl.length := by
    rw [← h.sl_size]
    exact hf.load h noWrites_outs h.slIn (r := 2) (j := 0) (n' := 968) (by simp [off, side]) (by native_decide) h.tb.2
  have ha : e.load 0 64 8 = BitVec.ofNat 64 bl.length :=
    (hf.hd.load (r := 0) (o := 64) (i := 0) (by native_decide)).trans (bv_eq h.count)
  have hdec : capDec.eval e = BitVec.ofNat 64 (bl.length - 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hc]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      simp only [BitVec.le_def, bvNat (show bl.length < 2 ^ 64 by omega)]; exact hlo)]
    rw [bvNat (by omega : bl.length < 2 ^ 64), bvNat (by omega : bl.length - 1 < 2 ^ 64)]
    rfl
  have hguard : capTest.eval e = false := by
    change (!(CmpOp.apply .ult .W64 (capDec.eval e) 55#64) &&
      !(CmpOp.apply .eq .W64 (capDec.eval e) 55#64)) = false
    rw [hdec]
    by_cases hlt : bl.length - 1 < 55
    · simp [CmpOp.apply, low_W64, BitVec.ult, bvNat (show bl.length - 1 < 2 ^ 64 by omega), hlt]
    · rw [show bl.length - 1 = 55 by omega]; native_decide
  have hstep : exec b11 slS = some (after b11 slS, .cond capTest ".LAccumulateSide_8") :=
    run_b11.trans (by rw [after_eq run_b11])
  refine St.run h (rest := [args, side]) (ret := 0) (vs := fun _ ↦ 0)
    (D' := frontDone) (o' := 8) rfl (infix_of b11_in_code (by simp [b11]) hp)
    hstep nofun hf.fr hf.same (hf.hd.reg0 (by native_decide) rfl) (by native_decide) hwf hm
    (by rw [after_eq run_b11]; native_decide) (by rw [after_eq run_b11]; native_decide)
    (by native_decide) (by change trackOk [296, 80, 968] _ _ _ = true; rw [after_eq run_b11]; native_decide)
    fun st hmatch hpc hf' _ ↦ ?_
  change PcOk e (.cond capTest ".LAccumulateSide_8") (Host.addrOf (k + b11Offset + b11.length)) st at hpc
  simp only [PcOk, hguard, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b11_next] at hpc
  have hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 bl.length := by
    rw [hmatch.regs .rcx capRcx (by rw [after_eq run_b11]; rfl)]
    change (if (SBool.cmp .ult .W64 (Lw 56) (.load 2 64 8)).not.eval e
      then e.load 2 64 8 else e.load 0 64 8) = BitVec.ofNat 64 bl.length
    rw [ha, hc, ite_self]
  have hf'' := hf'.add (E := [(Rg .rcx, 0)]) (fun _ _ ↦ rfl)
    (holds_cons (s := Rg .rcx) (i := 0) (by
      unfold tval
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [hcx, ← bv_eq h.count]; rfl) (holds_nil _ _ _))
  obtain ⟨d, pc⟩ := st
  simp only at hpc hf'' hcx
  subst hpc
  let e' := envRo m0 d [args] 0
  have hwf' : e'.WFRo := wfRo h hf''.fr.kept fun p hp' ↦ by
    have he : p = args := by simpa using hp'
    subst p; exact h.argsIn.1
  have hm' : Match e' aS d := hf''.mt ⟨rfl, rfl, trivial⟩ trivial trivial argAliases_ok
  have hstep' : exec b12 aS = some (after b12 aS, .fall) := run_b12.trans (by rw [after_eq run_b12])
  refine St.run h (rest := [args]) (ret := 0) (vs := fun _ ↦ 0)
    (D' := kept) (o' := 8) rfl (infix_of b12_in_code (by simp [b12]) hp)
    hstep' nofun hf''.fr hf''.same (hf''.hd.reg0 (by native_decide) rfl) (by native_decide) hwf' hm'
    (by rw [after_eq run_b12]; native_decide) (by rw [after_eq run_b12]; native_decide)
    (by native_decide) (by change trackOk [296, 80] _ _ _ = true; rw [after_eq run_b12]; native_decide)
    fun st' _ hpc' hs hout ↦ ?_
  have put {s : Sym} {i : Nat} {c : Sym} (hl : loc0 s = true)
      (hc' : content [296, 80] (after b12 aS) s = some c) (hv : c.eval e' = (TV h 0 i).toBitVec) :
      tval [(fb m0, F + 8)] st'.data s = TV h 0 i := by
    rw [hout s c hl hc', hv, UInt64.ofBitVec_toBitVec]
  have h16 : e'.load 0 24 8 = reg m0 .rcx :=
    hf''.hd.load (r := 0) (o := 24) (i := 2) (by native_decide)
  have h72 : e'.load 0 80 8 = reg m0 .rdx := hf''.hd.load (r := 0) (o := 80) (i := 3) (by native_decide)
  have h136 : e'.load 0 144 8 = reg m0 .rsi := hf''.hd.load (r := 0) (o := 144) (i := 4) (by native_decide)
  refine .done _ ⟨by simpa only [PcOk, Nat.add_assoc, b12_next] using hpc',
    ⟨hs.fr, (hs.widen (O' := outs m0) noWrites_outs).same, ?_⟩, ?_⟩
  · intro p hp'
    simp only [DTableHead, DTableCore, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · apply put rfl (by rw [after_eq run_b12]; rfl)
      change BinOp.apply .shl .W64 (d.regs.get64 .rcx) 4#64 = _
      rw [hcx, shl4, bvNat (by omega : bl.length < 2 ^ 64)]; rfl
    · exact hs.hd (Lw 72, 3) (by native_decide)
    · exact hs.hd (Lw 104, 14) (by native_decide)
    · exact hs.hd (Lw 112, 15) (by native_decide)
    · exact hs.hd (Lw 120, 13) (by native_decide)
    · exact hs.hd (Lw 128, 5) (by native_decide)
    · apply put rfl (by rw [after_eq run_b12]; rfl)
      change BinOp.apply .add .W64 (BinOp.apply .mul .W64 (e'.load 0 24 8) 7912#64) (e'.load 0 144 8) = _
      rw [h16, h136]
      simp only [BinOp.apply, low_W64, ext_W64, TV, formSide, UInt64.toBitVec_ofBitVec, off]
      rw [BitVec.add_comm, show formBufBytes = 7912 from rfl, BitVec.ofNat_mul]
      simp [BitVec.mul_comm]
    · exact hs.hd (Lw 144, 1) (by native_decide)
    · apply put rfl (by rw [after_eq run_b12]; rfl)
      change BinOp.apply .add .W64 8#64 (e'.load 0 80 8) = _
      rw [h72]
      simp [BinOp.apply, low_W64, ext_W64, TV, off, BitVec.add_comm]
    · exact put rfl (by rw [after_eq run_b12]; rfl) rfl
    · exact put rfl (by rw [after_eq run_b12]; rfl) rfl
    · exact put rfl (by rw [after_eq run_b12]; rfl) rfl
    · exact put rfl (by rw [after_eq run_b12]; rfl) rfl
    · exact hs.hd (Rg .r13, 16) (by native_decide)
    · exact hs.hd (Rg .rbp, 17) (by native_decide)
    · exact hs.hd (Rg .rbx, 18) (by native_decide)
    · exact put rfl (by rw [after_eq run_b12]; rfl) (by
        simp only [Sym.eval, localAt, TV, off, UInt64.toBitVec_ofBitVec]
        rfl)
    · exact put rfl (by rw [after_eq run_b12]; rfl) rfl
    · exact put rfl (by rw [after_eq run_b12]; rfl) rfl
    · exact hs.hd (Rg .r11, 8) (by native_decide)
    · exact put (i := 20) (c := .load 1 64 8) rfl (by rw [after_eq run_b12]; rfl)
        (hf''.arg h noWrites_outs (rest := []) (ret := 0) (vs := fun _ ↦ 0) (i := 8) (by native_decide))
  · change FormsAt st'.data.dmem (reg m0 .rsi) Fm
    exact FormsAt.of_same h.forms (fun i hi ↦ hs.same _ fun hc' ↦
      hc'.elim False.elim (forms_not_stack h hi))

end
end NativeRustcVmX64.Bus.AccumulateSide
