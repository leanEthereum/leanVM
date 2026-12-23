module

public import NativeRustcVmX64.Bus.AccumulateSide.TPre
public import NativeRustcVmX64.Bus.AccumulateSide.Arith
public import Bridge.NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate.Names

/-! Read the current table placement and evaluate its equality selector into the frame. -/
namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

private abbrev cutT : Sym := .load 2 72 8
private abbrev cmpT : SBool := .cmp .ult .W64 (.reg .r14) cutT
private abbrev lenT : Sym := .ite cmpT (.reg .r8) (.bin .sub .W64 (.reg .r14) cutT)
private abbrev idxT : Sym := .ite (.not (.cmp .ult .W64 cutT (.lit 64))) (.reg .r8)
  (.bin .shr .W64 (.load 2 80 8) cutT)
private abbrev ptrT : Sym := .ite cmpT (.reg .r10) (.bin .add .W64 (.reg .r11)
  (.bin .mul .W64 (.bin .add .W64 cutT (.bin .mul .W64 cutT (.lit 2))) (.lit 8)))

/-- The suffix pointer uses a 24-byte element stride, or the empty-slice sentinel. -/
private theorem evalPtr {e : Env} {n a : BitVec 64} {v : Nat}
    (hn : (Sym.reg .r14).eval e = n) (ha : (Sym.reg .r11).eval e = a)
    (hz : (Sym.reg .r10).eval e = 8#64) (hv : cutT.eval e = BitVec.ofNat 64 v) (hv64 : v < 2 ^ 64) :
    ptrT.eval e = if n.toNat < v then 8#64 else off a (24 * v) := by
  have hcmp : cmpT.eval e = decide (n.toNat < v) := by
    change ((Sym.reg .r14).eval e).ult (cutT.eval e) = _
    rw [hn, hv]
    simp only [BitVec.ult, table_u64 hv64]
  change (if cmpT.eval e then (Sym.reg .r10).eval e else
    (Sym.bin .add .W64 (.reg .r11)
      (.bin .mul .W64 (.bin .add .W64 cutT (.bin .mul .W64 cutT (.lit 2))) (.lit 8))).eval e) = _
  simp only [hcmp, decide_eq_true_eq, hz]
  congr 1
  change BinOp.apply .add .W64 ((Sym.reg .r11).eval e)
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (cutT.eval e)
      (BinOp.apply .mul .W64 (cutT.eval e) 2#64)) 8#64) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, mul24, hv, table_u64 hv64]

/-- **`b13`**: read placement `j`, pass its suffix to `eq_eval_fn`, and save the selector. -/
theorem turnA (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hee : Spec (Labels.label NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {j : Nat} (hj : j < bl.length) {m : MachineData} (ht : TableAt h j m)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (outs m0) (TV h j) DSelector 8 m' →
      NativeRustcVm.EWAt m'.dmem (localAt m0 208) (tsel SL (ptA m0) j) →
      FormsAt m'.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 j).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b14Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b13Offset)⟩ := by
  have hst := ht.st
  have hsz := h.sl_size
  have hcap := h.sl.tables.1
  have hjS : j < SL.tables.size := by omega
  have hpl := tb_place h hjS
  let pl := off (stackArg m0 1) (16 * j)
  have hb : 16 * j + 88 ≤ busLayoutBytes := by
    change 16 * j + 88 ≤ 72 + 16 * maxBlocks
    omega
  have hplIn : In m0 pl 88 := In.sub h.slIn hb (by native_decide)
  let rest := [(rspOf m0 + 8#64, 80), (pl, 88)]
  let ret := (Host.addrOf (k + b13Offset + b13.length)).toBitVec
  let e := envRo m0 m rest ret
  have hwf : e.WFRo := wfRo h hst.fr.kept fun p hp ↦ by
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h.argsIn.1
    · exact hplIn.1
  have hl0 : e.load 1 8 8 = stackArg m0 1 := St.arg h hst (fun _ q ↦ q) (i := 1) (by native_decide)
  have hl72 : e.load 2 72 8 = BitVec.ofNat 64 (tpl SL j).variableCount :=
    St.load h hst (fun _ q ↦ q) h.slIn (r := 2) (j := 16 * j) rfl (o' := 72)
      (by omega) (by rw [show 16*j+72 = 72+16*j by omega]; exact hpl.2.2.1)
  have hl80 : e.load 2 80 8 = BitVec.ofNat 64 (tpl SL j).index :=
    St.load h hst (fun _ q ↦ q) h.slIn (r := 2) (j := 16 * j) rfl (o' := 80)
      hb
      (by rw [show 16 * j + 80 = 72 + 16 * j + 8 by omega, ← off_off]; exact hpl.2.2.2)
  have hr15 := hst.hd.reg (r := .r15) (i := 9) (by native_decide)
  have hm : Match e placeS m :=
    St.mt hst ⟨rfl, rfl, rfl, trivial⟩ trivial trivial (allOf_append argAliases_ok ⟨by
      change BinOp.apply .add .W64 (e.load 1 8 8) (m.regs.get64 .r15) = pl + 0#64
      rw [table_add64, hl0, hr15, BitVec.add_zero]
      rfl, trivial⟩)
  refine St.run h (rest := rest) (sz := [296, 80, 88]) (ret := ret) (vs := fun _ ↦ 0)
    (o' := 0) rfl
    (infix_of b13_in_code (by simp [b13]) hp) run_b13 (fun _ _ ↦ rfl) hst.fr hst.same
    (hst.hd.reg0 (by native_decide) rfl) (by native_decide) hwf hm (by native_decide) (by native_decide)
    (by native_decide) (D' := DSelector) (by native_decide) fun st hm' pc hs _ ↦ ?_
  have h0 : reg st.data .rdi = localAt m0 208 :=
    (hm'.regs .rdi _ rfl).trans (hst.hd.reg (r := .rdi) (i := 16) (by native_decide))
  have hn : (Sym.reg .r14).eval e = stackArg m0 8 := hst.hd.reg (r := .r14) (i := 20) (by native_decide)
  have ha : (Sym.reg .r11).eval e = stackArg m0 7 := hst.hd.reg (r := .r11) (i := 19) (by native_decide)
  have he : (Sym.reg .r10).eval e = 8#64 := hst.hd.reg (r := .r10) (i := 18) (by native_decide)
  have hz : (Sym.reg .r8).eval e = 0#64 := hst.hd.reg (r := .r8) (i := 17) (by native_decide)
  have hslen : (lenT.eval e).toNat = (stackArg m0 8).toNat - (tpl SL j).variableCount := by
    change ((Sym.ite (ult (.reg .r14) cutT) (.reg .r8)
      (.bin .sub .W64 (.reg .r14) cutT)).eval e).toNat = _
    rw [eval_select_count hz, hn, show cutT.eval e = _ from hl72, table_u64 hpl.1]
  have hsidx : (idxT.eval e).toNat = (tpl SL j).index >>> (tpl SL j).variableCount := by
    change ((Sym.ite (ult cutT (.lit 64)).not (.reg .r8)
      (.bin .shr .W64 (.load 2 80 8) cutT)).eval e).toNat = _
    rw [eval_select_shift hz, show cutT.eval e = _ from hl72, show (Sym.load 2 80 8).eval e = _ from hl80,
      table_u64 hpl.1, table_u64 hpl.2.1]
  have hsi : (reg st.data .rsi).toNat = _ := (congrArg BitVec.toNat (hm'.regs .rsi lenT rfl)).trans hslen
  have hdx : (reg st.data .rdx).toNat = _ := (congrArg BitVec.toNat (hm'.regs .rdx idxT rfl)).trans hsidx
  have hcx : reg st.data .rcx = _ := (hm'.regs .rcx ptrT rfl).trans (evalPtr hn ha he hl72 hpl.1)
  have hr8 : (reg st.data .r8).toNat = _ := (congrArg BitVec.toNat (hm'.regs .r8 lenT rfl)).trans hslen
  have hsp : rspOf st.data = fb m0 := by rw [hs.fr.sp, off_zero]
  have hBefore : FormsAt st.data.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 j).1 :=
    forms_kept h (NativeRustcVm.SameOutside.mono
      (table_block_same h hm' hwf rfl (by native_decide)) (fun _ hq ↦ Or.inl (b := False) hq))
      (fun _ _ hq ↦ hq) ht.forms
  have hout : EWResultOk st.data eqEvalFnStack := by
    unfold EWResultOk
    rw [h0]
    have harg := local_arg h hs le_ee (o := 208) (by native_decide)
    exact ⟨⟨harg.1, harg.2.1⟩, harg.2.2⟩
  have hap := h.slotSliceApart h.pt.1 (j := 216) (by native_decide)
  have hg := St.sb8 h hs (Nc := eqEvalFnStack) (by native_decide)
  have h8 : 8 ≤ (reg st.data .rdi).toNat := by
    have hn := h.frame_nw
    change (fb m0).toNat + 296 ≤ 2 ^ 64 at hn
    rw [h0, toNat_off (b := fb m0) (j := 216) (by omega)]
    omega
  have pre := eqAbove_pre (p := tpl SL j) (St.stackOk h hs le_ee) h.pn (St.sliceOk h hs le_ee h.pt.1)
    hg hout h8 (h0 ▸ hap) hsi hcx hr8
  refine table_call_local h hs le_ee (o := 208) (by native_decide) (by native_decide) hee pc pre
    (fun m' hq ↦ ⟨h0 ▸ hq.2.1, hq.2.2⟩) fun m' hs' hq hsame ↦ ?_
  have hv := eqAbove_ret hsi hdx hcx hr8 hq
  rw [h0, St.pt h hs (fun _ q ↦ q)] at hv
  have hG := forms_kept h (table_call_same h hsp le_ee (by native_decide) hsame) (fun _ _ q ↦ q) hBefore
  exact cont m' hs' hv hG

end
end NativeRustcVmX64.Bus.AccumulateSide
