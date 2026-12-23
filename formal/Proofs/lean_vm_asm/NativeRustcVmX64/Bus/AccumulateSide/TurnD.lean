module

public import NativeRustcVmX64.Bus.AccumulateSide.TurnC
public import NativeRustcVmX64.Bus.AccumulateSide.Arith
public import Bridge.NativeRustcVmX64.Code.Vm.PaddingWeight.Names
public import NativeRustcVmX64.Arrays.Common

/-! Read the selected padding span and call `padding_weight` on the point prefix. -/
namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide NativeRustcVmX64.Tables.TableTerms
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

abbrev tableSum : Sym := .bin .add .W64 (Lw 8) (Lw 16)
abbrev tablePadOk : SBool := .cmp .eq .W8
  (.bin .and .W8
    (.bin .merge .W8 (.reg .rcx) (.ite (.not (.cmp .ult .W64 tableSum (Lw 16))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 tableSum (.ite (.cmp .ult .W64 tableSum (.lit 205)) (.lit 1) (.lit 0)))) (.lit 0)
abbrev tablePadPtr : Sym := .ite tablePadOk (.lit 8)
  (.bin .add .W64 (.label (itemLabel .padding))
    (.bin .mul .W64 (.bin .add .W64 (Lw 16) (.bin .mul .W64 (Lw 16) (.lit 2))) (.lit 8)))
abbrev tablePadLen : Sym := .ite tablePadOk (.lit 0) (Lw 8)

private theorem pad_ok_false [Labels] {e : Env} {a n : Nat} (hb : a+n < 205)
    (ha : (Lw 16).eval e = BitVec.ofNat 64 a) (hn : (Lw 8).eval e = BitVec.ofNat 64 n) :
    tablePadOk.eval e = false := by
  have hs : tableSum.eval e = BitVec.ofNat 64 (a+n) := by
    change BinOp.apply .add .W64 ((Lw 8).eval e) ((Lw 16).eval e) = _
    rw [table_add64, ha, hn, ← BitVec.ofNat_add, Nat.add_comm]
  have hge : CmpOp.apply .ult .W64 (tableSum.eval e) ((Lw 16).eval e) = false := by
    rw [hs, ha]; simp only [CmpOp.apply,low_W64,BitVec.ult,table_u64 (by omega : a+n < 2^64),
      table_u64 (by omega : a < 2^64), decide_eq_false_iff_not]
    omega
  have hlt : CmpOp.apply .ult .W64 (tableSum.eval e) 205#64 = true := by
    rw [hs]; change (BitVec.ofNat 64 (a+n)).ult 205#64 = true
    simp only [BitVec.ult, table_u64 (by omega : a+n < 2^64), decide_eq_true_eq]
    exact hb
  change CmpOp.apply .eq .W8
    (BinOp.apply .and .W8
      (BinOp.apply .merge .W8 (e.regs .rcx)
        (if !CmpOp.apply .ult .W64 (tableSum.eval e) ((Lw 16).eval e) then 1#64 else 0#64))
      (BinOp.apply .merge .W8 (tableSum.eval e)
        (if CmpOp.apply .ult .W64 (tableSum.eval e) 205#64 then 1#64 else 0#64))) 0#64 = false
  rw [hge, hlt]
  simp only [Bool.not_false, ↓reduceIte, CmpOp.apply, BinOp.apply]
  rw [Arrays.low8_replaceLow, Arrays.low8_replaceLow]
  native_decide

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

/-- **`b19`**: preserve the padding span and compute the weight. -/
theorem turnD (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hpw : Spec (Labels.label NativeRustcVmX64.Vm.PaddingWeight.entryLabel) PaddingWeightPre PaddingWeightPost)
    {j : Nat} (hj : j < bl.length) {m : MachineData}
    (hs : St m0 (outs m0) (TV h j) DAdded 8 m)
    (hx : NativeRustcVm.EWAt m.dmem (localAt m0 208) (tsel SL (ptA m0) j))
    (hfb : FB m0 m.dmem (fmA L rows bl m0 j))
    (hG : FormsAt m.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 (j+1)).1) {R : MachineState → Prop}
    (cont : ∀ m', St m0 (outs m0) (TV h j) DPadded 8 m' →
      NativeRustcVm.EWAt m'.dmem (localAt m0 208) (tsel SL (ptA m0) j) →
      NativeRustcVm.EWAt m'.dmem (localAt m0 24) (pwA L rows bl m0 j) →
      FB m0 m'.dmem (fmA L rows bl m0 j) →
      FormsAt m'.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 (j+1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b20Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b19Offset)⟩ := by
  let o := (bkA L rows bl j).owner
  let log := (bkA L rows bl j).logRows
  let row := (bkA L rows bl j).rows
  have ho : o < 6 := (table_owner h hj).2
  have hnT : nTables = 6 := by native_decide
  have hbx : bkA L rows bl j = blockW L.tableLogHeights rows bl[j] := BA_getD L rows bl hj
  have hl : o < L.tableLogHeights.size := by rw [h.lay.heights_size,hnT]; exact ho
  have hloge : log = L.tableLogHeights[o] := by
    change (bkA L rows bl j).logRows = _
    conv => lhs; rw [hbx]
    rw [show (blockW L.tableLogHeights rows bl[j]).logRows =
      L.tableLogHeights.getD bl[j].owner 0 from rfl, ← (table_owner h hj).1]
    change L.tableLogHeights.getD o 0 = _
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hl, Option.getD_some]
  let rest := [(rspOf m0 + 8#64,80),(stackArg m0 0,128)]
  let ret := (Host.addrOf (k+b19Offset+b19.length)).toBitVec
  let e := envRo m0 m rest ret
  have hly : In m0 (stackArg m0 0) 128 := by
    have hl := In.sub h.layIn (o := 0) (k := 128) (by native_decide) (by native_decide)
    simpa only [off_zero] using hl
  have hwf : e.WFRo := wfRo h hs.fr.kept fun p hp ↦ by
    simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact h.argsIn.1
    · exact hly.1
  have eo : e.regs .r14 = BitVec.ofNat 64 o := hs.hd.reg (r := .r14) (i := 27) (by native_decide)
  have e0 : e.load 1 0 8 = stackArg m0 0 := St.arg h hs (fun _ q ↦ q) (i := 0) (by native_decide)
  have ep : e.load 1 56 8 = stackArg m0 7 := St.arg h hs (fun _ q ↦ q) (i := 7) (by native_decide)
  have en : e.load 1 64 8 = stackArg m0 8 := St.arg h hs (fun _ q ↦ q) (i := 8) (by native_decide)
  have hm : Match e padS m := hs.mt ⟨rfl,rfl,rfl,trivial⟩ trivial
    ⟨by change (e.regs .r14).toNat < 6; rw [eo,table_u64 (by omega)]; exact ho,trivial⟩
    (allOf_append argAliases_ok ⟨by change e.load 1 0 8 = stackArg m0 0 + 0#64; simpa only [BitVec.add_zero] using e0,trivial⟩)
  let ix := Sym.bin .mul .W64 (.reg .r14) (.lit 8)
  have hix : (ix.eval e).toNat = 8*o := by
    change (BinOp.apply .mul .W64 (e.regs .r14) 8#64).toNat = _
    rw [table_mul64, eo, ← BitVec.ofNat_mul, table_u64 (by omega), Nat.mul_comm]
  have hlog : (Sym.loadx 2 32 ix 8).eval e = BitVec.ofNat 64 log := by
    change e.load 2 (32+(ix.eval e).toNat) 8 = _
    rw [hix]
    rw [hloge]
    have hword := NativeRustcVm.WordsAt.getElem h.lay.heights (i := o)
      (by simp only [List.length_map,Array.length_toList]; exact hl)
    simp only [List.getElem_map,Array.getElem_toList, off_off] at hword
    exact load_ofMachine (r := 2) (vs := fun _ ↦ 0) (ret := ret) rfl
      (hs.word h (fun _ q ↦ q) hly (by omega) hword)
  have hrow : (Sym.loadx 2 80 ix 8).eval e = BitVec.ofNat 64 row := by
    change e.load 2 (80+(ix.eval e).toNat) 8 = _
    rw [hix]
    have hl : o < rows.size := by rw [h.rows_size,hnT]; exact ho
    have hword := NativeRustcVm.WordsAt.getElem h.rowsW (i := o)
      (by simp only [List.length_map,Array.length_toList]; exact hl)
    simp only [List.getElem_map,Array.getElem_toList,off_off] at hword
    have he : row = rows[o] := by
      change (bkA L rows bl j).rows = _
      conv => lhs; rw [hbx]
      rw [show (blockW L.tableLogHeights rows bl[j]).rows = rows.getD bl[j].owner 0 from rfl,
        ← (table_owner h hj).1]
      change rows.getD o 0 = _
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hl, Option.getD_some]
    rw [he]
    exact load_ofMachine (r := 2) (vs := fun _ ↦ 0) (ret := ret) rfl
      (hs.word h (fun _ q ↦ q) hly (by omega) hword)
  let start := (twA (4*o+2)).toNat
  let len := (twA (4*o+3)).toNat
  have hbound : start+len < 205 := (padding_read ho).1
  have ha : (Lw 16).eval e = BitVec.ofNat 64 start := by
    change e.load 0 24 8 = _
    refine (table_load hs.hd (o := 16) (i := 31) (by native_decide)).trans ?_
    exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm
  have hb : (Lw 8).eval e = BitVec.ofNat 64 len := by
    change e.load 0 16 8 = _
    refine (table_load hs.hd (o := 8) (i := 32) (by native_decide)).trans ?_
    exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm
  have hf := pad_ok_false hbound ha hb
  have hlPtr : tablePadPtr.eval e = (TV h j 33).toBitVec := by
    change (if tablePadOk.eval e then 8#64 else _) = _
    rw [hf]
    change BinOp.apply .add .W64 (rodataAddr .padding)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 ((Lw 16).eval e)
        (BinOp.apply .mul .W64 ((Lw 16).eval e) 2#64)) 8#64) = _
    rw [table_add64, table_mul64, table_add64, table_mul64, mul24, ha, table_u64 (by omega)]
    rfl
  have hlLen : tablePadLen.eval e = (TV h j 32).toBitVec := by
    change (if tablePadOk.eval e then 0#64 else (Lw 8).eval e) = _
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact hb.trans ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _))
  let D := DTableCore ++ DTablePad ++ DTableOnes ++ [(Lw 64,9),(Rg .r12,8),(Rg .r15,29)]
  refine St.run h (rest := rest) (sz := [296,80,128]) (ret := ret) (vs := fun _ ↦ 0) (o' := 0) rfl
    (infix_of b19_in_code (by simp [b19]) hp) run_b19 (fun _ _ ↦ rfl) hs.fr hs.same
    (hs.hd.reg0 (by native_decide) rfl) (by native_decide) hwf hm (by native_decide) (by native_decide)
    (D' := D) (by native_decide) (by native_decide) fun st hm' hpc hs' hc ↦ ?_
  have hwp : tval [(fb m0,F+8)] st.data (Lw 16) = TV h j 33 := by
    rw [hc _ tablePadPtr rfl (by native_decide), hlPtr, UInt64.ofBitVec_toBitVec]
  have hwn : tval [(fb m0,F+8)] st.data (Lw 8) = TV h j 32 := by
    rw [hc _ tablePadLen rfl (by native_decide), hlLen, UInt64.ofBitVec_toBitVec]
  have hr14 : st.data.regs.get64 .r14 = (TV h j 20).toBitVec := (hm'.regs .r14 _ rfl).trans en
  have hsc : St m0 (outs m0) (TV h j) DPadded 0 st.data := St.sub
    ⟨hs'.fr, hs'.same, holds_cons hwp (holds_cons hwn (table_holds_reg hr14 hs'.hd))⟩ (by native_decide)
  have edi : reg st.data .rdi = localAt m0 24 := hm'.regs .rdi _ rfl
  have esi : reg st.data .rsi = stackArg m0 7 := (hm'.regs .rsi _ rfl).trans ep
  have ecx : reg st.data .rcx = BitVec.ofNat 64 row := (hm'.regs .rcx _ rfl).trans hrow
  have hlog64 : log < 2^64 := by
    rw [hloge]
    have := h.lay.heights_le L.tableLogHeights[o] (Array.getElem_mem hl)
    omega
  have edx : (reg st.data .rdx).toNat = min log (stackArg m0 8).toNat := by
    change (st.data.regs.get64 .rdx).toNat = _
    rw [hm'.regs .rdx _ rfl]
    change (if !CmpOp.apply .ult .W64 ((Sym.loadx 2 32 ix 8).eval e) (e.load 1 64 8)
      then e.load 1 64 8 else (Sym.loadx 2 32 ix 8).eval e).toNat = _
    rw [hlog,en]
    simp only [CmpOp.apply,low_W64,BitVec.ult,table_u64 hlog64,Bool.not_eq_true',decide_eq_false_iff_not]
    split <;> rename_i hh
    · exact (Nat.min_eq_right (by omega)).symm
    · rw [table_u64 hlog64, Nat.min_eq_left (by omega)]
  have hpre : PaddingWeightPre st.data := by
    refine ⟨hsc.stackOk h le_pw, by rw [edx]; have := h.pn; omega, ?_, ?_, ?_⟩
    · rw [esi]; exact hsc.inOk h le_pw (table_in_prefix h.pt.1 (by rw [edx]; omega))
    · unfold EWResultOk; rw [edi]
      have ha := local_arg h hsc le_pw (o := 24) (by native_decide)
      exact ⟨⟨ha.1,ha.2.1⟩,ha.2.2⟩
    · unfold EWResultApart; rw [edi,esi,edx]
      have ha := h.slotSliceApart h.pt.1 (j := 32) (by native_decide)
      change Apart (off (fb m0) 32) 24 _ _
      exact ha.imp id (fun hn ↦ by omega)
  have hkeep := NativeRustcVm.SameOutside.mono (table_block_same h hm' hwf rfl (by native_decide))
    (fun _ q ↦ Or.inl (b := False) q)
  have hx' : NativeRustcVm.EWAt st.data.dmem (localAt m0 208) (tsel SL (ptA m0) j) :=
    table_block_keep h hm' hwf rfl (o := 216) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hx
  refine table_call_local h hsc le_pw (o := 24) (by native_decide) (by native_decide) hpw hpc hpre
    (fun d q ↦ ⟨edi ▸ q.2.1,q.2.2⟩) fun d hd hq hsame ↦ ?_
  have hsp : rspOf st.data = fb m0 := by rw [hsc.fr.sp,off_zero]
  have hs' := table_call_same h hsp le_pw (by native_decide) hsame
  have hsd : NativeRustcVm.EWAt d.dmem (localAt m0 208) (tsel SL (ptA m0) j) :=
    keep_local h hsp le_pw (by native_decide) (o := 216) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (Or.inr (by native_decide)) (fun _ q ↦ q.elim) hsame hx'
  have hwd := hq.1
  change NativeRustcVm.EWAt d.dmem (reg st.data .rdi)
    (paddingWeight (slice st.data (reg st.data .rsi) (reg st.data .rdx)) (reg st.data .rcx).toNat) at hwd
  have hsz : ((ptA m0).extract 0 log).size < 64 := by
    rw [Array.size_extract, slice_size]; have := h.pn; omega
  rw [edi,esi,ecx, slice_low edx, hsc.pt h (fun _ q ↦ q), BitVec.toNat_ofNat,
    paddingWeight_mod64 _ _ hsz] at hwd
  exact cont d hd hsd hwd
    (scratch_kept h hs' (fun _ _ q ↦ q) (scratch_kept h hkeep (fun _ _ q ↦ q) hfb))
    (forms_kept h hs' (fun _ _ q ↦ q) (forms_kept h hkeep (fun _ _ q ↦ q) hG))

end
end NativeRustcVmX64.Bus.AccumulateSide
