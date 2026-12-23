module

public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Basic
public import Bridge.NativeRustcVmArm.Code.Vm.SubspaceAtTable.Names
public import Bridge.NativeRustcVmArm.Code.Vm.NovelEval.Names

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EachRowOfFinalLevel NativeVm.Model
open NativeRustcVm (Region WordAt BufWordsAt EWAt wordOf)
open NativeRustcVm.Transcript (OptEWAt off off_add off_off off_zero)
open NativeRustcVm.Whir
open EachRow (frameMatch frameEnv frameWf frameMatch_arg frameWf_arg localIn argIn loadEW)

@[expose] public section

abbrev what (mu : Nat) (x : UInt64) := subspaceAtTable (subspaceTable mu) x
abbrev eval (m : MachineData) (mu : Nat) (x : UInt64) := novelEval (coeffs m) (what mu x)

/-- The folded value's three limbs remain live across both residual-polynomial calls. -/
structure Limbs (v : EW) (d : MachineData) : Prop where
  low : d.regs.X28.toBitVec = v.c0.toBitVec
  mid : d.regs.X21.toBitVec = v.c1.toBitVec
  high : d.regs.X23.toBitVec = v.c2.toBitVec

end

public section

variable [Host] {k : Nat} {m d : MachineData} {a : Region} {q : BitVec 64}
variable {rows : RowsW} {mu j : Nat} {query : UInt64} {v : EW} {Q : MachineState → Prop}

omit [Host] in
private theorem Limbs.move {d' : MachineData} (h : Limbs v d)
    (hr : ∀ x, calleeSaved x = true → d'.regs.getXReg x = d.regs.getXReg x) : Limbs v d' :=
  ⟨(congrArg UInt64.toBitVec (hr .X28 rfl)).trans h.low,
    (congrArg UInt64.toBitVec (hr .X21 rfl)).trans h.mid,
    (congrArg UInt64.toBitVec (hr .X23 rfl)).trans h.high⟩

omit [Host] in
private theorem tableRead (pre : EachRowFinalPre a q rows mu m) (h : Fr m d) :
    (pairsOf d.dmem (off (tabPtr m) 8) (subspaceTable mu).size).toArray = subspaceTable mu := by
  have htab := pre.2.2.1
  have hin := pre.2.2.2.1
  have hn : (subspaceTable mu).size ≤ 31 := by simpa only [Array.length_toList, rootCap] using htab.1
  have he : pairsOf d.dmem (off (tabPtr m) 8) (subspaceTable mu).size =
      pairsOf m.dmem (off (tabPtr m) 8) (subspaceTable mu).size := by
    unfold pairsOf
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hl (o : Nat) (ho : o + 8 ≤ 504) : wordOf d.dmem (off (tabPtr m) o) = wordOf m.dmem (off (tabPtr m) o) :=
      NativeRustcVm.wordOf_congr fun t ht ↦ by
        rw [off_add]; exact argEq h pre hin _ (by change o + t < 504; omega)
    simp only [off_off]
    rw [hl _ (by omega), hl _ (by omega)]
  rw [he]
  have he' := pairsOf_of_pairsAt htab.2.2
  rw [Array.length_toList] at he'
  rw [he', Array.toArray_toList]

private theorem novel (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m)
    (hnov : Spec (label NativeRustcVmArm.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost)
    (h : Live m j query d) (hv : Limbs v d) (hw : BufWordsAt d.dmem (loc m 2112) rootCap (what mu query).toList)
    (cont : ∀ d', Live m j query d' → Limbs v d' → OptEWAt d'.dmem (loc m 2368) (some (eval m mu query)) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b8Offset)⟩ := by
  let E := frameEnv m d frameBytes
  have hwf := frameWf h.fr pre.1.1 stackFrame
  have hm := frameMatch h.fr pre.1.1 stackFrame rfl
  refine exec_then (b8_in_code.trans hp.1 (by native_decide)) run_b8 hwf hm fun s hm' pc ↦ ?_
  have hh := h.block hm hm' hwf rfl (by native_decide) rfl
  have hvs : Limbs v s.data := ⟨(hm'.regs .X28 (.reg .X28) rfl).trans hv.low,
    (hm'.regs .X21 (.reg .X21) rfl).trans hv.mid, (hm'.regs .X23 (.reg .X23) rfl).trans hv.high⟩
  have nwhat : (what mu query).size ≤ 31 := by simpa only [Array.length_toList, rootCap] using hw.1
  have len : E.load 0 2112 8 = (what mu query).size.toUInt64.toBitVec := by
    apply load_word
    change WordAt d.dmem (loc m 2112) (what mu query).size.toUInt64
    simpa only [Array.length_toList] using hw.2.1
  have small : (E.load 0 2112 8).ult 32#64 = true := by
    rw [len, ult_ofNat (by native_decide)]
    simp only [Nat.toUInt64, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [show (what mu query).size < 32 by omega]
  have e0 : s.data.regs.X0.toBitVec = loc m 2368 := hm'.regs .X0 (.ptr 0 2368) rfl
  have e1 : s.data.regs.X1 = eachRowEnv m 1 := UInt64.toBitVec_inj.mp ((hm'.regs .X1 (.reg .X26) rfl).trans h.coeff)
  have e2 : s.data.regs.X2 = coeffLen m := (UInt64.toBitVec_inj.mp (hm'.regs .X2 (.reg .X25) rfl)).trans h.len
  have a3 := hm'.regs .X3 _ rfl
  have a4 := hm'.regs .X4 _ rfl
  sym_simp at a3 a4
  rw [small, ite_eq_left rfl] at a3 a4
  have e3 : s.data.regs.X3.toBitVec = loc m 2120 := a3.trans h.what
  have e4 : s.data.regs.X4.toNat = (what mu query).size := by
    rw [len] at a4
    rw [show s.data.regs.X4 = (what mu query).size.toUInt64 from UInt64.toBitVec_inj.mp a4]
    exact natCast_toUInt64_toNat (by omega)
  have hs : NovelEvalPre s.data := by
    rw [NovelEvalPre, e0, e1, e2, e3, e4]
    exact ⟨hh.fr.stackOk pre.1.1 rfl stackNovel, hh.fr.sliceOk pre.1.1 stackNovel pre.2.2.2.2.2,
      localIn hh.fr pre.1.1 (by omega : 2120 + 8 * (what mu query).size ≤ 2496) stackNovel rfl,
      localIn hh.fr pre.1.1 (by decide : 2368 + 32 ≤ 2496) stackNovel rfl⟩
  refine call_then pc hnov hs fun t tp hpost ↦ ?_
  obtain ⟨hw', hc, hsave⟩ := hpost
  have hc' : ChangesIn s.data t.data novelEvalStack [⟨loc m 2368, 32⟩] := by simpa only [e0] using hc
  have ht := hh.call pre stackNovel hc' (scratchRegion pre (by native_decide) (by native_decide)) hsave
  have hd : s.data.dmem = d.dmem := hm'.dmem_eq hwf rfl
  have hwEq : wordSlice s.data (loc m 2120) (what mu query).size = what mu query := by
    unfold wordSlice
    have he := NativeRustcVm.wordsOf_of_wordsAt hw.2.2
    rw [Array.length_toList] at he
    rw [show loc m 2112 + 8#64 = loc m 2120 from off_add _ 2112 8] at he
    rw [hd, he, Array.toArray_toList]
  have he : OptEWAt t.data.dmem (loc m 2368) (some (eval m mu query)) := by
    simpa only [e0, e1, e2, e3, e4, ite_eq_left pre.2.2.2.2.1, coeffsEq hh.fr pre, hwEq] using hw'
  exact atPC tp (cont _ ht (hvs.move hsave.1) he)

/-- Compute the `What` values from the supplied table, then evaluate the terminal polynomial. -/
theorem residualStep (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m)
    (hsat : Spec (label NativeRustcVmArm.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre SubspaceAtTablePost)
    (hnov : Spec (label NativeRustcVmArm.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost)
    (h : Live m j query d) (hv : EWAt d.dmem (loc m 2088) v)
    (cont : ∀ d', Live m j query d' → Limbs v d' → OptEWAt d'.dmem (loc m 2368) (some (eval m mu query)) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b7Offset)⟩ := by
  let E := frameEnv m d frameBytes [(tabPtr m, 504)]
  have ht := pre.2.2.1
  have hin : WhirIn m (tabPtr m) 504 N := pre.2.2.2.1
  have hwf : E.WF := frameWf_arg h.fr pre.1.1 stackFrame hin
  have hm : Match E tableS d := frameMatch_arg h.fr pre.1.1 stackFrame rfl (by
    change d.regs.X27.toBitVec = tabPtr m + 0#64; rw [BitVec.add_zero]; exact h.tab)
  refine exec_then (b7_in_code.trans hp.1 (by native_decide)) run_b7 hwf hm fun s hm' pc ↦ ?_
  have hh := h.block hm hm' hwf rfl (by native_decide) rfl
  have ntable : (subspaceTable mu).size ≤ 31 := by simpa only [Array.length_toList, rootCap] using ht.1
  have len : E.load 1 0 8 = (subspaceTable mu).size.toUInt64.toBitVec := by
    rw [load8_eq, show E.base 1 = tabPtr m from rfl, BitVec.add_zero]
    change (wordOf d.dmem (tabPtr m)).toBitVec = _
    rw [NativeRustcVm.wordOf_congr (fun i hi ↦ argEq h.fr pre hin i (by omega)),
      NativeRustcVm.wordOf_of_wordAt ht.2.1, Array.length_toList]
  have small : (E.load 1 0 8).ult 32#64 = true := by
    rw [len, ult_ofNat (by native_decide)]
    simp only [Nat.toUInt64, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [show (subspaceTable mu).size < 32 by omega]
  have e0 : s.data.regs.X0.toBitVec = loc m 2112 := hm'.regs .X0 (.ptr 0 2112) rfl
  have e3 : s.data.regs.X3 = query := (UInt64.toBitVec_inj.mp (hm'.regs .X3 (.reg .X24) rfl)).trans h.queryReg
  have a1 := hm'.regs .X1 _ rfl
  have a2 := hm'.regs .X2 _ rfl
  sym_simp at a1 a2
  rw [small, ite_eq_left rfl] at a1 a2
  have e1 : s.data.regs.X1.toBitVec = off (tabPtr m) 8 := a1
  have e2 : s.data.regs.X2.toNat = (subspaceTable mu).size := by
    rw [len] at a2
    rw [show s.data.regs.X2 = (subspaceTable mu).size.toUInt64 from UInt64.toBitVec_inj.mp a2]
    exact natCast_toUInt64_toNat (by omega)
  have lins : WhirIn m (off (tabPtr m) 8) (16 * (subspaceTable mu).size) N :=
    WhirIn.sub (o := 8) (n := 16 * (subspaceTable mu).size) hin (by omega)
  have hp0 : SubspaceAtTablePre s.data := by
    rw [SubspaceAtTablePre, e0, e1, e2]
    exact ⟨hh.fr.stackOk pre.1.1 rfl stackTable, ntable, argIn hh.fr pre.1.1 lins stackTable,
      localIn hh.fr pre.1.1 (by decide : 2112 + whatBytes ≤ 2496) stackTable rfl,
      apartLoc pre lins (by decide : 2112 + whatBytes ≤ 2496)⟩
  obtain ⟨l0, l1, l2⟩ := loadEW (env := E) (r := 0) (o := 2088) hv
  have hvs : Limbs v s.data := ⟨(hm'.regs .X28 (.load 0 2088 8) rfl).trans l0,
    (hm'.regs .X21 (.load 0 2096 8) rfl).trans l1, (hm'.regs .X23 (.load 0 2104 8) rfl).trans l2⟩
  refine call_then pc hsat hp0 fun t tp hpost ↦ ?_
  obtain ⟨hw, hc, hsave⟩ := hpost
  have hc' : ChangesIn s.data t.data subspaceAtTableStack [⟨loc m 2112, whatBytes⟩] := by simpa only [e0] using hc
  have ht' := hh.call pre stackTable hc' (scratchRegion pre (by native_decide) (by native_decide)) hsave
  have hw' : BufWordsAt t.data.dmem (loc m 2112) rootCap (what mu query).toList := by
    simpa only [e0, e1, e2, e3, tableRead pre hh.fr] using hw
  exact atPC tp (novel hp pre hnov ht' (hvs.move hsave.1) hw' cont)

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
