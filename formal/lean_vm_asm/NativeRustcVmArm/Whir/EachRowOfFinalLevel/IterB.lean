module

public import NativeRustcVmArm.Code.Vm.FoldRow.Names
public import NativeRustcVmArm.Code.Vm.SubspaceAtTable.Names
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Mid

/-!
# `each_row` with `final_level`'s closure: folding a row, its `What`s

At `b9` the leaf's `n` lanes are at 1048 (`n` in X0): `b9` calls `fold_row` on them with the
query and the rounds, `b10` keeps the folded value in X25, X29 and calls `subspace_at_table` on
the table at 40 and the query, the `What`s at 2072 (`iterB`).
-/

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.EachRowOfFinalLevel
open NativeRustcVmArm.Ring (Fr base)
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

/-- An input of the entry, in a body, for a callee using `N'` bytes of stack. -/
theorem whirIn_input (hpre : EachRowFinalPre a q rows m0) {m : MachineData} (hfr : FR m0 m)
    {a : BitVec 64} {n N' : Nat} (h : WhirIn m0 a n eachRowFinalStack)
    (hle : 2448 + N' ≤ eachRowFinalStack) : WhirIn m a n N' :=
  ⟨⟨fun i hi ↦ hfr.kept _ (h.1.1 i hi), h.1.2⟩, hfr.apart hpre.1.1.2.1 h.2 hle⟩

/-- The rounds read depend on their bytes only. -/
theorem roundsOf_congr {d d' : Mem 64} {a : BitVec 64} {n : Nat}
    (h : ∀ i < 32 * n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    roundsOf d' a n = roundsOf d a n := by
  unfold roundsOf
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [NativeRustcVm.ewOf_congr (d := d) fun k hk ↦ by
      rw [NativeRustcVm.addr_add_add]; exact h _ (by omega),
    NativeRustcVm.ewOf_congr (d := d) (a := a + BitVec.ofNat 64 (32 * i + 16)) fun k hk ↦ by
      rw [NativeRustcVm.addr_add_add]; exact h _ (by omega)]

variable [Host] {k : Nat}

/-- **From `b9` to `b11`.** -/
theorem iterB (hp : Placed code k) (hfold : Spec (label NativeRustcVmArm.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    (hsat : Spec (label NativeRustcVmArm.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre SubspaceAtTablePost)
    (hpre : EachRowFinalPre a q rows m0) {m : MachineData} (h : Mid rows m0 j m)
    {lanes : Array EW} (hls : lanes.size ≤ 64) (hx0 : m.regs.X0 = lanes.size.toUInt64)
    (hlanes : EWsAt m.dmem (fb m0 + BitVec.ofNat 64 1048) lanes.toList) {R : MachineState → Prop}
    (cont : ∀ m', Mid rows m0 j m' →
      (⟨m'.regs.getXReg .X25, m'.regs.getXReg .X29⟩ : EW) =
        foldRow lanes ((qsOf m0)[j]'h.hj) (eachRowArgs m0).2 →
      BufWordsAt m'.dmem (fb m0 + BitVec.ofNat 64 2072) rootCap
        (subspaceAtTable (tableOf m0) ((qsOf m0)[j]'h.hj)).toList →
      Eventually (step1 Host.exe) R
        ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b11Offset)⟩) :
    Eventually (step1 Host.exe) R
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b9Offset)⟩ := by
  have hl := lay hpre
  have hstk := hpre.1.1
  have hS : 3680 ≤ m0.regs.SP.toNat := hstk.2.1
  have hrdin := pre_r5 hpre
  obtain ⟨hwf, hm⟩ := frame_env hpre h.fr
  have hk9 : b9.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b9Offset) :=
    b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk9 run_b9 hwf hm fun st9 hm9 hpc9 ↦ ?_
  have hd9 : st9.data.dmem = m.dmem := hm9.dmem_eq hwf rfl
  have hmid9 : Mid rows m0 j st9.data :=
    h.block hm hm9 hwf rfl rfl (by decide)
  have e9x0 : st9.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 1048 :=
    (hm9.regs .X0 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 1048)
  have e9x1 : st9.data.regs.X1 = lanes.size.toUInt64 := ((rv hm9 (r := .X1) rfl).trans rfl).trans hx0
  have e9x2 : st9.data.regs.X2 = (qsOf m0)[j]'h.hj :=
    ((rv hm9 (r := .X2) rfl).trans rfl).trans h.x28
  have e9x3 : st9.data.regs.X3 = m0.regs.X5 := ((rv hm9 (r := .X3) rfl).trans rfl).trans h.x21
  have e9x4 : st9.data.regs.X4 = m0.regs.X6 := ((rv hm9 (r := .X4) rfl).trans rfl).trans h.x20
  -- `fold_row`
  have hrd : WhirIn st9.data m0.regs.X5.toBitVec (roundBytes * m0.regs.X6.toNat) foldRowStack :=
    whirIn_input hpre hmid9.fr hrdin (by decide)
  have hP9 : FoldRowPre st9.data := by
    unfold FoldRowPre
    rw [e9x0, e9x3, e9x4]
    refine ⟨hmid9.fr.stackOk hstk (by decide) (by decide),
      whirIn_frame hpre hmid9.fr (by decide) (by decide) (by decide), hrd, ?_, pre_nr hpre,
      by rw [e9x1, natCast_toUInt64_toNat (by omega)]; exact hls⟩
    have := Ring.apart_frame (F := 2448) hstk.2.1 (by decide) hrdin.2
    unfold Apart at this ⊢
    rw [hl.frame_toNat (by decide)]
    rw [hl.base_F] at this
    have hlb : lanesBytes = 1024 := rfl
    omega
  refine call_then hpc9 hfold hP9 fun ⟨d10, pc10⟩ hpc10 ⟨hval, hch, hsv⟩ ↦ ?_
  simp only at hpc10
  subst hpc10
  rw [e9x0] at hch
  have hs10 : SameOutside st9.data.dmem d10.dmem (HitF m0) :=
    EachRow.hit_of_call hl hmid9.fr.sp (N' := foldRowStack) (o := 1048) (n := 1024) (by decide)
      (by decide) (by decide) hch
  have hmid10 := hmid9.call hpre hs10 hsv
  have hfoldv : (⟨d10.regs.X0, d10.regs.X1⟩ : EW) =
      foldRow lanes ((qsOf m0)[j]'h.hj) (eachRowArgs m0).2 := by
    refine hval.trans ?_
    rw [e9x0, e9x1, e9x2, e9x3, e9x4]
    have hn : lanes.size.toUInt64.toNat = lanes.toList.length := by
      rw [natCast_toUInt64_toNat (by omega), Array.length_toList]
    rw [hn]
    unfold ewSlice
    rw [hd9, NativeRustcVm.ewsOf_of_ewsAt hlanes, Array.toArray_toList,
      roundsOf_congr (input_same' hpre h.fr hrdin)]
    rfl
  -- `b10`, `subspace_at_table`
  obtain ⟨hwf10, hm10⟩ := frame_env hpre hmid10.fr
  have hk10 : b10.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b10Offset) := b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk10 run_b10 hwf10 hm10 fun st11 hm11 hpc11 ↦ ?_
  have hmid11 : Mid rows m0 j st11.data := hmid10.block hm10 hm11 hwf10 rfl rfl (by decide)
  have hd11 : st11.data.dmem = d10.dmem := hm11.dmem_eq hwf10 rfl
  let env10 := Env.ofMachine d10 [(fb m0, 2448)]
  have hlow := hmid10.low
  have hl16 : env10.load 0 16 8 = (fb m0 + BitVec.ofNat 64 40) := Ring.load_word hlow.w16
  have hts : (tableOf m0).size ≤ 31 := by
    have := hlow.tab.1
    rw [Array.length_toList] at this
    exact this
  have e11x0 : st11.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 2072 :=
    (hm11.regs .X0 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 2072)
  have e11x1 : st11.data.regs.X1.toBitVec = fb m0 + BitVec.ofNat 64 40 :=
    (hm11.regs .X1 _ rfl).trans hl16
  have e11x2 : st11.data.regs.X2 = (tableOf m0).size.toUInt64 :=
    ((rv hm11 (r := .X2) rfl).trans rfl).trans hmid10.x27
  have e11x3 : st11.data.regs.X3 = (qsOf m0)[j]'h.hj :=
    ((rv hm11 (r := .X3) rfl).trans rfl).trans hmid10.x28
  have hts' : (tableOf m0).size.toUInt64.toNat = (tableOf m0).size := natCast_toUInt64_toNat (by omega)
  have hP11 : SubspaceAtTablePre st11.data := by
    unfold SubspaceAtTablePre
    rw [e11x0, e11x1, e11x2, hts']
    refine ⟨hmid11.fr.stackOk hstk (by decide) (by decide), hts,
      whirIn_frame hpre hmid11.fr (by show 40 + 16 * _ ≤ 2448; omega) (by decide) (by decide),
      whirIn_frame hpre hmid11.fr (by decide) (by decide) (by decide), Or.inr ?_⟩
    rw [hl.frame_toNat (by decide), hl.frame_toNat (by decide)]
    omega
  refine call_then hpc11 hsat hP11 fun ⟨d12, pc12⟩ hpc12 ⟨hval12, hch12, hsv12⟩ ↦ ?_
  simp only at hpc12
  subst hpc12
  rw [e11x0] at hch12
  have hs12 : SameOutside st11.data.dmem d12.dmem (HitF m0) :=
    EachRow.hit_of_call hl hmid11.fr.sp (N' := subspaceAtTableStack) (o := 2072) (n := 256)
      (by decide) (by decide) (by decide) hch12
  have hmid12 := hmid11.call hpre hs12 hsv12
  refine cont d12 hmid12 ?_ ?_
  · rw [hsv12.1 .X25 rfl, hsv12.1 .X29 rfl, (rv hm11 (r := .X25) rfl).trans rfl,
      (rv hm11 (r := .X29) rfl).trans rfl]
    exact hfoldv
  · rw [e11x0, e11x1, e11x2, e11x3, hts', hd11] at hval12
    have hp : pairsOf d10.dmem (fb m0 + BitVec.ofNat 64 40) (tableOf m0).size =
        (tableOf m0).toList := by
      have := EachRow.pairsOf_of_pairsAt hlow.tab.2.2
      have e : off (fb m0 + BitVec.ofNat 64 32) 8 = fb m0 + BitVec.ofNat 64 40 :=
        NativeRustcVm.addr_add_add _ _ _
      rw [e, Array.length_toList] at this
      exact this
    rw [hp, Array.toArray_toList] at hval12
    exact hval12

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
