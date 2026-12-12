module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.IterB
public import NativeRustcVmX64.Code.Vm.FoldRow.Names
public import NativeRustcVmX64.Code.Vm.SubspaceAtTable.Names

/-!
# `each_row` with `final_level`'s closure: folding a leaf, its `What`s (x86-64)

At `b11` (`AtB11`): `b11` calls `fold_row` on the lanes with query `j` and the rounds; `b12` keeps
the folded value in RBP, R12 and calls `subspace_at_table` on the table at 1360 and the query, the
`What`s at 1096: at `b13` (`AtB13`, `iter_c`).
-/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

@[expose] public section

/-- **At `b13`**, in iteration `j`: the folded leaf in RBP, R12, the `What`s at 1096. -/
structure AtB13 (rows : RowsW) (m0 : MachineData) (j : Nat) (ws : Array UInt64)
    (m : MachineData) : Prop where
  fr : FR m0 8 m
  low : Low m0 m.dmem
  hj : j < (qsOf m0).size
  ok : ∀ i (h : i < (qsOf m0).size), i < j → okOf rows m0 (qsOf m0)[i] = true
  leaf : rows.leaf ((qsOf m0)[j]'hj) = some ws
  fold : ewArg (reg m .rbp) (reg m .r12) =
    foldRow (lanesJ m0 ws) ((qsOf m0)[j]'hj) (eachRowArgs m0).2
  what : BufWordsAt m.dmem (fb m0 + BitVec.ofNat 64 1096) rootCap
    (subspaceAtTable (tableOf m0) ((qsOf m0)[j]'hj)).toList
  r15 : reg m .r15 = reg m0 .rsi + BitVec.ofNat 64 (8 * (j + 1))
  r13 : reg m .r13 = BitVec.ofNat 64 (tableOf m0).size
  rbx : reg m .rbx = fb m0 + BitVec.ofNat 64 1856

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

/-- The rounds read depend on their bytes only. -/
theorem roundsOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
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

theorem ewArg_ewRet (m : MachineData) : ewArg (reg m .rax) (reg m .rdx) = ewRet m := rfl

variable [Host] {k : Nat}

/-- **Folding a leaf and its `What`s**: from `b11` to `b13`. -/
theorem iter_c (hp : Placed code k)
    (hfold : Spec (label NativeRustcVmX64.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    (hsat : Spec (label NativeRustcVmX64.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre
      SubspaceAtTablePost)
    (hpre : EachRowFinalPre a q rows m0) {ws : Array UInt64} {m : MachineData}
    (h : AtB11 rows m0 j ws m)
    (cont : ∀ m', AtB13 rows m0 j ws m' →
      Eventually (step1 Host.exe) (Done rows m0) ⟨m', Host.addrOf (k + b13Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨m, Host.addrOf (k + b11Offset)⟩ := by
  have hl := lay hpre
  have hsp := hl.sp
  have htop := hl.ok.2.1
  have hstk : eachRowFinalStack = 3568 := rfl
  have hrdin := pre_r9 hpre
  have hjq := h.hj
  -- `b11`: `fold_row`
  obtain ⟨hwf, hm⟩ := frame_env hpre h.fr (Host.addrOf (k + b11Offset + b11.length)).toBitVec
  have hk11 : b11.IsInfixAt Host.prog (k + b11Offset) :=
    b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk11 run_b11 hwf (fun _ _ ↦ rfl) hm fun st1 hm1 hpc1 ↦ ?_
  have hs1 : SameOutside m.dmem st1.data.dmem (EachRow.Hit m0 2416 eachRowFinalStack 72 72) :=
    EachRow.hit_of_block hl le_rfl (by decide) hm1 hwf (by decide)
  have hfr1 : FR m0 0 st1.data :=
    h.fr.step hl le_rfl (by decide) ((rv hm1 (v := .ptr 0 0) rfl).trans (EachRow.eval_ptr0 0))
      (hm1.kept hwf) hs1 (by decide)
  have hlanes1 : EWsAt st1.data.dmem (fb m0 + BitVec.ofNat 64 72) (lanesJ m0 ws).toList :=
    EachRow.keep_frame hl le_rfl (by decide) hs1 (by decide)
      (.inr ⟨le_rfl, by rw [NativeRustcVm.length_ewsBytes]; have := h.lsize; simp; omega⟩)
      h.lanes
  have e1rdi : reg st1.data .rdi = fb m0 + BitVec.ofNat 64 72 :=
    (rv hm1 (v := .reg .r12) rfl).trans h.r12
  have e1rsi : (reg st1.data .rsi).toNat = (lanesJ m0 ws).size :=
    (congrArg BitVec.toNat (rv hm1 (v := .reg .rax) rfl)).trans h.rax
  have e1rdx : reg st1.data .rdx = ((qsOf m0)[j]'hjq).toBitVec :=
    (rv hm1 (v := .reg .r14) rfl).trans h.r14
  have e1rcx : reg st1.data .rcx = reg m0 .r9 :=
    (rv hm1 (v := .load 0 32 8) rfl).trans (NativeRustcVmX64.Arrays.load_word h.low.w32)
  have e1r8 : reg st1.data .r8 = stackArg m0 0 :=
    (rv hm1 (v := .load 0 2424 8) rfl).trans (argW hpre h.fr 0 (by decide))
  have e1 : ∀ r, (after b11 frameS).reg r = some (.reg r) → reg st1.data r = reg m r :=
    fun r hr ↦ rv hm1 (by rw [← after_eq run_b11]; exact hr)
  have hrd := hfr1.whirIn_input hl hrdin (N' := foldRowStack) (by decide)
  have a72 := hl.addr (o := 72) (by decide)
  have hP1 : FoldRowPre st1.data := by
    unfold FoldRowPre
    rw [e1rdi, e1rcx, e1r8, e1rsi]
    refine ⟨hfr1.stackOk hl (by decide), hfr1.whirIn_frame hl (by decide) (by decide) (by decide),
      hrd, ?_, pre_nr hpre, h.lsize⟩
    have := hrdin.2
    unfold OffStack Apart at this
    unfold Apart
    rw [hl.baseN] at this
    rw [a72]
    have : lanesBytes = 1024 := rfl
    omega
  refine call_then hpc1 hfold hP1 fun st2 hpc2 hrsp2 hq2 ↦ ?_
  obtain ⟨hval, hch, hsv⟩ := hq2
  rw [e1rdi] at hch
  have hs2 : SameOutside st1.data.dmem st2.data.dmem
      (EachRow.Hit m0 2416 eachRowFinalStack 72 1096) :=
    EachRow.hit_of_call hl (by decide) (by decide) hfr1.rsp0 (N' := foldRowStack) (by decide)
      le_rfl (by decide) hch
  have hfr2 : FR m0 8 st2.data :=
    EachRow.Fr.call hl (by decide) (by decide) hfr1 hrsp2 hsv hs2 (by decide)
  have hfoldv : ewRet st2.data = foldRow (lanesJ m0 ws) ((qsOf m0)[j]'hjq) (eachRowArgs m0).2 := by
    refine hval.trans ?_
    rw [e1rdi, e1rsi, e1rdx, e1rcx, e1r8]
    unfold ewSlice
    rw [show (lanesJ m0 ws).size = (lanesJ m0 ws).toList.length from Array.length_toList.symm,
      NativeRustcVm.ewsOf_of_ewsAt hlanes1, Array.toArray_toList,
      roundsOf_congr (hfr1.input_same hl hrdin fun _ _ h ↦ h)]
    simp [eachRowArgs]
  obtain ⟨d2, pc2⟩ := st2
  simp only at hpc2 hfr2 hs2 hsv hfoldv
  subst hpc2
  rw [show k + b11Offset + b11.length = k + b12Offset from by rw [Nat.add_assoc, b11_next]]
  have k2 : ∀ r, calleeSaved r = true → (after b11 frameS).reg r = some (.reg r) →
      reg d2 r = reg m r := fun r hc hr ↦ by rw [sv hsv r hc, e1 r hr]
  have hlow2 : Low m0 d2.dmem :=
    (h.low.keep hl le_rfl (by decide) (by decide) (.inl (by decide)) hs1).keep hl (by decide)
      (by decide) (by decide) (.inl (by decide)) hs2
  -- `b12`: `subspace_at_table`
  obtain ⟨hwf2, hm2⟩ := frame_env hpre hfr2 (Host.addrOf (k + b12Offset + b12.length)).toBitVec
  have hk12 : b12.IsInfixAt Host.prog (k + b12Offset) :=
    b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk12 run_b12 hwf2 (fun _ _ ↦ rfl) hm2 fun st3 hm3 hpc3 ↦ ?_
  have hs3 : SameOutside d2.dmem st3.data.dmem (EachRow.Hit m0 2416 eachRowFinalStack 1096 1096) :=
    EachRow.hit_of_block hl le_rfl (by decide) hm3 hwf2 (by decide)
  have hfr3 : FR m0 0 st3.data :=
    hfr2.step hl le_rfl (by decide) ((rv hm3 (v := .ptr 0 0) rfl).trans (EachRow.eval_ptr0 0))
      (hm3.kept hwf2) hs3 (by decide)
  have hts : (tableOf m0).size ≤ 31 := by
    have := hlow2.tab.1
    rwa [Array.length_toList] at this
  have e3rdi : reg st3.data .rdi = fb m0 + BitVec.ofNat 64 1096 :=
    (rv hm3 (v := .ptr 0 1096) rfl).trans (EachRow.eval_ptr0 1096)
  have e3rsi : reg st3.data .rsi = fb m0 + BitVec.ofNat 64 1360 :=
    (rv hm3 (v := .load 0 16 8) rfl).trans (NativeRustcVmX64.Arrays.load_word hlow2.w16)
  have e3rdx : (reg st3.data .rdx).toNat = (tableOf m0).size := by
    rw [rv hm3 (v := .reg .r13) rfl]
    show (reg d2 .r13).toNat = _
    rw [k2 .r13 rfl rfl, h.r13, BitVec.toNat_ofNat]
    omega
  have e3rcx : reg st3.data .rcx = ((qsOf m0)[j]'hjq).toBitVec := by
    rw [rv hm3 (v := .reg .r14) rfl]
    show reg d2 .r14 = _
    rw [k2 .r14 rfl rfl]
    exact h.r14
  have e3 : ∀ r, (after b12 frameS).reg r = some (.reg r) → reg st3.data r = reg d2 r :=
    fun r hr ↦ rv hm3 (by rw [← after_eq run_b12]; exact hr)
  have a1096 := hl.addr (o := 1096) (by decide)
  have a1360 := hl.addr (o := 1360) (by decide)
  have hP3 : SubspaceAtTablePre st3.data := by
    unfold SubspaceAtTablePre
    rw [e3rdi, e3rsi, e3rdx]
    refine ⟨hfr3.stackOk hl (by decide), hts,
      hfr3.whirIn_frame hl (by decide) (by omega) (by decide),
      hfr3.whirIn_frame hl (by decide) (by decide) (by decide), ?_, ?_⟩
    · unfold Apart
      rw [a1096, a1360]
      have : whatBytes = 256 := rfl
      omega
    · apply hfr3.got_callee hl hpre.2.2.2 (got_nw hpre) (by intro q h; cases h) (by decide)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have hsp' : 3568 ≤ (rspOf m0).toNat := hl.sp
      rcases hx with rfl | rfl
      · refine ⟨(stackBelow m0 eachRowFinalStack, eachRowFinalStack + 8), by simp, ?_, ?_⟩
        · change (stackBelow m0 eachRowFinalStack).toNat ≤ (fb m0 + BitVec.ofNat 64 1360).toNat
          rw [a1360, hl.baseN, stack_eq]
          omega
        · change (fb m0 + BitVec.ofNat 64 1360).toNat + 16 * (tableOf m0).size ≤
            (stackBelow m0 eachRowFinalStack).toNat + (eachRowFinalStack + 8)
          rw [a1360, hl.baseN, stack_eq]
          omega
      · refine ⟨(stackBelow m0 eachRowFinalStack, eachRowFinalStack + 8), by simp, ?_, ?_⟩
        · change (stackBelow m0 eachRowFinalStack).toNat ≤ (fb m0 + BitVec.ofNat 64 1096).toNat
          rw [a1096, hl.baseN, stack_eq]
          omega
        · change (fb m0 + BitVec.ofNat 64 1096).toNat + whatBytes ≤
            (stackBelow m0 eachRowFinalStack).toNat + (eachRowFinalStack + 8)
          rw [a1096, hl.baseN, stack_eq]
          have : whatBytes = 256 := rfl
          omega
  refine call_then hpc3 hsat hP3 fun st4 hpc4 hrsp4 hq4 ↦ ?_
  obtain ⟨hval4, hch4, hsv4⟩ := hq4
  rw [e3rdi] at hch4
  have hs4 : SameOutside st3.data.dmem st4.data.dmem
      (EachRow.Hit m0 2416 eachRowFinalStack 1096 1352) :=
    EachRow.hit_of_call hl (by decide) (by decide) hfr3.rsp0 (N' := subspaceAtTableStack)
      (by decide) le_rfl (by decide) hch4
  have hfr4 : FR m0 8 st4.data :=
    EachRow.Fr.call hl (by decide) (by decide) hfr3 hrsp4 hsv4 hs4 (by decide)
  have hlow3 : Low m0 st3.data.dmem :=
    hlow2.keep hl le_rfl (by decide) (by decide) (.inl (by decide)) hs3
  have hpairs : pairsOf st3.data.dmem (fb m0 + BitVec.ofNat 64 1360) (tableOf m0).size =
      (tableOf m0).toList := by
    have := EachRow.pairsOf_of_pairsAt hlow3.tab.2.2
    rw [show off (fb m0 + BitVec.ofNat 64 1352) 8 = fb m0 + BitVec.ofNat 64 1360 from
      NativeRustcVm.addr_add_add _ _ _, Array.length_toList] at this
    exact this
  rw [e3rdi, e3rsi, e3rdx, e3rcx, hpairs, Array.toArray_toList, UInt64.ofBitVec_toBitVec] at hval4
  obtain ⟨d4, pc4⟩ := st4
  simp only at hpc4 hfr4 hs4 hsv4 hval4
  subst hpc4
  rw [show k + b12Offset + b12.length = k + b13Offset from by rw [Nat.add_assoc, b12_next]]
  refine cont d4 ⟨hfr4, hlow3.keep hl (by decide) (by decide) (by decide) (.inl le_rfl) hs4,
    hjq, h.ok, h.leaf, ?_, hval4, ?_, ?_, ?_⟩
  · rw [sv hsv4 .rbp rfl, sv hsv4 .r12 rfl, rv hm3 (v := .reg .rax) rfl,
      rv hm3 (v := .reg .rdx) rfl]
    exact (ewArg_ewRet d2).trans hfoldv
  · rw [sv hsv4 .r15 rfl, e3 .r15 rfl, k2 .r15 rfl rfl]; exact h.r15
  · rw [sv hsv4 .r13 rfl, e3 .r13 rfl, k2 .r13 rfl rfl]; exact h.r13
  · rw [sv hsv4 .rbx rfl, e3 .rbx rfl, k2 .rbx rfl rfl]; exact h.rbx

end

end NativeRustcVmX64.Whir.EachRowOfFinalLevel
