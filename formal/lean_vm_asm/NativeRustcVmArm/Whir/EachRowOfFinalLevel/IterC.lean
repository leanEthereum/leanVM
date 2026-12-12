module

public import NativeRustcVmArm.Code.Vm.EachRowOfFinalLevel.Names
public import NativeRustcVmArm.Code.Vm.NovelEval.Names
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.IterB

/-!
# `each_row` with `final_level`'s closure: the check of a row

`b11` calls `novel_eval` on the folded scalars and the `What`s, its `Option<EW>` at 2328; `b12`
checks its `Some`, `b13`, `b14` compare it with the folded row limb by limb (a difference: the
outcome `false`); `b15` counts the query: the next iteration, or the outcome `true` after the last
query (`iterC`).
-/

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.EachRowOfFinalLevel
open NativeRustcVmArm.Ring (Fr base)
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

theorem load_tag {env : Env} {r o : Nat}
    (h : NativeRustcVm.WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 1) :
    env.load r o 4 = 1#64 := by
  have := (NativeRustcVm.BytesAt.take h 4)
  rw [Env.load_of_bytesAt (bs := (NativeRustcVm.wordBytes 1).take 4) (by decide) this]
  decide

/-- The queries' bytes do not reach `2 ^ 64`. -/
theorem nq_bound (hpre : EachRowFinalPre a q rows m0) : 8 * (qsOf m0).size < 2 ^ 64 := by
  have hq := pre_sin hpre
  have hS : 3680 ≤ m0.regs.SP.toNat := hpre.1.1.2.1
  have hsz : (qsOf m0).size = m0.regs.X2.toNat := qs_size
  rw [hsz]
  have h1 : m0.regs.X1.toBitVec.toNat + 8 * m0.regs.X2.toNat ≤ 2 ^ 64 := hq.1.2
  have h2 : m0.regs.X1.toBitVec.toNat + 8 * m0.regs.X2.toNat ≤
      (stackBelow m0 eachRowFinalStack).toNat ∨
      (stackBelow m0 eachRowFinalStack).toNat + eachRowFinalStack ≤ m0.regs.X1.toBitVec.toNat := hq.2
  have h3 : (stackBelow m0 eachRowFinalStack).toNat < 2 ^ 64 := BitVec.isLt _
  rw [stack_eq] at h2
  omega

theorem toBitVec_beq (a b : UInt64) : (a.toBitVec == b.toBitVec) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toBitVec ≠ b.toBitVec := fun h' ↦ h (UInt64.toBitVec_inj.mp h')
    simp [h, this]

variable [Host] {k : Nat}

/-- **From `b11` to the next iteration or the exit.** -/
theorem iterC (hp : Placed code k)
    (hnov : Spec (label NativeRustcVmArm.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost)
    (hpre : EachRowFinalPre a q rows m0) {m : MachineData} (h : Mid rows m0 j m)
    {ws : Array UInt64} (hlf : rows.leaf ((qsOf m0)[j]'h.hj) = some ws)
    (hF : (⟨m.regs.getXReg .X25, m.regs.getXReg .X29⟩ : EW) =
      foldRow (lanesOf m0.regs.X0.toNat ws) ((qsOf m0)[j]'h.hj) (eachRowArgs m0).2)
    (hW : BufWordsAt m.dmem (fb m0 + BitVec.ofNat 64 2072) rootCap
      (subspaceAtTable (tableOf m0) ((qsOf m0)[j]'h.hj)).toList)
    (cont : ∀ m', Inv rows m0 (j + 1) m' →
      Eventually (step1 Host.exe) (Done rows m0)
        ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b5Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b11Offset)⟩ := by
  have hl := lay hpre
  have hstk := hpre.1.1
  have hflen : (whirStackArg m0 0).toNat ≤ laneCap := hpre.2.2.1
  have hfold := hpre.2.2.2
  have hjq := h.hj
  obtain ⟨hwf, hm⟩ := frame_env hpre h.fr
  let env := Env.ofMachine m [(fb m0, 2448)]
  let W := subspaceAtTable (tableOf m0) ((qsOf m0)[j]'h.hj)
  have hWs : W.size ≤ 31 := by have := hW.1; rw [Array.length_toList] at this; exact this
  have hl2072 : env.load 0 2072 8 = W.size.toUInt64.toBitVec := by
    have := hW.2.1
    rw [Array.length_toList] at this
    exact Ring.load_word this
  have hl8 : env.load 0 8 8 = fb m0 + BitVec.ofNat 64 2080 := Ring.load_word h.low.w8
  have hl24 : env.load 0 24 8 = (whirStackArg m0 0).toBitVec := Ring.load_word h.low.w24
  have hult : (W.size.toUInt64.toBitVec).ult (BitVec.ofNat 64 32) = true := by
    rw [toBitVec_ult_ofNat (by decide), natCast_toUInt64_toNat (by omega)]
    simp
    omega
  have hk11 : b11.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b11Offset) :=
    b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk11 run_b11 hwf hm fun st11 hm11 hpc11 ↦ ?_
  have hmid11 : Mid rows m0 j st11.data := h.block hm hm11 hwf rfl rfl (by decide)
  have hd11 : st11.data.dmem = m.dmem := hm11.dmem_eq hwf rfl
  have e0 : st11.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 2328 :=
    (hm11.regs .X0 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 2328)
  have e1 : st11.data.regs.X1 = m0.regs.X7 := ((rv hm11 (r := .X1) rfl).trans rfl).trans h.x19
  have e2 : st11.data.regs.X2 = whirStackArg m0 0 :=
    (rv hm11 (r := .X2) rfl).trans (by show UInt64.ofBitVec (env.load 0 24 8) = _; rw [hl24])
  have e3 : st11.data.regs.X3.toBitVec = fb m0 + BitVec.ofNat 64 2080 := by
    refine (hm11.regs .X3 _ rfl).trans ?_
    sym_simp
    rw [hl2072, hult, hl8]
    rfl
  have e4 : st11.data.regs.X4 = W.size.toUInt64 := by
    refine (rv hm11 (r := .X4) rfl).trans ?_
    sym_simp
    rw [hl2072, hult]
    rfl
  have hWs' : W.size.toUInt64.toNat = W.size := natCast_toUInt64_toNat (by omega)
  have hP : NovelEvalPre st11.data := by
    unfold NovelEvalPre
    rw [e0, e1, e2, e3, e4, hWs']
    exact ⟨hmid11.fr.stackOk hstk (by decide) (by decide),
      ⟨⟨fun i hi ↦ hmid11.fr.kept _ (hfold.1.1 i hi), hfold.1.2⟩,
        hmid11.fr.apart hstk.2.1 hfold.2 (by decide)⟩,
      whirIn_frame hpre hmid11.fr (by show 2080 + 8 * _ ≤ 2448; omega) (by decide) (by decide),
      whirIn_frame hpre hmid11.fr (by decide) (by decide) (by decide)⟩
  refine call_then hpc11 hnov hP fun ⟨d12, pc12⟩ hpc12 ⟨hval, hch, hsv⟩ ↦ ?_
  simp only at hpc12
  subst hpc12
  rw [e0] at hch
  have hs12 : SameOutside st11.data.dmem d12.dmem (HitF m0) :=
    EachRow.hit_of_call hl hmid11.fr.sp (N' := novelEvalStack) (o := 2328) (n := 24)
      (by decide) (by decide) (by decide) hch
  have hmid12 := hmid11.call hpre hs12 hsv
  -- the value
  let r := novelEval (foldedOf m0) W
  have hr : OptEWAt d12.dmem (fb m0 + BitVec.ofNat 64 2328) (some r) := by
    rw [e0, e1, e2, e3, e4, hWs'] at hval
    simp only [hflen, ↓reduceIte] at hval
    have hsl : slice st11.data m0.regs.X7 (whirStackArg m0 0) =
        slice m0 m0.regs.X7 (whirStackArg m0 0) := by
      unfold slice
      rw [hd11, NativeRustcVm.ewsOf_congr
        (EachRow.input_same h.fr hstk.2.1 hfold.1.2 hfold.2 fun _ _ h ↦ h)]
    have hws : wordSlice st11.data (fb m0 + BitVec.ofNat 64 2080) W.size = W := by
      unfold wordSlice
      rw [hd11]
      have := hW.2.2
      rw [show fb m0 + BitVec.ofNat 64 2072 + 8#64 = fb m0 + BitVec.ofNat 64 2080 from
        NativeRustcVm.addr_add_add _ _ _] at this
      have := NativeRustcVm.wordsOf_of_wordsAt this
      rw [Array.length_toList] at this
      rw [this, Array.toArray_toList]
    rw [hsl, hws] at hval
    exact hval
  -- `b12` to `b15`
  obtain ⟨hwf12, hm12⟩ := frame_env hpre hmid12.fr
  have htag : (Env.ofMachine d12 [(fb m0, 2448)]).load 0 2328 4 = 1#64 := load_tag hr.1
  have hrc := NativeRustcVm.ewAt_iff.mp hr.2
  have hr0 : (Env.ofMachine d12 [(fb m0, 2448)]).load 0 2336 8 = r.c0.toBitVec := by
    refine Ring.load_word ?_
    have := hrc.1
    rwa [show off (fb m0 + BitVec.ofNat 64 2328) 8 = fb m0 + BitVec.ofNat 64 2336 from
      NativeRustcVm.addr_add_add _ _ _] at this
  have hr1 : (Env.ofMachine d12 [(fb m0, 2448)]).load 0 2344 8 = r.c1.toBitVec := by
    refine Ring.load_word ?_
    have := hrc.2
    rwa [show off (fb m0 + BitVec.ofNat 64 2328) 8 + BitVec.ofNat 64 8 =
      fb m0 + BitVec.ofNat 64 2344 by
        rw [NativeRustcVm.Transcript.off_add]; exact NativeRustcVm.addr_add_add _ _ _] at this
  have k12 : ∀ r, calleeSaved r = true → (after b11 frameS).reg r = some (.reg r) →
      d12.regs.getXReg r = m.regs.getXReg r := fun r hc hr ↦ by
    rw [hsv.1 r hc]
    exact (rv hm11 (by rw [← after_eq run_b11]; exact hr)).trans rfl
  let F := foldRow (lanesOf m0.regs.X0.toNat ws) ((qsOf m0)[j]'h.hj) (eachRowArgs m0).2
  have hx25 : d12.regs.getXReg .X25 = F.c0 := by rw [k12 .X25 rfl rfl]; exact congrArg EW.c0 hF
  have hx29 : d12.regs.getXReg .X29 = F.c1 := by rw [k12 .X29 rfl rfl]; exact congrArg EW.c1 hF
  have hok : okOf rows m0 ((qsOf m0)[j]'h.hj) = (F.c0 == r.c0 && F.c1 == r.c1) := by
    show (rows.leaf _).elim false _ = _
    rw [hlf]
    exact EachRow.ew_beq _ _
  have hfalse : ∀ {st : MachineState},
      Match (Env.ofMachine d12 [(fb m0, 2448)]) (after b14 (after b13 (after b12 frameS))) st.data ∨
      Match (Env.ofMachine d12 [(fb m0, 2448)]) (after b13 (after b12 frameS)) st.data →
      st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b17Offset) →
      okOf rows m0 ((qsOf m0)[j]'h.hj) = false →
      Eventually (step1 Host.exe) (Done rows m0) st := by
    intro st hm' hpc hb
    obtain ⟨d, pc⟩ := st
    simp only at hpc
    subst hpc
    have hfr : FR m0 d := by
      rcases hm' with hm' | hm'
      · rw [after_eq run_b14] at hm'
        exact Ring.Fr.ofBlock hmid12.fr hm12 hm' hwf12 rfl rfl rfl (by simp)
      · rw [after_eq run_b13] at hm'
        exact Ring.Fr.ofBlock hmid12.fr hm12 hm' hwf12 rfl rfl rfl (by simp)
    exact exit_step hp hpre hfr false (EachRow.all_false h.hj hb)
  have hk12 : b12.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b12Offset) :=
    b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk13 : b13.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b13Offset) :=
    b13_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk14 : b14.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b14Offset) :=
    b14_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk15 : b15.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b15Offset) :=
    b15_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hL9 : Labels.label NativeRustcVmArm.Vm.EachRowOfFinalLevel.label_9 =
      Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b17Offset) :=
    hp.label (j := NativeRustcVmArm.Vm.EachRowOfFinalLevel.b17Offset)
      NativeRustcVmArm.Vm.EachRowOfFinalLevel.label_9_at
  refine exec_then hk12 run_b12 hwf12 hm12 fun st12 hm12' hpc12 ↦ ?_
  have hpc12' : st12.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b13Offset) := by
    simp only [PcOk] at hpc12
    sym_simp at hpc12
    rw [htag] at hpc12
    exact hpc12
  refine exec_at hk13 (exec_after run_b12 run_b13) hwf12 hpc12' hm12' fun st13 hm13 hpc13 ↦ ?_
  simp only [PcOk] at hpc13
  sym_simp at hpc13
  simp only [Env.ofMachine_regs, hr0, hx25, toBitVec_beq] at hpc13
  by_cases hc0 : F.c0 = r.c0
  swap
  · simp only [beq_false_of_ne hc0, Bool.not_false, ↓reduceIte, hL9] at hpc13
    refine hfalse (.inr (by rw [after_eq run_b13]; exact hm13)) hpc13 ?_
    rw [hok, beq_false_of_ne hc0, Bool.false_and]
  simp only [hc0, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc13
  refine exec_at hk14 (exec_after (exec_after run_b12 run_b13) run_b14) hwf12 hpc13 hm13
    fun st14 hm14 hpc14 ↦ ?_
  simp only [PcOk] at hpc14
  sym_simp at hpc14
  simp only [Env.ofMachine_regs, hr1, hx29, toBitVec_beq] at hpc14
  by_cases hc1 : F.c1 = r.c1
  swap
  · simp only [beq_false_of_ne hc1, Bool.not_false, ↓reduceIte, hL9] at hpc14
    refine hfalse (.inl (by rw [after_eq run_b14]; exact hm14)) hpc14 ?_
    rw [hok, beq_false_of_ne hc1, Bool.and_false]
  simp only [hc1, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc14
  have hokj : okOf rows m0 ((qsOf m0)[j]'h.hj) = true := by
    rw [hok, hc0, hc1]
    simp
  have ok' : ∀ i (h1 : i < (qsOf m0).size), i < j + 1 → okOf rows m0 (qsOf m0)[i] = true :=
    fun i h1 hi ↦ by
      rcases Nat.lt_or_ge i j with hij | hij
      · exact h.ok i h1 hij
      · obtain rfl : i = j := by omega
        exact hokj
  refine exec_at hk15 (exec_after (exec_after (exec_after run_b12 run_b13) run_b14) run_b15)
    hwf12 hpc14 hm14 fun st15 hm15 hpc15 ↦ ?_
  have hfr15 : FR m0 st15.data :=
    Ring.Fr.ofBlock hmid12.fr hm12 hm15 hwf12 rfl rfl rfl (by simp)
  have hnq := nq_bound hpre
  have hx26 : (Env.ofMachine d12 [(fb m0, 2448)]).regs .X26 =
      (8 * ((qsOf m0).size - j)).toUInt64.toBitVec := by
    show (d12.regs.getXReg .X26).toBitVec = _; rw [hmid12.x26]
  have hsub : (8 * ((qsOf m0).size - j)).toUInt64.toBitVec - BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (8 * ((qsOf m0).size - (j + 1))) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, UInt64.toNat_toBitVec,
      natCast_toUInt64_toNat (show 8 * ((qsOf m0).size - j) < 2 ^ 64 by omega), BitVec.toNat_ofNat]
    omega
  simp only [PcOk] at hpc15
  sym_simp at hpc15
  rw [hx26] at hpc15
  by_cases hlast : (qsOf m0).size = j + 1
  · -- the last query
    have hc : ((8 * ((qsOf m0).size - j)).toUInt64.toBitVec == 8#64) = true := by
      rw [hlast, show j + 1 - j = 1 by omega]; rfl
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc15
    obtain ⟨d, pc⟩ := st15
    simp only at hpc15
    have hpc' : pc = Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b16Offset) := by
      rw [hpc15, Nat.add_assoc, NativeRustcVmArm.Vm.EachRowOfFinalLevel.b15_next]
    subst hpc'
    exact exit_step hp hpre hfr15 true (EachRow.all_of (j := j + 1) (by omega) ok')
  · have hc : ((8 * ((qsOf m0).size - j)).toUInt64.toBitVec == 8#64) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro he
      have := congrArg BitVec.toNat he
      rw [UInt64.toNat_toBitVec, natCast_toUInt64_toNat (by omega)] at this
      have := h.hj
      have : (8#64 : BitVec 64).toNat = 8 := rfl
      omega
    simp only [hc, Bool.not_false, ↓reduceIte] at hpc15
    rw [show Labels.label NativeRustcVmArm.Vm.EachRowOfFinalLevel.label_3 =
        Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b5Offset) from
      hp.label (j := NativeRustcVmArm.Vm.EachRowOfFinalLevel.b5Offset)
        NativeRustcVmArm.Vm.EachRowOfFinalLevel.label_3_at] at hpc15
    obtain ⟨d, pc⟩ := st15
    simp only at hpc15
    subst hpc15
    have k15 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X27],
        d.regs.getXReg r = d12.regs.getXReg r := fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (rv hm15 rfl).trans rfl
    refine cont d ⟨hfr15, hm15.dmem_eq hwf12 rfl ▸ hmid12.low, by omega, ok', ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (rv hm15 (r := .X26) rfl).trans ?_
      sym_simp
      show UInt64.ofBitVec ((Env.ofMachine d12 [(fb m0, 2448)]).regs .X26 - BitVec.ofNat 64 8) = _
      rw [hx26, hsub]
      rfl
    · rw [k15 .X23 (by simp)]; exact hmid12.x23
    · rw [k15 .X27 (by simp), hmid12.x27]
    · rw [k15 .X19 (by simp), hmid12.x19]
    · rw [k15 .X20 (by simp), hmid12.x20]
    · rw [k15 .X21 (by simp), hmid12.x21]
    · rw [k15 .X22 (by simp), hmid12.x22]
    · rw [k15 .X24 (by simp), hmid12.x24]

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
