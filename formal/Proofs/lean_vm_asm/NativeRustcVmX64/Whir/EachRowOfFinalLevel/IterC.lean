module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.IterB
public import Bridge.NativeRustcVmX64.Code.Vm.SubspaceAtTable.Names
public import Bridge.NativeRustcVmX64.Code.Vm.NovelEval.Names
public import NativeRustcVm.Whir.MathSubspaceRoots
public import NativeRustcVmX64.Whir.MathFrame

/-! Read the closure's precomputed subspace table and evaluate the residual. -/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm.Whir (BufPairsAt PairsAt pairWords pairWords_length' rootCap tableBytes whatBytes foldedCap)
open NativeRustcVm (Region WordAt BufWordsAt EWAt)
open NativeRustcVmX64.Arrays (toNat_ofNat_lt)
open NativeRustcVmX64.Whir (ult_ofNat)
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVmX64.Transcript (infix_of)

set_option linter.concreteInstances false

public section

abbrev tableFor (mu : Nat) := subspaceTable mu
abbrev whatFor (mu : Nat) (x : UInt64) := subspaceAtTable (tableFor mu) x
abbrev resFor (m0 : MachineData) (mu : Nat) (x : UInt64) := novelEval (foldedOf m0) (whatFor mu x)

structure FoldRegs (m0 m : MachineData) (v : EW) (j : Nat) : Prop where
  rbp : reg m .rbp = v.c0.toBitVec
  r15 : reg m .r15 = v.c1.toBitVec
  r12 : reg m .r12 = v.c2.toBitVec
  r13 : reg m .r13 = loc m0 1936
  r14 : reg m .r14 = qBytes j

variable [Host] {a : Region} {q : BitVec 64} {rows : RowsW} {mu k j : Nat} {m0 m : MachineData}

omit [Host] in
private theorem table_same {d d' : DataMem} {p : BitVec 64} {xs : List (UInt64 × UInt64)}
    (h : BufPairsAt d p rootCap xs) (hs : NativeRustcVm.Layout.Same d d' p tableBytes) :
    BufPairsAt d' p rootCap xs := by
  have hspan : 8 + 16 * xs.length ≤ tableBytes := by
    have hlen : xs.length ≤ 31 := h.1
    change 8 + 16 * xs.length ≤ 504
    omega
  refine ⟨h.1, NativeRustcVm.Layout.WordAt.of_same h.2.1 hs (by native_decide), ?_⟩
  exact NativeRustcVm.Tables.WordsAt.of_same (ws := pairWords xs) h.2.2 (hs.sub (o := 8) hspan)
    (by rw [pairWords_length']; omega)

private theorem table_at (h : EachRowFinalPre a q rows mu m0) {d : MachineData} {o : Nat} (hf : FR m0 o d) :
    BufPairsAt d.dmem (rowEnv m0 0) rootCap (tableFor mu).toList :=
  table_same h.2.2.1 (same_input (lay h) hf (pre_table h))

omit [Host] in
private theorem count_word (n : Nat) : n.toUInt64.toBitVec = BitVec.ofNat 64 n := by
  rfl

omit [Host] in
private theorem count_guard (n : Nat) (hn : n ≤ rootCap) :
    ((BitVec.ofNat 64 n).ult 32#64 = true) ∧ (BitVec.ofNat 64 n).toNat = n := by
  have h1 : n ≤ 31 := hn
  have ht := toNat_ofNat_lt (by omega : n < 2 ^ 64)
  exact ⟨by rw [ult_ofNat (by decide : 32 < 2 ^ 64), ht, decide_eq_true_eq]; omega, ht⟩

set_option maxHeartbeats 1400000 in
theorem eval_whats (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k)
    (hsat : Spec (label NativeRustcVmX64.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre SubspaceAtTablePost)
    (hf : FR m0 8 m) (low : Low m0 m.dmem) {v : EW} {x : UInt64} (hv : EWAt m.dmem (loc m0 88) v)
    (h13 : reg m .r13 = loc m0 1936) (hbx : reg m .rbx = x.toBitVec) (h14 : reg m .r14 = qBytes j)
    (cont : ∀ m', FR m0 8 m' → Low m0 m'.dmem → FoldRegs m0 m' v j →
      BufWordsAt m'.dmem (loc m0 1680) rootCap (whatFor mu x).toList →
      Eventually (step1 Host.exe) (Done rows mu m0) ⟨m', Host.addrOf (k + b8Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows mu m0) ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  have hl := lay h
  have hi := pre_table h
  let rt := (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  let env := EnvF m0 m [(rowEnv m0 0, tableBytes)] rt
  have hwf : env.WF := EachRow.envE_wf hl (Nat.zero_le _) hf.kept (by
    intro p hp; obtain rfl := List.mem_singleton.mp hp
    exact ⟨Mapped.keeps hi.1.1 hf.kept, hi.1.2⟩) (List.pairwise_pair.mpr (hl.apart0 hi.2))
  have htab : env.load 0 40 8 = rowEnv m0 0 := NativeRustcVmX64.Arrays.load_word (low (40, rowEnv m0 0) (by simp))
  have hptr : env.load 0 24 8 = off (rowEnv m0 0) 8 :=
    NativeRustcVmX64.Arrays.load_word (low (24, off (rowEnv m0 0) 8) (by simp))
  have hm : Match env tableS m := match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.match_rsp, trivial⟩ trivial trivial
    ⟨by show env.load 0 40 8 = rowEnv m0 0 + BitVec.ofInt 64 0; rw [htab]; simp, trivial⟩
  let n := (tableFor mu).size
  have ht := table_at h hf
  have hlen : n ≤ rootCap := by simpa only [Array.length_toList] using ht.1
  have hc : env.load 1 0 8 = BitVec.ofNat 64 n := by
    rw [NativeRustcVmX64.Arrays.load8_eq]
    change (NativeRustcVm.wordOf m.dmem (off (rowEnv m0 0) 0)).toBitVec = _
    rw [off_zero, NativeRustcVm.wordOf_of_wordAt ht.2.1, Array.length_toList, count_word]
  have hg : tableGuard.eval env = true := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hc]
    exact (count_guard n hlen).1
  have harg {mc : MachineData} (hs : Match env (after b7 tableS) mc) :
      reg mc .rdi = loc m0 1680 ∧ reg mc .rsi = off (rowEnv m0 0) 8 ∧
        (reg mc .rdx).toNat = n ∧ reg mc .rcx = x.toBitVec := by
    refine ⟨reg_ptr hs (by rw [after_eq run_b7]; rfl), ?_, ?_, ?_⟩
    · rw [rv hs (r := .rsi) (v := .ite tableGuard (.load 0 24 8) (.lit 8)) (by rw [after_eq run_b7]; rfl)]
      simp only [Sym.eval, hg, ite_true, hptr]
    · rw [rv hs (r := .rdx) (v := .ite (.not tableGuard) (.lit 0) (.load 1 0 8)) (by rw [after_eq run_b7]; rfl)]
      have ng : (SBool.not tableGuard).eval env = false := by change (!tableGuard.eval env) = _; simp [hg]
      simpa only [Sym.eval, ng, Bool.false_eq_true, ite_false, hc] using (count_guard n hlen).2
    · exact (rv hs (v := .reg .rbx) (by rw [after_eq run_b7]; rfl)).trans hbx
  have hspan : 8 + 16 * n ≤ tableBytes := by have : tableBytes = 504 := rfl; change n ≤ 31 at hlen; omega
  have hp0 : WhirIn m0 (off (rowEnv m0 0) 8) (16 * n) N := NativeRustcVmX64.Whir.WhirIn.sub hi hspan
  refine direct_call (Sc := subspaceAtTableStack) hl hf low (by native_decide) (infix_of b7_in_code (by simp [b7]) hp) rfl
    (after_eq run_b7 ▸ run_b7) (by rw [after_eq run_b7]; rfl) (by rw [after_eq run_b7]; native_decide) hwf hm hsat ?_ ?_ ?_
  · intro mc hs hfr _
    obtain ⟨ed, es, en, _⟩ := harg hs
    unfold SubspaceAtTablePre
    rw [ed, es, en]
    refine ⟨hfr.stackOk hl (by native_decide), hlen, hfr.whirIn_input hl hp0 (by native_decide),
      hfr.whirIn_frame hl (by native_decide) (by native_decide) (by native_decide), frame_apart hl hp0 (by native_decide),
      got_callee h hfr (by native_decide) (List.Sublist.refl _) ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · right
      have e : (off (rowEnv m0 0) 8).toNat = (rowEnv m0 0).toNat + 8 :=
        toNat_add_ofNat _ _ (by have := hi.1.2; change _ + 504 ≤ _ at this; omega)
      refine ⟨(rowEnv m0 0, tableBytes), by simp [AllInputs], ?_, ?_⟩
      · change (rowEnv m0 0).toNat ≤ (off (rowEnv m0 0) 8).toNat; rw [e]; omega
      · change (off (rowEnv m0 0) 8).toNat + 16 * n ≤ (rowEnv m0 0).toNat + tableBytes
        rw [e]; omega
    · exact .inl ⟨1680, rfl, by change 1680 + 256 ≤ 2496; decide⟩
  · intro mc d hs hfr hp'
    obtain ⟨ed, _, _, _⟩ := harg hs
    obtain ⟨_, hh, hsv⟩ := hp'
    rw [ed] at hh
    exact ⟨hsv, call_scratch hl hfr (N' := subspaceAtTableStack) (by native_decide) (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      exact ⟨1680, rfl, by native_decide, by change 1680 + 256 ≤ 2448; decide⟩) hh⟩
  · intro mc d hpc hfr hlo hs hfrCall hsv hp' _
    obtain ⟨ed, es, en, eq⟩ := harg hs
    obtain ⟨hw, _, _⟩ := hp'
    have hpairs := (table_at h hfrCall).2.2
    have hread : (NativeRustcVm.Whir.pairsOf mc.dmem (off (rowEnv m0 0) 8) n).toArray = tableFor mu := by
      change (NativeRustcVm.Whir.pairsOf mc.dmem (off (rowEnv m0 0) 8) (tableFor mu).size).toArray = _
      rw [← Array.length_toList, EachRow.pairsOf_of_pairsAt hpairs, Array.toArray_toList]
    rw [ed, es, en, eq, UInt64.ofBitVec_toBitVec, hread] at hw
    obtain ⟨hv0, hv1, hv2⟩ := NativeRustcVm.ewAt_iff.mp hv
    have hlimb1 : WordAt m.dmem (loc m0 96) v.c1 := by simpa only [loc, off, NativeRustcVm.addr_add_add] using hv1
    have hlimb2 : WordAt m.dmem (loc m0 104) v.c2 := by simpa only [loc, off, NativeRustcVm.addr_add_add] using hv2
    have hfold : FoldRegs m0 d.data v j :=
      ⟨(hsv.1 .rbp rfl).trans ((rv hs (v := .load 0 88 8) (by rw [after_eq run_b7]; rfl)).trans (NativeRustcVmX64.Arrays.load_word hv0)),
       (hsv.1 .r15 rfl).trans ((rv hs (v := .load 0 96 8) (by rw [after_eq run_b7]; rfl)).trans (NativeRustcVmX64.Arrays.load_word hlimb1)),
       (hsv.1 .r12 rfl).trans ((rv hs (v := .load 0 104 8) (by rw [after_eq run_b7]; rfl)).trans (NativeRustcVmX64.Arrays.load_word hlimb2)),
       (hsv.1 .r13 rfl).trans ((rv hs (v := .reg .r13) (by rw [after_eq run_b7]; rfl)).trans h13),
       (hsv.1 .r14 rfl).trans ((rv hs (v := .reg .r14) (by rw [after_eq run_b7]; rfl)).trans h14)⟩
    obtain ⟨d', pc'⟩ := d
    simp only [Nat.add_assoc, b7_next] at hpc
    change pc' = _ at hpc
    subst pc'
    exact cont d' hfr hlo hfold hw

set_option maxHeartbeats 600000 in
theorem eval_residual (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k)
    (hnov : Spec (label NativeRustcVmX64.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost)
    (hf : FR m0 8 m) (low : Low m0 m.dmem) {v : EW} {x : UInt64} (hv : FoldRegs m0 m v j)
    (hw : BufWordsAt m.dmem (loc m0 1680) rootCap (whatFor mu x).toList)
    (cont : ∀ m', FR m0 8 m' → Low m0 m'.dmem → FoldRegs m0 m' v j →
      OptEWAt m'.dmem (loc m0 112) (some (resFor m0 mu x)) →
      Eventually (step1 Host.exe) (Done rows mu m0) ⟨m', Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows mu m0) ⟨m, Host.addrOf (k + b8Offset)⟩ := by
  have hl := lay h
  let rt := (Host.addrOf (k + b8Offset + b8.length)).toBitVec
  let env := EnvF m0 m [] rt
  obtain ⟨hwf, hm⟩ := frame_env (ret := rt) hl hf
  let n := (whatFor mu x).size
  have hlen : n ≤ rootCap := by simpa only [Array.length_toList] using hw.1
  have hspan : 8 * n ≤ 248 := by change n ≤ 31 at hlen; omega
  have hc : env.load 0 1680 8 = BitVec.ofNat 64 n := by
    have hx := NativeRustcVmX64.Arrays.load_word (env := env) (r := 0) (o := 1680) hw.2.1
    simpa only [Array.length_toList, count_word] using hx
  have hg : whatGuard.eval env = true := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hc]
    exact (count_guard n hlen).1
  have harg {mc : MachineData} (hs : Match env (after b8 frameS) mc) :
      reg mc .rdi = loc m0 112 ∧ reg mc .rsi = rowEnv m0 1 ∧ reg mc .rdx = rowEnv m0 2 ∧
        reg mc .rcx = loc m0 1688 ∧ (reg mc .r8).toNat = n := by
    refine ⟨reg_ptr hs (by rw [after_eq run_b8]; rfl),
      reg_word hs (by rw [after_eq run_b8]; rfl) (low (32, rowEnv m0 1) (by simp)),
      reg_word hs (by rw [after_eq run_b8]; rfl) (low (16, rowEnv m0 2) (by simp)), ?_, ?_⟩
    · rw [rv hs (r := .rcx) (v := .ite whatGuard (.ptr 0 1688) (.lit 8)) (by rw [after_eq run_b8]; rfl)]
      simp only [Sym.eval, hg, ite_true]
      exact EachRow.eval_ptr0 1688
    · rw [rv hs (r := .r8) (v := .ite (.not whatGuard) (.lit 0) (.load 0 1680 8)) (by rw [after_eq run_b8]; rfl)]
      have ng : (SBool.not whatGuard).eval env = false := by change (!whatGuard.eval env) = _; simp [hg]
      simpa only [Sym.eval, ng, Bool.false_eq_true, ite_false, hc] using (count_guard n hlen).2
  refine direct_call (Sc := novelEvalStack) hl hf low (by native_decide) (infix_of b8_in_code (by simp [b8]) hp) rfl
    (after_eq run_b8 ▸ run_b8) (by rw [after_eq run_b8]; rfl) (by rw [after_eq run_b8]; native_decide) hwf hm hnov ?_ ?_ ?_
  · intro mc hs hfr _
    obtain ⟨ed, es, en, ec, er⟩ := harg hs
    unfold NovelEvalPre
    rw [ed, es, en, ec, er]
    refine ⟨hfr.stackOk hl (by native_decide), hfr.whirIn_input hl (pre_folded h) (by native_decide),
      hfr.whirIn_frame hl (by native_decide) (by change 1688 + 8 * n ≤ 2496; omega) (by native_decide),
      hfr.whirIn_frame hl (by native_decide) (by native_decide) (by native_decide), got_callee h hfr (by native_decide) (by native_decide) ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact .inr ⟨_, by simp [AllInputs], le_rfl, le_rfl⟩
    · exact .inl ⟨1688, rfl, by change 1688 + 8 * n ≤ 2496; omega⟩
    · exact .inl ⟨112, rfl, by change 112 + 32 ≤ 2496; decide⟩
  · intro mc d hs hfr hp'
    obtain ⟨ed, _, _, _, _⟩ := harg hs
    obtain ⟨_, hh, hsv⟩ := hp'
    rw [ed] at hh
    exact ⟨hsv, call_scratch hl hfr (N' := novelEvalStack) (by native_decide) (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      exact ⟨112, rfl, by native_decide, by change 112 + 32 ≤ 2448; decide⟩) hh⟩
  · intro mc d hpc hfr hlo hs hfc hsv hp' hmem
    obtain ⟨ed, es, en, ec, er⟩ := harg hs
    obtain ⟨hout, _, _⟩ := hp'
    have hf' : slice mc (rowEnv m0 1) (rowEnv m0 2) = foldedOf m0 := slice_same (same_input hl hfc (pre_folded h))
    have hread : wordSlice mc (loc m0 1688) n = whatFor mu x := by
      unfold wordSlice
      rw [NativeRustcVm.wordsOf_congr (d := m.dmem) (prefix_same hl (o := 1688) (c := 8 * n)
        (by native_decide) (by change 1688 + 8 * n ≤ 2496; omega) hmem)]
      have hw' : NativeRustcVm.WordsAt m.dmem (loc m0 1688) (whatFor mu x).toList := by
        simpa only [loc, off, NativeRustcVm.addr_add_add] using hw.2.2
      change (NativeRustcVm.wordsOf m.dmem (loc m0 1688) (whatFor mu x).size).toArray = _
      rw [← Array.length_toList, NativeRustcVm.wordsOf_of_wordsAt hw', Array.toArray_toList]
    have hcap : (rowEnv m0 2).toNat ≤ foldedCap := h.2.2.2.2.1
    rw [ed, es, en, ec, er, hf', hread, ite_eq_left hcap] at hout
    have keep (r : Reg64) (hr : calleeSaved r = true) (hreg : (after b8 frameS).reg r = some (.reg r)) :
        reg d.data r = reg m r := (hsv.1 r hr).trans (rv hs hreg)
    obtain ⟨d', pc'⟩ := d
    simp only [Nat.add_assoc, b8_next] at hpc
    change pc' = _ at hpc
    subst pc'
    exact cont d' hfr hlo ⟨(keep .rbp rfl rfl).trans hv.rbp,
      (keep .r15 rfl rfl).trans hv.r15, (keep .r12 rfl rfl).trans hv.r12,
      (keep .r13 rfl rfl).trans hv.r13, (keep .r14 rfl rfl).trans hv.r14⟩ hout

end
end NativeRustcVmX64.Whir.EachRowOfFinalLevel
