module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Count

/-! Read the pull fingerprint inputs, then accumulate the pull forms and total. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr NativeRustcVmX64.Bus
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt)

public section

abbrev FingerprintsSpec [Host] :=
  Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost

abbrev AccumulateSpec [Host] := ∀ L rows bl F SL,
  Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.AccumulateSide.entryLabel)
    (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL)

abbrev ExtendPointSpec [Host] :=
  Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63)

/-- The state before b45, with the push total and the saved PC in their first spill slots. -/
structure AtPull [Kraken.Labels] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (w : Array EW) (beta : EW) (pt tv mem : Array EW) (mf bf share : EW) (bp : Array EW) (bv : EW)
    (s : TState) (d : MachineData) : Prop where
  fr : St m0 88 d
  locals : SideMem m0 L w pt tv mem beta mf bf share d.dmem
  outputs : SideOutputs a s m0 (resultOf L w beta pt tv mem mf bf share bp bv) d.dmem
  run : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf share bp bv, s)
  regs : SideRegs m0 d
  scratch : reg d .r13 = off (reg m0 .rdx) busScratchOff
  fpPtr : reg d .rbp = loc m0 2168
  forms : FormsAt d.dmem (reg m0 .rdx) (acc0 L w beta pt tv mem share).1
  fits : FitsUpTo (acc0 L w beta pt tv mem share).1 1
  total : EWAt d.dmem (loc m0 200) (acc0 L w beta pt tv mem share).2
  pc : WordAt d.dmem (loc m0 104) (gpow (2 ^ L.logBytecode - 1)).c0

/-- The three spilled pointer arguments are shared by both fingerprint calls. -/
theorem fp_args [Kraken.Labels] {m0 d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} (hm : Match (frameEnv m0 d 7168 rest (fun _ ↦ 0) ret) S d')
    (fr : St m0 48 d') (hw : Wrote 0 fargWords S)
    (h0 : reg d' .rdi = loc m0 2168) (h1 : reg d' .rsi = loc m0 3832)
    (h2 : reg d' .rdx = loc m0 2000) (h3 : reg d' .rcx = loc m0 2096)
    (h4 : reg d' .r8 = loc m0 2120) (h5 : reg d' .r9 = loc m0 2072) : FpArgs m0 d' := by
  have sa {i o : Nat} (hi : (48 + (8 + 8*i), .ptr 0 o) ∈ fargWords) (hL : 48 + (8 + 8*i) + 8 ≤ 7176) :
      stackArg d' i = loc m0 o :=
    stackArg_at fr.frame.sp (write_loc (w := UInt64.ofBitVec (loc m0 o)) hm hL (hw.find hi) (eval_loc _))
  exact ⟨h0, h1, h2, h3, h4, h5, sa (by decide) (by decide),
    sa (by decide) (by decide), sa (by decide) (by decide)⟩

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

/-- The push and pull accumulations differ only in which layout, fingerprints and tree they receive. -/
theorem active_acc (h : VerifyBusBalancePre a s0 L m0) (hacc : AccumulateSpec)
    {d : MachineData} {ret : BitVec 64} {S : SState} {st : MachineState} {next : Int64}
    (hm : Match (frameEnv m0 d 7168 [] (fun _ ↦ 0) ret) S st.data)
    (fr : St m0 0 st.data) (hpc : st.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.AccumulateSide.entryLabel ∧
      retOf st.data = next)
    {side ol : Nat} (hside : side < 3) {it : NativeRustcVm.Data.Item}
    (hit : it.bytes = (sideBlocks side).flatMap NativeRustcVm.Data.Block.bytes)
    (hol : 88 ≤ ol) (hol' : ol + 968 ≤ 7120)
    {SL : BusLayoutW} (hSL : BusLayoutWAt st.data.dmem (loc m0 ol) SL)
    (hSz : SL.tables.size = (sideBlocks side).length)
    {F : Array (Array FormW)} (hF : FormsAt st.data.dmem (reg m0 .rdx) F) (hFit : FitsUpTo F side)
    {p : Sym} (hw : Wrote 0 (accWords ol (2240 + 24*side) p) S)
    {w pt tv mem fps : Array EW} {beta mf bf share : EW}
    (A : SideMem m0 L w pt tv mem beta mf bf share st.data.dmem)
    (Aold : SideMem m0 L w pt tv mem beta mf bf share d.dmem)
    (H : SideRegs m0 d) (hFp : reg d .rbp = loc m0 2168)
    (hPt : p.eval (frameEnv m0 d 7168 [] (fun _ ↦ 0) ret) = loc m0 2320)
    (fpsAt : EWsAt st.data.dmem (loc m0 2168) fps.toList) (szFp : fps.size = 3)
    (x0 : reg st.data .rdi = loc m0 192) (x1 : reg st.data .rsi = reg m0 .rdx)
    (x2 : reg st.data .rdx = off (reg m0 .rdx) busScratchOff)
    (x3 : (reg st.data .rcx).toNat = side) (x4 : reg st.data .r8 = rodataAddr it)
    (x5 : (reg st.data .r9).toNat = (sideBlocks side).length)
    (cont : ∀ m2, St m0 8 m2 →
      OptEWAt m2.dmem (loc m0 192) (some (accumulateSide F side (sideOf L side) SL fps w beta pt (tv.getD side 0)).2) →
      FormsAt m2.dmem (reg m0 .rdx) (accumulateSide F side (sideOf L side) SL fps w beta pt (tv.getD side 0)).1 →
      FitsUpTo (accumulateSide F side (sideOf L side) SL fps w beta pt (tv.getD side 0)).1 (side + 1) →
      NativeRustcVm.SameOutside st.data.dmem m2.dmem (fun q ↦
        NativeRustcVm.InRange (stackBelow st.data accumulateSideStack) accumulateSideStack q ∨ AccWrites m0 192 q) →
      Kept st.data.dmem m2.dmem →
      (∀ r, calleeSaved r = true → m2.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m2, next⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) st := by
  have sa {i : Nat} {v : Sym} {x : UInt64} (hI : (8 + 8*i, v) ∈ accWords ol (2240 + 24*side) p)
      (hL : 8 + 8*i + 8 ≤ 7176) (he : v.eval (frameEnv m0 d 7168 [] (fun _ ↦ 0) ret) = x.toBitVec) :
      stackArg st.data i = x.toBitVec := stackArg_at fr.frame.sp (by
    simp only [Nat.zero_add]
    exact write_loc hm hL (hw.find hI) he)
  have a0 : stackArg st.data 0 = reg m0 .rsi := sa (v := .reg .r14) (x := UInt64.ofBitVec (reg m0 .rsi))
    (by simp [accWords]) (by decide) H.layout
  have a1 : stackArg st.data 1 = loc m0 ol := sa (v := .ptr 0 ol) (x := UInt64.ofBitVec (loc m0 ol))
    (by simp [accWords]) (by decide) (eval_loc _)
  have a2 : stackArg st.data 2 = loc m0 2168 := sa (v := .reg .rbp) (x := UInt64.ofBitVec (loc m0 2168))
    (by simp [accWords]) (by decide) hFp
  have a3 : stackArg st.data 3 = 3 := sa (v := .lit 3) (x := 3) (by simp [accWords]) (by decide) rfl
  have a4 : stackArg st.data 4 = loc m0 3832 := sa (v := .reg .rbx) (x := UInt64.ofBitVec (loc m0 3832))
    (by simp [accWords]) (by decide) H.weights
  have a5 : stackArg st.data 5 = 16 := sa (v := .lit 16) (x := 16) (by simp [accWords]) (by decide) rfl
  have a6 : stackArg st.data 6 = loc m0 2144 := sa (v := .ptr 0 2144) (x := UInt64.ofBitVec (loc m0 2144))
    (by simp [accWords]) (by decide) (eval_loc _)
  have a7 : stackArg st.data 7 = loc m0 2320 := sa (v := p) (x := UInt64.ofBitVec (loc m0 2320))
    (by simp [accWords]) (by decide) hPt
  have a8 : (stackArg st.data 8).toNat = pt.size :=
    (congrArg BitVec.toNat (sa (i := 8) (v := .load 0 184 8) (x := pt.size.toUInt64) (by simp [accWords])
      (by decide) (load_loc Aold.pointLen))).trans (point_len_nat A.pointSize)
  have a9 : stackArg st.data 9 = loc m0 (2240 + 24 * side) := sa (v := .ptr 0 (2240 + 24 * side))
    (x := UInt64.ofBitVec (loc m0 (2240 + 24 * side))) (by simp [accWords]) (by decide) (eval_loc _)
  refine accCall h hacc fr hpc hside hit (by decide) (by decide) hol hol' hSL hSz hF hFit x0 x1 x2 x3 x4 x5
    a0 a1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cont
  · intro _
    rw [a2, a3]
    exact accLocalIn h fr (by decide) (by decide)
  · rw [a4, a5]; exact accLocalIn h fr (by decide) (by decide)
  · rw [a6]; exact accLocalIn h fr (by decide) (by decide)
  · rw [a7, a8]; exact accLocalIn h fr (by decide) (by have := A.pointSize; omega)
  · rw [a8]; exact Nat.lt_succ_of_le A.pointSize
  · rw [a9]; exact accLocalIn h fr (by omega) (by omega)
  · rw [a2, a3]
    have he := NativeRustcVm.ewsOf_of_ewsAt fpsAt
    rw [Array.length_toList, szFp] at he
    change (NativeRustcVm.ewsOf st.data.dmem (loc m0 2168) 3).toArray = fps
    rw [he, Array.toArray_toList]
  · rw [a4]; exact slice_at (by rw [a5]; exact A.weightsSize.symm) A.weights
  · rw [a6]; exact NativeRustcVm.ewOf_of_ewAt A.betaAt
  · rw [a7]; exact slice_at a8 A.point
  · rw [a9]; exact NativeRustcVm.ewOf_of_ewAt (side_tree A hside)

private theorem pull_acc (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hacc : AccumulateSpec) (hext : ExtendPointSpec)
    {d : MachineData} {w pt tv mem bp : Array EW} {beta mf bf share bv : EW} {s : TState}
    (fr : St m0 56 d) (A : SideMem m0 L w pt tv mem beta mf bf share d.dmem)
    (hout : SideOutputs a s m0 (resultOf L w beta pt tv mem mf bf share bp bv) d.dmem)
    (hrun : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf share bp bv, s))
    (H : SideRegs m0 d) (hFp : reg d .rbp = loc m0 2168) (hSc : reg d .r13 = off (reg m0 .rdx) busScratchOff)
    (hf : FormsAt d.dmem (reg m0 .rdx) (acc0 L w beta pt tv mem share).1)
    (hi : FitsUpTo (acc0 L w beta pt tv mem share).1 1)
    (hT : EWAt d.dmem (loc m0 1880) (acc0 L w beta pt tv mem share).2)
    (hfP : EWsAt d.dmem (loc m0 2168)
      (fingerprints w mem (pt.extract 0 L.logMemory) (pt.extract 0 L.logBytecode) share
        (gpow (2 ^ L.logBytecode - 1)) mf bf).toList) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b46Offset)⟩ := by
  have hS := pre_stack h
  let E := frameEnv m0 d 7168 [] (fun _ ↦ 0) (Host.addrOf (k + b46Offset + b46.length)).toBitVec
  have hwf : E.WF := wf0 h fr.frame.kept
  refine exec_then (infix_of b46_in_code (by simp [b46]) hp) exit_b46 hwf (fun _ _ ↦ rfl)
    (match_fS fr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hwr⟩ := ok_b46
  have hfr : St m0 0 st.data := fr.blk hS hwf hm hmid (fun _ ↦ wr0 hS hW (by decide))
  have hs := NativeRustcVm.SameOutside.mono (blk_same hS hwf hm hW (by decide)) fun _ ↦ frame_stack hS
  have hk : KeepIv (sideIv ++ [(1880, 1904), (2168, 2240)]) m0 d.dmem st.data.dmem :=
    keepIv_block hwf hm (writesIn_of_mid hmid) hW.reg0 (by decide) (by decide)
  have A' := A.of_keep (keep_side_append hk)
  have hout' := stack_outputs h hout (hm.kept hwf) hs
  have hf' := forms_stack h hf hs
  have hT' : EWAt st.data.dmem (loc m0 1880) (acc0 L w beta pt tv mem share).2 :=
    EWAt.of_same hT (hk.sameIn (by decide : (1880, 1904) ∈ sideIv ++ [(1880, 1904), (2168, 2240)])
      (by decide) (by decide)) (le_refl 24)
  have hfp' := NativeRustcVm.Tables.EWsAt.of_same hfP
    (hk.sameIn (n := 72) (by decide : (2168, 2240) ∈ sideIv ++ [(1880, 1904), (2168, 2240)])
      (by decide) (by decide)) (Nat.le_refl 72)
  have hpc' : st.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.AccumulateSide.entryLabel ∧
      retOf st.data = Host.addrOf (k + b47Offset) := by
    change st.pc = _ ∧ retOf st.data = Host.addrOf (k + b46Offset + b46.length) at hpc
    rwa [Nat.add_assoc, show b46Offset + b46.length = b47Offset by decide +kernel] at hpc
  have hsz : (pullL L).tables.size = (sideBlocks 1).length := by
    obtain ⟨rows, _, _, _, hbb⟩ := (pre_lay h).rows
    rw [busLayout_tables_size, show L.pull = sideOf L 1 from rfl, ← sideOf_eq hbb 1,
      List.size_toArray, List.length_map]
  refine active_acc h hacc hm hfr hpc' (side := 1) (by decide) (it := .pullBlocks) rfl (by decide) (by decide)
    A'.pullLayout hsz hf' hi hwr A' A H hFp (load_loc A.pointPtr) hfp' rfl
    ((hm.regs .rdi _ rfl).trans (eval_loc _)) ((hm.regs .rsi _ rfl).trans (load_loc A.busPtr))
    ((hm.regs .rdx _ rfl).trans hSc) (congrArg BitVec.toNat (hm.regs .rcx (Sym.lit 1) rfl))
    (hm.regs .r8 (Sym.label (NativeRustcVmX64.itemLabel .pullBlocks)) rfl)
    (congrArg BitVec.toNat (hm.regs .r9 (Sym.lit 56) rfl)) fun m fm ho hF ht hsame hke hregs ↦ ?_
  change OptEWAt m.dmem (loc m0 192) (some (acc1 L w beta pt tv mem mf bf share).2) at ho
  change FormsAt m.dmem (reg m0 .rdx) (acc1 L w beta pt tv mem mf bf share).1 at hF
  change FitsUpTo (acc1 L w beta pt tv mem mf bf share).1 2 at ht
  have hk' := keep_acc_call h hfr.frame.sp (by decide : 192 + 32 ≤ 7168) hsame
    (ivs := sideIv ++ [(1880, 1904)]) (by decide) (by decide) (by decide)
  have A'' := A'.of_keep (keep_side_append hk')
  have hout'' := acc_outputs h hfr.frame.sp (by decide) hout' hke hsame
  have hT'' : EWAt m.dmem (loc m0 1880) (acc0 L w beta pt tv mem share).2 :=
    EWAt.of_same hT' (hk'.sameIn (by decide : (1880, 1904) ∈ sideIv ++ [(1880, 1904)])
      (by decide) (by decide)) (le_refl 24)
  have hl : reg m .r14 = reg m0 .rsi := (hregs .r14 rfl).trans ((hm.regs .r14 _ rfl).trans H.layout)
  have hc : reg m .r13 = off (reg m0 .rdx) busScratchOff :=
    (hregs .r13 rfl).trans ((hm.regs .r13 _ rfl).trans hSc)
  refine side_test hp h b47_in_code (by simp [b47]) (next := b48Offset) (by decide +kernel) exit_b47 ok_b47
    fm (tag8_false ho.1) fun m' fm' hd hregs' ↦ ?_
  exact count_spec hp h hacc hext ⟨fm', hd.symm ▸ A'', hd.symm ▸ hout'', hrun,
    (hregs' .r14 (by simp [nsp])).trans hl, (hregs' .r13 (by simp [nsp])).trans hc, hd.symm ▸ hF, ht,
    hd.symm ▸ hT'', hd.symm ▸ (by have he := ho.2; rw [off_off] at he; exact he)⟩

/-- Save the push total, prepare the pull fingerprint constants, and call fingerprints. -/
theorem pull_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hfs : FingerprintsSpec) (hacc : AccumulateSpec) (hext : ExtendPointSpec)
    {d : MachineData} {w pt tv mem bp : Array EW} {beta mf bf share bv : EW} {s : TState}
    (hi : AtPull a s0 L m0 w beta pt tv mem mf bf share bp bv s d) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b45Offset)⟩ := by
  have hS := pre_stack h
  let E := frameEnv m0 d 7168 [] (fun _ ↦ 0) (Host.addrOf (k + b45Offset + b45.length)).toBitVec
  have hwf : E.WF := wf0 h hi.fr.frame.kept
  refine exec_then (infix_of b45_in_code (by simp [b45]) hp) exit_b45 hwf (fun _ _ ↦ rfl)
    (match_fS hi.fr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hMiss, hwr⟩ := ok_b45
  have hf : St m0 48 st.data := hi.fr.blk hS hwf hm hmid (fun _ ↦ wr0 hS hW (by decide))
  have hs := NativeRustcVm.SameOutside.mono (blk_same hS hwf hm hW (by decide)) fun _ ↦ frame_stack hS
  have hK := keepIv_block' hwf hm (writesIn_of_mid hmid) (by decide) hMiss
  have A := hi.locals.of_keep (keep_side_append hK)
  have hout := stack_outputs h hi.outputs (hm.kept hwf) hs
  have hF := forms_stack h hi.forms hs
  have htotal : EWAt st.data.dmem (loc m0 1880) (acc0 L w beta pt tv mem share).2 :=
    copy_ew hm rfl (by decide) (fun p hp ↦ hwr p (List.mem_append_right _ hp)) hi.total
  have ar := fp_args hm hf (fun p hq ↦ hwr p (List.mem_append_left _ (List.mem_append_left _ hq)))
    ((hm.regs .rdi _ rfl).trans hi.fpPtr) ((hm.regs .rsi _ rfl).trans hi.regs.weights)
    ((hm.regs .rdx _ rfl).trans (eval_loc _)) ((hm.regs .rcx _ rfl).trans (eval_loc _))
    ((hm.regs .r8 _ rfl).trans (eval_loc _)) ((hm.regs .r9 _ rfl).trans (eval_loc _))
  have pb {o : Nat} {v : Sym} {x : UInt64} (hI : (o,v) ∈ pullConstWords) (hL : o + 8 ≤ 7176)
      (he : v.eval E = x.toBitVec) : WordAt st.data.dmem (loc m0 o) x :=
    write_loc hm hL (hwr.find (List.mem_append_left _ (List.mem_append_right _ hI))) he
  have hpcV : EWAt st.data.dmem (loc m0 112) (gpow (2 ^ L.logBytecode - 1)) := by
    refine NativeRustcVm.ewAt_iff.mpr ⟨pb (v := .load 0 104 8) (by decide) (by decide) (load_loc hi.pc), ?_, ?_⟩
    · rw [off_add (i := 8)]
      exact pb (v := .lit 0) (by decide) (by decide) rfl
    · rw [off_add (i := 16)]
      exact pb (v := .lit 0) (by decide) (by decide) rfl
  have hx : EWAt st.data.dmem (loc m0 136) mf :=
    copy_ew hm rfl (by decide) (fun p hq ↦ hwr p (List.mem_append_left _ (List.mem_append_right _ (by
      simp only [pullConstWords, totalCopy, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      tauto)))) hi.locals.memoryCount
  have hy : EWAt st.data.dmem (loc m0 160) bf :=
    copy_ew hm rfl (by decide) (fun p hq ↦ hwr p (List.mem_append_left _ (List.mem_append_right _ (by
      simp only [pullConstWords, totalCopy, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      tauto)))) hi.locals.bytecodeCount
  have hpc' : st.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.Fingerprints.entryLabel ∧
      retOf st.data = Host.addrOf (k + b46Offset) := by
    change st.pc = _ ∧ retOf st.data = Host.addrOf (k + b45Offset + b45.length) at hpc
    rwa [Nat.add_assoc, show b45Offset + b45.length = b46Offset by decide +kernel] at hpc
  refine fpCall h hfs hf hpc' ar fun m fm hpost hsame hk hregs ↦ ?_
  have hu := local_call_stack h hf.frame.sp (by decide) (by decide) (by decide) hsame
  have hk' := keep_local_call h hf.frame.sp (by decide) (by decide) (by decide) hsame
    (ivs := sideIv ++ [(1880, 1904)]) (by decide) (by decide) (by decide)
  have hT : EWAt m.dmem (loc m0 1880) (acc0 L w beta pt tv mem share).2 :=
    EWAt.of_same htotal (hk'.sameIn (by decide : (1880, 1904) ∈ sideIv ++ [(1880, 1904)])
      (by decide) (by decide)) (le_refl 24)
  have H := (show SideRegs m0 st.data from
    ⟨(hm.regs .rbx _ rfl).trans hi.regs.weights, (hm.regs .r12 _ rfl).trans hi.regs.point,
      (hm.regs .r14 _ rfl).trans hi.regs.layout⟩).call hregs
  exact pull_acc hp h hacc hext fm (A.of_keep (keep_side_append hk')) (stack_outputs h hout hk hu) hi.run H
    ((hregs .rbp rfl).trans ((hm.regs .rbp _ rfl).trans hi.fpPtr))
    ((hregs .r13 rfl).trans ((hm.regs .r13 _ rfl).trans hi.scratch)) (forms_stack h hF hu) hi.fits hT
    (fp_model A ar hpost hpcV hx hy)

end

end NativeRustcVmX64.Bus.VerifyBusBalance
