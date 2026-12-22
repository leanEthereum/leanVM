module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Acc
public import NativeRustcVmX64.Bus.VerifyBusBalance.FpExec
public import NativeRustcVmX64.Bus.VerifyBusBalance.Keep
public import NativeRustcVmX64.Bus.VerifyBusBalance.Share
public import NativeRustcVmX64.Bus.VerifyBusBalance.PushPre

/-! # The bytecode value and generator indices in `verify_bus_balance`

The first block writes the bytecode value to `BusW`. Each index evaluation takes a fresh
24-byte generator-power slot at frame offset 112 and returns its cubic value elsewhere.
-/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt ewOf)
open NativeRustcVmX64.Arrays (ewAt_of_writes ewOf_loads eval_load)
open NativeRustcVmX64.Bus

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData}

/-- The two index calls use the same generator slot but different result slots. -/
theorem indexCall (h : VerifyBusBalancePre a s0 L m0)
    (himf : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (fr : St m0 80 st.data)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.IndexMleFrom.entryLabel ∧ retOf st.data = next)
    {o j : Nat} (ho : 136 ≤ o) (ho' : o + 24 ≤ 2320) {pt : Array EW} (hp : pt.size ≤ 63)
    (hPt : EWsAt st.data.dmem (loc m0 2320) pt.toList)
    (hgen : EWAt st.data.dmem (loc m0 112) (EW.ofK 2))
    (x0 : reg st.data .rdi = loc m0 o) (x1 : reg st.data .rsi = loc m0 112)
    (x2 : reg st.data .rdx = loc m0 2320) (x3 : reg st.data .rcx = (min j pt.size).toUInt64.toBitVec)
    (cont : ∀ m2, St m0 88 m2 →
      EWAt m2.dmem (loc m0 o) (indexMleFrom (EW.ofK 2) (pt.extract 0 j)) →
      NativeRustcVm.SameOutside st.data.dmem m2.dmem (fun q ↦ NativeRustcVm.InRange (stackBelow st.data indexMleFromStack) indexMleFromStack q ∨
        NativeRustcVm.InRange (loc m0 o) 24 q ∨ NativeRustcVm.InRange (loc m0 112) 24 q) →
      Kept st.data.dmem m2.dmem →
      (∀ r, calleeSaved r = true → m2.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have hle : 7168 - 80 + indexMleFromStack ≤ NN := le_index
  have hn : (min j pt.size).toUInt64.toBitVec.toNat = min j pt.size := toNat_u64 (by omega)
  have iO := cal_localIn h fr (j := o) (n := 24) (by decide) hle (by omega) (by omega)
  have iG := cal_localIn h fr (j := 112) (n := 24) (by decide) hle (by decide) (by decide)
  have iP := cal_localIn h fr (j := 2320) (n := 24 * min j pt.size) (by decide) hle
    (by decide) (by omega)
  refine callF h (c := 80) (Nc := indexMleFromStack) (lo := 0) (len := o + 24)
    (X := fun q ↦ NativeRustcVm.InRange (loc m0 o) 24 q ∨ NativeRustcVm.InRange (loc m0 112) 24 q)
    (by decide) hle (by omega) ?_ himf fr hpc ?_ ?_ ?_
  · intro q hq
    have hwrap := NativeRustcVm.NoWrap.mono (frame_noWrap hS N_ge) (show o + 24 ≤ 7176 by omega)
    rcases hq with hq | hq
    · exact .inr (by simpa only [loc, off_zero] using inRange_of_off hwrap (o := o) (l := 24) (by omega) hq)
    · exact .inr (by simpa only [loc, off_zero] using inRange_of_off hwrap (o := 112) (l := 24) (by omega) hq)
  · unfold IndexMleFromPre SliceOk EWResultOk EWResultApart
    rw [x0, x1, x2, x3, hn]
    exact ⟨cal_stack h fr (by decide) hle, iP, iO,
      loc_apart hS (by omega) (by omega) (.inl ho'), iG.1, iG.2,
      loc_apart hS (by omega) (by decide) (.inr ho), loc_apart hS (by decide) (by omega) (.inl (by decide))⟩
  · intro d hd
    refine ⟨NativeRustcVm.SameOutside.mono hd.2.1 (fun _ hq ↦ ?_), hd.2.2⟩
    rcases hq with hq | hq | hq
    · exact .inr (.inl (x0 ▸ hq))
    · exact .inr (.inr (x1 ▸ hq))
    · exact .inl hq
  · intro d fr' hpost hw hsv
    have hv := hpost.1
    rw [x0, x1, x2, x3, NativeRustcVm.ewOf_of_ewAt hgen, localSlice hPt hp] at hv
    exact cont d fr' hv hw hpost.2.2.2 hsv

/- The immutable data and lengths needed throughout the three blocks. -/
private abbrev fpIv : List (Nat × Nat) := coreIv ++ [(88, 112), (184, 272), (1952, 2096)]
private abbrev fpIvM : List (Nat × Nat) := fpIv ++ [(2096, 2120)]
private abbrev fpIvB : List (Nat × Nat) := fpIvM ++ [(2120, 2144)]

omit [Host] in
private theorem fpMemKeep {w pt tv mem : Array EW} {beta mf bf share bv : EW} {d d' : Mem 64}
    (hm : FpMem m0 L w pt tv mem beta mf bf share bv d) (hk : KeepIv fpIv m0 d d') :
    FpMem m0 L w pt tv mem beta mf bf share bv d' := by
  have hr {o n : Nat} (h1 : 88 ≤ o) (h2 : o + n ≤ 112) : Same d d' (loc m0 o) n :=
    hk.sameIn (by decide : (88, 112) ∈ fpIv) h1 h2
  have hm' {o n : Nat} (h1 : 184 ≤ o) (h2 : o + n ≤ 272) : Same d d' (loc m0 o) n :=
    hk.sameIn (by decide : (184, 272) ∈ fpIv) h1 h2
  have he {o n : Nat} (h1 : 1952 ≤ o) (h2 : o + n ≤ 2096) : Same d d' (loc m0 o) n :=
    hk.sameIn (by decide : (1952, 2096) ∈ fpIv) h1 h2
  refine ⟨hm.toClaimCore.keep (fun j ⟨iv, hiv, hj⟩ ↦ hk j ⟨iv, List.mem_append_left _ hiv, hj⟩),
    WordAt.of_same hm.w88 (hr (by decide) (by decide)) le_rfl,
    WordAt.of_same hm.w104 (hr (by decide) (by decide)) le_rfl,
    WordAt.of_same hm.w184 (hm' (by decide) (by decide)) le_rfl,
    NativeRustcVm.Tables.EWsAt.of_same hm.memory (he (n := 72) (by decide) (by decide))
      (by rw [Array.length_toList, hm.msz]), hm.msz,
    EWAt.of_same hm.mfAt (hm' (by decide) (by decide)) le_rfl,
    EWAt.of_same hm.bfAt (hm' (by decide) (by decide)) le_rfl,
    EWAt.of_same hm.shareAt (he (by decide) (by decide)) le_rfl,
    EWAt.of_same hm.bvAt (he (by decide) (by decide)) le_rfl⟩

omit [Host] in
private theorem fpIvPrefix {d d' : Mem 64} {xs ys : List (Nat × Nat)} (h : KeepIv (xs ++ ys) m0 d d') :
    KeepIv xs m0 d d' :=
  fun j ⟨p, hp, hj⟩ ↦ h j ⟨p, List.mem_append_left _ hp, hj⟩

private theorem seedWritten {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} (hm : Match (frameEnv m0 d 7168 rest (fun _ ↦ 0) ret) S d')
    (hw : Wrote 0 [(112, .lit 2), (120, .lit 0), (128, .lit 0)] S) :
    EWAt d'.dmem (loc m0 112) (EW.ofK 2) :=
  ewAt_of_writes hm (r := 0) (o := 112) (sz := 7176) (b := fb m0) (u := .lit 2) (v := .lit 0) (w := .lit 0) rfl (by decide)
    (hw.find (by decide)) (hw.find (by decide)) (hw.find (by decide))

omit [Host] in
private theorem keepIndex {st d' : MachineData} {o : Nat} {ivs : List (Nat × Nat)}
    (hS : StackOk m0 NN) (hsp : rspOf st = loc m0 80) (ho : o + 24 ≤ 7168)
    (hs : NativeRustcVm.SameOutside st.dmem d'.dmem (fun q ↦ NativeRustcVm.InRange (stackBelow st indexMleFromStack) indexMleFromStack q ∨
      NativeRustcVm.InRange (loc m0 o) 24 q ∨ NativeRustcVm.InRange (loc m0 112) 24 q))
    (hhi : ivs.all (fun p ↦ decide (p.2 ≤ 7168)) = true)
    (hlo : ivs.all (fun p ↦ decide (80 ≤ p.1)) = true)
    (hR : ivs.all (fun p ↦ decide (p.2 ≤ o) || decide (o + 24 ≤ p.1)) = true)
    (hG : ivs.all (fun p ↦ decide (p.2 ≤ 112) || decide (112 + 24 ≤ p.1)) = true) :
    KeepIv ivs m0 st.dmem d'.dmem := by
  refine keepIv_call hS hsp (by decide) le_index hs hhi hlo fun j hj hq ↦ ?_
  have hn := inIv_lt hhi hj
  rcases hq with hq | hq
  · have hh := inR_loc hS (by omega) hq
    rw [loc_toNat hS (by omega)] at hh
    rcases inIv_apart hR hj <;> omega
  · have hh := inR_loc hS (by decide) hq
    rw [loc_toNat hS (by omega)] at hh
    rcases inIv_apart hG hj <;> omega

private theorem outputsAfterIndex {s : TState} {res : BusResultW} {st d' : MachineData} {o : Nat}
    (h : VerifyBusBalancePre a s0 L m0) (A : SideOutputs a s m0 res st.dmem)
    (hsp : rspOf st = loc m0 80) (ho : o + 24 ≤ 7168) (hk : Kept st.dmem d'.dmem)
    (hs : NativeRustcVm.SameOutside st.dmem d'.dmem (fun q ↦ NativeRustcVm.InRange (stackBelow st indexMleFromStack) indexMleFromStack q ∨
      NativeRustcVm.InRange (loc m0 o) 24 q ∨ NativeRustcVm.InRange (loc m0 112) 24 q)) : SideOutputs a s m0 res d'.dmem :=
  A.keep h hk hs fun _ hq ↦ .inl (hq.elim
    (callee_stack (pre_stack h) hsp (by decide) le_index)
    (fun hq ↦ hq.elim (loc_stack (pre_stack h) ho) (loc_stack (pre_stack h) (by decide))))

private theorem keepBytecodePoint {d d' : Mem 64} {bp : Array EW}
    (h : VerifyBusBalancePre a s0 L m0)
    (hb : NativeRustcVm.BufEWAt d (off (reg m0 .rdx) busBytecodePointOff) bytecodePointCap bp.toList)
    (hs : NativeRustcVm.SameOutside d d' (fun q ↦ NativeRustcVm.InRange (fb m0) 7168 q ∨ NativeRustcVm.InRange (off (reg m0 .rdx) 145624) 24 q)) :
    NativeRustcVm.BufEWAt d' (off (reg m0 .rdx) busBytecodePointOff) bytecodePointCap bp.toList := by
  have hbus := pre_bus h
  have hbn : (reg m0 .rdx).toNat + 153560 ≤ 2 ^ 64 := by rw [← busBytes_eq]; exact hbus.2.1
  have hV : (off (reg m0 .rdx) 145624).toNat = (reg m0 .rdx).toNat + 145624 := toNat_off (by omega)
  have hVn : NativeRustcVm.NoWrap (off (reg m0 .rdx) 145624) 24 := by
    unfold NativeRustcVm.NoWrap
    rw [hV]
    omega
  apply NativeRustcVm.Layout.BufEWAt.of_same hb (n := 1616) ?_ (by decide)
  rw [busBytecodePointOff_eq]
  refine Same.of_sameOutside hs fun j hj hq ↦ ?_
  rw [off_add] at hq
  rcases hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange_add hbus.2.2.2.2.1 hbus.2.1
      (noWrap_stackBelow (pre_stack h)) (i := 144008 + j) (by rw [busBytes_eq]; omega)
      (inRange_mono (frame_stack (pre_stack h) hq) (by omega))
  · rw [inRange_toNat hVn, hV, toNat_off (by omega)] at hq
    omega

private theorem copyBytecodeValue {d d' : MachineData} {ret : BitVec 64} {v : EW}
    (hm : Match (frameEnv m0 d 7168 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0) ret)
      (after b39 fpBusS) d') (hv : EWAt d.dmem (loc m0 1952) v)
    (hw : Wrote 1 [(145624, .load 0 1952 8), (145632, .load 0 1960 8), (145640, .load 0 1968 8)]
      (after b39 fpBusS)) : EWAt d'.dmem (off (reg m0 .rdx) busBytecodeValueOff) v := by
  rw [busBytecodeValueOff_eq]
  have hW := ewAt_of_writes hm (r := 1) (o := 145624) (sz := busBytes)
    (u := .load 0 1952 8) (v := .load 0 1960 8) (w := .load 0 1968 8) rfl
    (by rw [busBytes_eq]; decide)
    (hw.find (by decide)) (hw.find (by decide)) (hw.find (by decide))
  have he := ewOf_loads (frameEnv m0 d 7168 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0) ret) 0 1952
  change ewOf d.dmem (loc m0 1952) = _ at he
  simp only [eval_load] at hW
  rw [← he, NativeRustcVm.ewOf_of_ewAt hv] at hW
  exact hW

/-- Store the bytecode value, evaluate both index polynomials, and compute the final PC. -/
theorem fp_spec {k : Nat} (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (himf : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    (hkp : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kpow.entryLabel) KpowPre KpowPost)
    {w pt tv mem : Array EW} {beta mf bf share : EW} {bp : Array EW} {bv : EW} {s : TState} {d : MachineData}
    (A : AtFp a s0 L m0 w pt tv mem beta mf bf share bp bv s d)
    (cont : ∀ d', AtPush a s0 L m0 w beta pt tv mem mf bf share bp bv s d' →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d', Host.addrOf (k + b42Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b39Offset)⟩ := by
  have hS := pre_stack h
  have hbn := (pre_bus h).2.1
  have hbcap : 145648 ≤ busBytes := by rw [busBytes_eq]; decide
  -- Save the bytecode value and call `index_mle_from` for the memory prefix.
  have ret39 : k + b39Offset + b39.length = k + b40Offset := by rw [Nat.add_assoc, b39_next]
  have hwf39 := wfBus h A.fr.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b39Offset + b39.length)).toBitVec)
  refine exec_then (infix_of b39_in_code (by simp [b39]) hp) fpExit39 hwf39 (fun _ _ ↦ rfl)
    (match_sideBus A.fr A.memAt.wordBus) fun st39 hm39 hp39 ↦ ?_
  obtain ⟨hm, hw, hg, hb, hdi, hsi, hdx, hcx, h12, h13, hk⟩ := fpOk39
  have wp (q) (hq : Written
      (frameEnv m0 d 7168 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0)
        (Host.addrOf (k + b39Offset + b39.length)).toBitVec) (after b39 fpBusS) q) :
      NativeRustcVm.InRange (fb m0) 7168 q ∨ NativeRustcVm.InRange (off (reg m0 .rdx) 145624) 24 q :=
    written_fb1_iv hS N_ge
      (fun z hz ↦ (hw z hz).elim (fun hz ↦ .inl ⟨hz.1, by have := hz.2.2; omega⟩) .inr) hbcap hbn hq
  have fr39 := A.fr.blk hS hwf39 hm39 hm fun q hq ↦ (wp q hq).elim .inl
    (fun hq ↦ .inr (.inr (.inl (inRange_of_off hbn hbcap hq))))
  have hs39 : NativeRustcVm.SameOutside d.dmem st39.data.dmem
      (fun q ↦ NativeRustcVm.InRange (fb m0) 7168 q ∨ NativeRustcVm.InRange (off (reg m0 .rdx) 145624) 24 q) :=
    fun q hq ↦ hm39.get?_mem0 hwf39 (fun hwq ↦ hq (wp q hwq))
  have htc := tc_keep h (hm39.kept hwf39) hs39 (fun _ hq ↦ hq.elim
    (fun hq ↦ .inl (frame_stack hS hq))
    (fun hq ↦ .inr (inRange_of_off hbn hbcap hq))) A.ts A.cl
  have outs39 : SideOutputs a s m0 (resultOf L w beta pt tv mem mf bf share bp bv) st39.data.dmem :=
    ⟨htc.1, htc.2, ⟨keepBytecodePoint h A.bpAt hs39, copyBytecodeValue hm39 A.memAt.bvAt hb⟩⟩
  have mem39 := fpMemKeep A.memAt
    (keepIv_block' hwf39 hm39 (writesIn_of_mid hm) (by decide) (by decide +kernel))
  have rd39 : reg st39.data .rdx = loc m0 2320 := by
    change st39.data.regs.get64 .rdx = _
    rw [hm39.regs .rdx _ hdx, eval_load, load_loc A.memAt.w88]
  have rp39 : reg st39.data .r12 = loc m0 2320 := by
    change st39.data.regs.get64 .r12 = _
    rw [hm39.regs .r12 _ h12, eval_load, load_loc A.memAt.w88]
  have regs39 : SideRegs m0 st39.data :=
    ⟨(hk.reg hm39 (r := .rbx) (by simp)).trans A.rbx, rp39,
      (hk.reg hm39 (r := .r14) (by simp)).trans A.r14⟩
  have bus39 : reg st39.data .r13 = reg m0 .rdx := by
    change st39.data.regs.get64 .r13 = _
    rw [hm39.regs .r13 _ h13, eval_load, load_loc A.memAt.wordBus]
  have bp39 : reg st39.data .rbp = L.logBytecode.toUInt64.toBitVec :=
    (hk.reg hm39 (r := .rbp) (by simp)).trans A.rbp
  have pc39 : st39.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.IndexMleFrom.entryLabel ∧
      retOf st39.data = Host.addrOf (k + b40Offset) := by
    rw [← ret39]; exact hp39
  refine indexCall h himf fr39 pc39 (o := 2096) (j := L.logMemory) (by decide) (by decide)
    mem39.psz mem39.ptAt (seedWritten hm39 hg) (hm39.regs .rdi _ hdi |>.trans (eval_loc _))
    (hm39.regs .rsi _ hsi |>.trans (eval_loc _)) rd39 ((hm39.regs .rcx _ hcx).trans A.r15)
    fun d40 fr40 ml hch40 hk40 hsv40 ↦ ?_
  have mem40 := fpMemKeep mem39
    (keepIndex hS fr39.frame.sp (by decide) hch40 (by decide) (by decide) (by decide) (by decide))
  have outs40 := outputsAfterIndex h outs39 fr39.frame.sp (by decide) hk40 hch40
  have regs40 := regs39.call hsv40
  have bus40 := (hsv40 .r13 rfl).trans bus39
  have bp40 := (hsv40 .rbp rfl).trans bp39
  -- Reload the generator and evaluate the bytecode prefix.
  obtain ⟨hm, hw, hg, hdi, hsi, hdx, hcx, hk⟩ := fpOk40
  refine claimBlock h (infix_of b40_in_code (by simp [b40]) hp) fpExit40 hm hw (by decide) fr40
    fun st40 fr40' hm40 hs40 hp40 ↦ ?_
  have mem40' := fpMemKeep mem40
    (keepIv_block' (wf0 h fr40.frame.kept) hm40 (writesIn_of_mid hm) (by decide) (by decide +kernel))
  have keep40 := keepIv_block' (ivs := fpIvM) (wf0 h fr40.frame.kept) hm40 (writesIn_of_mid hm)
    (by decide) (by decide +kernel)
  have ml' := EWAt.of_same ml (keep40.sameIn (by decide : (2096, 2120) ∈ fpIvM)
    (by decide) (by decide)) le_rfl
  have outs40' := outs40.keep h (hm40.kept (wf0 h fr40.frame.kept)) hs40
    (fun _ hq ↦ .inl (frame_stack hS hq))
  have rc40 : reg st40.data .rcx = (min L.logBytecode pt.size).toUInt64.toBitVec := by
    change st40.data.regs.get64 .rcx = _
    rw [hm40.regs .rcx _ hcx, eval_load, load_loc mem40.w104]
  have pc40 : st40.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.IndexMleFrom.entryLabel ∧
      retOf st40.data = Host.addrOf (k + b41Offset) := by
    simpa only [PcOk, Nat.add_assoc, b40_next] using hp40
  have rk40 : ∀ r ∈ cs, reg st40.data r = reg d40 r := fun r hr ↦ hk.reg hm40 hr
  have regs40' := regs40.keep (fun r hr ↦ rk40 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [cs]))
  refine indexCall h himf fr40' pc40 (o := 2120) (j := L.logBytecode) (by decide) (by decide)
    mem40'.psz mem40'.ptAt (seedWritten hm40 hg) (hm40.regs .rdi _ hdi |>.trans (eval_loc _))
    (hm40.regs .rsi _ hsi |>.trans (eval_loc _)) ((hm40.regs .rdx _ hdx).trans regs40.point) rc40
    fun d41 fr41 bl hch41 hk41 hsv41 ↦ ?_
  have keep41 := keepIndex (ivs := fpIvM) hS fr40'.frame.sp (by decide) hch41 (by decide) (by decide)
    (by decide) (by decide)
  have mem41 := fpMemKeep mem40' (fpIvPrefix keep41)
  have ml41 := EWAt.of_same ml' (keep41.sameIn (by decide : (2096, 2120) ∈ fpIvM)
    (by decide) (by decide)) le_rfl
  have outs41 := outputsAfterIndex h outs40' fr40'.frame.sp (by decide) hk41 hch41
  have regs41 := regs40'.call hsv41
  have bus41 : reg d41 .r13 = reg m0 .rdx := (hsv41 .r13 rfl).trans ((rk40 .r13 (by simp [cs])).trans bus40)
  have bp41 : reg d41 .rbp = L.logBytecode.toUInt64.toBitVec :=
    (hsv41 .rbp rfl).trans ((rk40 .rbp (by simp [cs])).trans bp40)
  -- Compute the PC of the last bytecode row.
  obtain ⟨hm, hw, hdi, hk⟩ := fpOk41
  refine claimBlock h (infix_of b41_in_code (by simp [b41]) hp) fpExit41 hm hw (by decide) fr41
    fun st41 fr41' hm41 hs41 hp41 ↦ ?_
  have keep41' := keepIv_block (ivs := fpIvB) (wf0 h fr41.frame.kept) hm41 (writesIn_of_mid hm)
    (W0.reg0 hw) (by decide) (by decide)
  have outs41' := outs41.keep h (hm41.kept (wf0 h fr41.frame.kept)) hs41
    (fun _ hq ↦ .inl (frame_stack hS hq))
  have pc41 : st41.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.Kpow.entryLabel ∧
      retOf st41.data = Host.addrOf (k + b42Offset) := by simpa only [PcOk, Nat.add_assoc, b41_next] using hp41
  have exp41 : (reg st41.data .rdi).toNat = 2 ^ L.logBytecode - 1 := by
    have hlog := (pre_lay h).log_bytecode_le
    have hnat : (reg d41 .rbp).toNat = L.logBytecode := by rw [bp41, toNat_u64 (by omega)]
    change (st41.data.regs.get64 .rdi).toNat = _
    rw [hm41.regs .rdi _ hdi]
    change (UnOp.apply .not .W64 (BinOp.apply .shl .W64 18446744073709551615#64
      (UnOp.apply .trunc .W32 (reg d41 .rbp)))).toNat = _
    rw [mask_toNat (by rw [hnat]; omega), hnat]
  have rk41 : ∀ r ∈ cs, reg st41.data r = reg d41 r := fun r hr ↦ hk.reg hm41 hr
  have regs41' := regs41.keep (fun r hr ↦ rk41 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [cs]))
  refine callF h (c := 80) (Nc := kpowStack) (lo := 0) (len := 0) (X := fun _ ↦ False)
    (by decide) le_kpow (by decide) (fun _ hq ↦ hq.elim) hkp fr41' pc41
    (cal_stack h fr41' (by decide) le_kpow)
    (fun d hd ↦ ⟨NativeRustcVm.SameOutside.mono hd.2.1 (fun _ hq ↦ .inl hq), hd.2.2⟩) ?_
  intro d42 fr42 hpow hs42 hsv42
  have keep42 : KeepIv fpIvB m0 st41.data.dmem d42.dmem :=
    keepIv_call hS fr41'.frame.sp (by decide) le_kpow hs42 (by decide) (by decide) (fun _ _ hq ↦ hq)
  have keepAll := keep41'.trans keep42
  have m42 := fpMemKeep mem41 (fpIvPrefix (fpIvPrefix keepAll))
  have mL := EWAt.of_same ml41 ((fpIvPrefix keepAll : KeepIv fpIvM m0 d41.dmem d42.dmem).sameIn
    (by decide : (2096, 2120) ∈ fpIvM) (by decide) (by decide)) le_rfl
  have bL := EWAt.of_same bl (keepAll.sameIn (by decide : (2120, 2144) ∈ fpIvB)
    (by decide) (by decide)) le_rfl
  have outs42 := outs41'.keep h hpow.2.2.2 hs42 (fun _ hq ↦ .inl (hq.elim
    (callee_stack hS fr41'.frame.sp (by decide) le_kpow) False.elim))
  apply cont d42
  refine ⟨fr42, ⟨m42.w88, m42.wordBus, m42.w184, m42.psz, m42.ptAt, m42.push, m42.pull, m42.count,
    m42.weights, m42.wsz, m42.memory, m42.msz, m42.gkr.values, m42.gkr.values_size, m42.betaAt,
    m42.mfAt, m42.bfAt, m42.shareAt, mL, bL⟩, outs42, A.run, regs41'.call hsv42,
    (hsv42 .r13 rfl).trans ((rk41 .r13 (by simp [cs])).trans bus41), ?_⟩
  rw [hpow.1, exp41]
  rfl

end

end NativeRustcVmX64.Bus.VerifyBusBalance
