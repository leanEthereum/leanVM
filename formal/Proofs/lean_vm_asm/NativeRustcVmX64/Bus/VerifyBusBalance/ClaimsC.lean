module

public import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimsB
public meta import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimExec

/-! The remaining claims, bytecode value, and extension of the bytecode point. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt BufEWAt ewOf)

set_option linter.concreteInstances false

set_option Elab.async false
sym_part valueExtend := exec b38 extendByteS
sym_block run_b40 := exec b40 (fS 88)

public section

abbrev ValueRun (s0 : TState) (L : LayoutW) (w sp pt tv mem : Array EW) (beta mf bf : EW) (s : TState) : Prop :=
  (verifyBusBalance L).run s0 = (readScalar.run s).bind fun z ↦
    some (resultOf L w beta pt tv mem mf bf z.1 (pt.extract 0 L.logBytecode ++ sp), z.2)

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

private abbrev byteDst (m0 : MachineData) := off (reg m0 .rdx) busBytecodePointOff
private abbrev valueIv := claimIv ++ [(136, 160)]

omit [Host] in
private theorem keepClaims {d d' : Mem 64} {w sp pt tv mem : Array EW} {beta mf bf : EW}
    (A : ClaimMem m0 L w sp pt tv mem beta mf bf d) (hk : KeepIv valueIv m0 d d') :
    ClaimMem m0 L w sp pt tv mem beta mf bf d' :=
  A.keep fun j ⟨p, hp, hl, hh⟩ ↦ hk j ⟨p, List.mem_append_left _ hp, hl, hh⟩

omit [Host] in
private theorem keepValue {d d' : Mem 64} {v : EW} (hv : EWAt d (loc m0 136) v)
    (hk : KeepIv valueIv m0 d d') : EWAt d' (loc m0 136) v :=
  NativeRustcVm.Layout.EWAt.of_same hv (hk.sameIn (by decide : (136, 160) ∈ valueIv) le_rfl le_rfl) le_rfl

private theorem extend_call (h : VerifyBusBalancePre a s0 L m0) (hext : ByteExtend)
    {t : MachineState} {next : Int64} (hf : St m0 80 t.data)
    (hpc : t.pc = Labels.label NativeRustcVmX64.Vm.BufEW67Extend.entryLabel ∧ retOf t.data = next)
    {o : Nat} {xs : Array EW} {pre : List EW} (hsz : pre.length + xs.size ≤ 67)
    (ho : 88 ≤ o) (ho' : o + 24 * xs.size ≤ 7088)
    (hxs : EWsAt t.data.dmem (loc m0 o) xs.toList)
    (hlen : WordAt t.data.dmem (byteDst m0) pre.length.toUInt64)
    (hpre : NativeRustcVm.bufEWOf t.data.dmem (byteDst m0) = pre)
    (hdi : reg t.data .rdi = byteDst m0) (hsi : reg t.data .rsi = loc m0 o)
    (hdx : (reg t.data .rdx).toNat = xs.size)
    {s : TState} {cs' : Array ColumnClaimW} (hts : TStateAt t.data.dmem (reg m0 .rdi) a s)
    (hcl : ClaimsWAt t.data.dmem (reg m0 .rcx) cs')
    (cont : ∀ u, St m0 88 u → boolRet u = 1 →
      BufEWAt u.dmem (byteDst m0) 67 (pre ++ xs.toList) → KeepIv valueIv m0 t.data.dmem u.dmem →
      (∀ r, calleeSaved r = true → reg u r = reg t.data r) →
      TStateAt u.dmem (reg m0 .rdi) a s → ClaimsWAt u.dmem (reg m0 .rcx) cs' →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨u, next⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) t := by
  have hS := pre_stack h
  have hbus := pre_bus h
  have hbn := hbus.2.1
  have subBus : busBytecodePointOff + (8 + 24 * 67) ≤ busBytes := by
    rw [busBytecodePointOff_eq, busBytes_eq]
    native_decide
  have hbn' : (reg m0 .rdx).toNat + 153560 ≤ 2 ^ 64 := by
    rw [← busBytes_eq]
    exact hbn
  have e : (byteDst m0).toNat = (reg m0 .rdx).toNat + 144008 := by
    change (off (reg m0 .rdx) busBytecodePointOff).toNat = _
    rw [busBytecodePointOff_eq, toNat_off (by omega)]
  have nowrap : NativeRustcVm.NoWrap (byteDst m0) (8 + 24 * 67) := by
    unfold NativeRustcVm.NoWrap
    rw [e]
    omega
  have da : Apart (byteDst m0) (8 + 24 * 67) (stackBelow m0 NN) (NN + 8) :=
    NativeRustcVm.Apart.mono hbus.2.2.2.2.1 (by rw [e]; omega)
      (by rw [e, busBytes_eq]; omega) le_rfl le_rfl
  have hdest (q : BitVec 64) (hq : InRange (byteDst m0) (8 + 24 * 67) q) : InRange (reg m0 .rdx) busBytes q :=
    inRange_of_off hbn subBus hq
  have he : 7088 - 80 + bufEWExtendStack ≤ NN := le_ext
  have hn : (NativeRustcVm.wordOf t.data.dmem (byteDst m0)).toNat = pre.length := by
    have hl : pre.length < 2 ^ 64 := by omega
    rw [NativeRustcVm.wordOf_of_wordAt hlen, UInt64.toNat_ofNat_of_lt' hl]
  refine callF h (c := 80) (Nc := bufEWExtendStack) (lo := 0) (len := 0) (by native_decide) he (by native_decide)
    (X := InRange (byteDst m0) (8 + 24 * 67)) (fun _ hq ↦ .inl (.inr (.inl (hdest _ hq)))) hext hf hpc ?_ ?_
    fun u hu hq hs hsv ↦ ?_
  · unfold BufEWExtendPre
    rw [hdi, hsi, hdx, hn]
    have hl := cal_localIn h hf (by native_decide) he ho ho'
    have hr : Readable t.data (byteDst m0) (8 + 24 * 67) :=
      ⟨mapped_off (Mapped.keeps hbus.1 hf.frame.kept) subBus, nowrap⟩
    refine ⟨cal_stack h hf (by native_decide) he, by omega, hr, hl.1,
      apart_loc hS da ho', (cal_in h hf (by native_decide) he ⟨⟨mapped_off hbus.1 subBus, nowrap⟩, da⟩).2, hl.2⟩
  · intro u hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hx ↦ ?_, hq.2.2⟩
    rw [hdi] at hx
    exact hx.elim .inr .inl
  · have hout := hq.1
    have hx : (slice t.data (loc m0 o) (reg t.data .rdx)).toList = xs.toList := by
      unfold slice
      rw [hdx, ← Array.length_toList (xs := xs), NativeRustcVm.ewsOf_of_ewsAt hxs, List.toList_toArray]
    rw [hdi, hdx, hn, ite_eq_left hsz, hsi, hpre, hx] at hout
    have hk : KeepIv valueIv m0 t.data.dmem u.dmem := by
      refine keepIv_call hS hf.frame.sp (by native_decide) he hs (by native_decide) (by native_decide) fun j hj hh ↦ ?_
      exact clOutFrame h (inIv_lt (by native_decide) hj) (.inr (.inl (hdest _ hh)))
    have ⟨hTs, hCl⟩ := tc_keep h hq.2.2.2 hs
      (fun q hx ↦ hx.elim (fun hs ↦ .inl (callee_stack hS hf.frame.sp (by native_decide) he hs))
        (fun hb ↦ .inr (hdest q hb))) hts hcl
    exact cont u hu hout.1 hout.2 hk hsv hTs hCl

private theorem appendSlot (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hext : ByteExtend) (next : FpCont a s0 L m0 k)
    {w sp pt tv mem : Array EW} {beta mf bf v : EW} {s : TState} {d : MachineData}
    (fr : St m0 88 d) (A : ClaimMem m0 L w sp pt tv mem beta mf bf d.dmem)
    (hv : EWAt d.dmem (loc m0 136) v)
    (hbp : BufEWAt d.dmem (byteDst m0) 67 (pt.extract 0 L.logBytecode).toList)
    (run : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf v (pt.extract 0 L.logBytecode ++ sp), s))
    (hts : TStateAt d.dmem (reg m0 .rdi) a s) (hcl : ClaimsWAt d.dmem (reg m0 .rcx) (claimsOf L pt mem mf bf))
    (rbx : reg d .rbx = (min L.logBytecode pt.size).toUInt64.toBitVec)
    (r12 : reg d .r12 = loc m0 2168) (r13 : reg d .r13 = byteDst m0)
    (r14 : reg d .r14 = reg m0 .rsi) (r15 : reg d .r15 = (min L.logMemory pt.size).toUInt64.toBitVec)
    (rbp : reg d .rbp = L.logBytecode.toUInt64.toBitVec) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b40Offset)⟩ := by
  have hm : Mid 80 (after b40 (fS 88)) := by native_decide
  have hw : W0 80 88 (after b40 (fS 88)) := by native_decide
  refine claimBlock h (infix_of b40_in_code (by simp [b40]) hp) run_b40
    (after_eq run_b40 ▸ hm) (after_eq run_b40 ▸ hw) (by native_decide) fr fun t ht hmt hs hpc ↦ ?_
  have wf := wf0 h fr.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b40Offset + b40.length)).toBitVec)
  have hk : KeepIv valueIv m0 d.dmem t.data.dmem :=
    keepIv_block wf hmt (writesIn_of_mid (after_eq run_b40 ▸ hm)) (W0.reg0 (after_eq run_b40 ▸ hw)) (by native_decide) (by native_decide)
  have At := keepClaims A hk
  have hv' := keepValue hv hk
  have ⟨hTs, hCl⟩ := tc_keep h (hmt.kept wf) hs (fun _ hf ↦ .inl (frame_stack (pre_stack h) hf)) hts hcl
  have he : Same d.dmem t.data.dmem (byteDst m0) (8 + 24 * 67) := by
    have hbus := pre_bus h
    have hS := pre_stack h
    refine Same.of_sameOutside hs (fun i hi hq ↦ ?_)
    change InRange (fb m0) 7088 (off (off (reg m0 .rdx) busBytecodePointOff) i) at hq
    rw [off_off, busBytecodePointOff_eq] at hq
    exact NativeRustcVm.Apart.not_inRange_add hbus.2.2.2.2.1 hbus.2.1 (noWrap_stackBelow hS)
      (i := 144008 + i) (by rw [busBytes_eq]; omega) (inRange_mono (frame_stack hS hq) (by omega))
  have hbp' := NativeRustcVm.Layout.BufEWAt.of_same hbp he (by native_decide)
  have hsz : (pt.extract 0 L.logBytecode).toList.length + sp.size ≤ 67 := by
    have := At.psz
    rw [Array.length_toList, Array.size_extract, At.ssz]
    omega
  have hpbuf := NativeRustcVm.bufEWOf_of_bufEWAt hbp' (by omega)
  have hke : Keeps cs (after b40 (fS 88)) := by native_decide
  have hex : (reg t.data .rdx).toNat = sp.size := by
    rw [show reg t.data .rdx = 4#64 from hmt.regs .rdx (.lit 4) rfl, At.ssz]
    rfl
  rw [Nat.add_assoc, b40_next] at hpc
  refine extend_call h hext ht hpc hsz (by native_decide) (by rw [At.ssz]; native_decide) At.slot hbp'.2.1 hpbuf
    ((hmt.regs .rdi (.reg .r13) rfl).trans r13)
    ((hmt.regs .rsi (.ptr 0 1920) rfl).trans (eval_ptr0 1920)) hex hTs hCl ?_
  intro u hu hal huBp huKeep hsv huTs huCl
  have A' := keepClaims At huKeep
  have hvu := keepValue hv' huKeep
  have hr (r : Reg64) (hc : calleeSaved r = true) (hr : r ∈ cs) : reg u r = reg d r :=
    (hsv r hc).trans ((after_eq run_b40 ▸ hke).reg hmt hr)
  refine testAlPhase hp h b41_in_code (by simp [b41]) b41_next run_b41 (by native_decide) hu hal fun z hz hd hrz ↦ ?_
  have A'' : ClaimMem m0 L w sp pt tv mem beta mf bf z.dmem := hd ▸ A'
  have huBp' : BufEWAt z.dmem (byteDst m0) 67 (pt.extract 0 L.logBytecode ++ sp).toList := by
    simpa only [Array.toList_append] using (hd ▸ huBp)
  have hr' (r : Reg64) (hs : r ∈ claimRegs) : reg z r = reg d r :=
    (hrz r (claimRegs_saved r hs).2.2).trans (hr r (claimRegs_saved r hs).1 (claimRegs_saved r hs).2.1)
  exact next ⟨hz, run, ⟨A''.wordBus, A''.pointLen, A''.pointPtr, hd ▸ hvu, A''.mfAt, A''.bfAt,
    A''.memory, A''.msz, A''.betaAt, A''.gkr, A''.weights, A''.wsz, A''.push, A''.pull, A''.count⟩,
    huBp', hd ▸ huCl, hd ▸ huTs, (hr' .rbx (by simp)).trans rbx, (hr' .r12 (by simp)).trans r12,
    (hr' .r14 (by simp)).trans r14, (hr' .r15 (by simp)).trans r15, (hr' .rbp (by simp)).trans rbp⟩

private theorem appendPrefix (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hext : ByteExtend) (next : FpCont a s0 L m0 k)
    {w sp pt tv mem : Array EW} {beta mf bf v : EW} {s : TState} {d : MachineData}
    (A : ClSt a L m0 w sp pt tv mem beta mf bf s (claimsOf L pt mem mf bf) d)
    (hval : EWAt d.dmem (loc m0 416) v)
    (hrun : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf v (pt.extract 0 L.logBytecode ++ sp), s)) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b38Offset)⟩ := by
  have hS := pre_stack h
  let E := frameEnv m0 d 7088 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0)
    (Host.addrOf (k + b38Offset + b38.length)).toBitVec
  have hwf : E.WF := wfBus h A.fr.frame.kept
  have hm : Match E extendByteS d := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨A.fr.frame.rsp_eval, trivial⟩ trivial trivial ⟨by
      show E.load 0 104 8 = reg m0 .rdx + BitVec.ofInt 64 0
      rw [load_loc A.sm.wordBus, UInt64.toBitVec_ofBitVec, ofInt_zero64, BitVec.add_zero], trivial⟩
  refine exec_then (infix_of b38_in_code (by simp [b38]) hp) valueExtend.run hwf (fun _ _ ↦ rfl) hm fun t ht hpc ↦ ?_
  have hw : W01 80 160 144008 144016 valueExtend.out := by native_decide
  have hmid : Mid 80 valueExtend.out := by native_decide
  have hbus := pre_bus h
  have hbn := hbus.2.1
  have hf := A.fr.blk hS hwf ht hmid (fun q hq ↦ wr1 hS hw (by native_decide) (by rw [busBytes_eq]; native_decide) hbn
    (fun _ hb ↦ .inr (.inl hb)) hq)
  have hs : NativeRustcVm.SameOutside d.dmem t.data.dmem
      (fun q ↦ InRange (fb m0) 7088 q ∨ InRange (reg m0 .rdx) busBytes q) := by
    intro q hq
    refine ht.get?_mem0 hwf fun hw' ↦ hq (written_fb1 hS N_ge ?_ hbn hw')
    intro w hW
    rcases hw w hW with hl | hr
    · exact .inl ⟨hl.1, by omega⟩
    · exact .inr ⟨hr.1, by rw [busBytes_eq]; omega⟩
  have hkeep : KeepIv claimIv m0 d.dmem t.data.dmem :=
    keepIv_block' hwf ht (writesIn_of_mid hmid) (by native_decide) (by native_decide)
  have F := A.sm.keep hkeep
  have ⟨hTs, hCl⟩ := tc_keep h (ht.kept hwf) hs
    (fun q hq ↦ hq.elim (fun hf ↦ .inl (frame_stack hS hf)) .inr) A.ts A.cl
  have hv := clCopyEW ht (src := 416) (dst := 136) (by native_decide) hval (by native_decide) (by native_decide) (by native_decide)
  have hzero : WordAt t.data.dmem (byteDst m0) 0 := by
    change WordAt t.data.dmem (off (reg m0 .rdx) busBytecodePointOff) 0
    rw [busBytecodePointOff_eq]
    exact wordAt_write ht (r := 1) (o := 144008) (v := .lit 0) rfl (by rw [busBytes_eq]; native_decide) (by native_decide)
  have hbuf : NativeRustcVm.bufEWOf t.data.dmem (byteDst m0) = [] := by
    unfold NativeRustcVm.bufEWOf
    rw [NativeRustcVm.wordOf_of_wordAt hzero]
    rfl
  have hdi : reg t.data .rdi = byteDst m0 := by
    have hh := ht.regs .rdi (.bin .add .W64 (.load 0 104 8) (.lit 144008)) rfl
    change reg t.data .rdi = _ at hh
    rw [hh, NativeRustcVmX64.Arrays.eval_add, NativeRustcVmX64.Arrays.eval_load,
      load_loc A.sm.wordBus, UInt64.toBitVec_ofBitVec, NativeRustcVmX64.Arrays.eval_lit,
      byteDst, busBytecodePointOff_eq]
  have hsi : reg t.data .rsi = loc m0 2168 := by
    have hh := ht.regs .rsi (.load 0 120 8) rfl
    change reg t.data .rsi = _ at hh
    rw [hh, NativeRustcVmX64.Arrays.eval_load, load_loc A.sm.pointPtr, UInt64.toBitVec_ofBitVec]
  have hdx : (reg t.data .rdx).toNat = (pt.extract 0 L.logBytecode).size := by
    have hh : reg t.data .rdx = reg d .rbx := ht.regs .rdx (.reg .rbx) rfl
    rw [hh, A.regs.rbx, toNat_u64 (by have := F.psz; omega), Array.size_extract]
    simp
  have hpAt : EWsAt t.data.dmem (loc m0 2168) (pt.extract 0 L.logBytecode).toList := by
    simpa [Array.toList_extract, List.extract_eq_take_drop] using F.ptAt.take L.logBytecode
  have hbound : (pt.extract 0 L.logBytecode).size ≤ 63 := by
    have := F.psz
    rw [Array.size_extract]
    omega
  rw [Nat.add_assoc, b38_next] at hpc
  have hsum : ([] : List EW).length + (pt.extract 0 L.logBytecode).size ≤ 67 := by rw [List.length_nil, Nat.zero_add]; omega
  refine extend_call h hext hf hpc hsum (by native_decide) (by omega)
    hpAt hzero hbuf hdi hsi hdx hTs hCl ?_
  intro u hu hal hb hk hsv huTs huCl
  have H := keepClaims F hk
  have hv' := keepValue hv hk
  have hke : Keeps [.rbx, .rbp, .r14, .r15] valueExtend.out := by native_decide
  have ru (r : Reg64) (cr : calleeSaved r = true) (hr : r ∈ [.rbx, .rbp, .r14, .r15]) :=
    (hsv r cr).trans (hke.reg ht hr)
  refine testAlPhase hp h b39_in_code (by simp [b39]) b39_next run_b39 (by native_decide) hu hal fun z hz hd hzR ↦ ?_
  have regz (r : Reg64) (hr : r ∈ [.rbx, .rbp, .r14, .r15]) (hs : r ∈ nsp) (cr : calleeSaved r = true) :=
    (hzR r hs).trans (ru r cr hr)
  refine appendSlot hp h hext next hz (hd ▸ H) (hd ▸ hv') (by simpa only [List.nil_append] using (hd ▸ hb)) hrun
    (hd ▸ huTs) (hd ▸ huCl) ((regz .rbx (by simp) (by simp [nsp]) rfl).trans A.regs.rbx) ?_ ?_
    ((regz .r14 (by simp) (by simp [nsp]) rfl).trans A.regs.r14)
    ((regz .r15 (by simp) (by simp [nsp]) rfl).trans A.regs.r15)
    ((regz .rbp (by simp) (by simp [nsp]) rfl).trans A.regs.rbp)
  · have hh : reg t.data .r12 = (Sym.load 0 120 8).eval E := ht.regs .r12 _ rfl
    have hs : reg t.data .rsi = (Sym.load 0 120 8).eval E := ht.regs .rsi _ rfl
    exact (hzR .r12 (by simp [nsp])).trans ((hsv .r12 rfl).trans (hh.trans (hs.symm.trans hsi)))
  · let arg : Sym := .bin .add .W64 (.load 0 104 8) (.lit 144008)
    have hh : reg t.data .r13 = arg.eval E := ht.regs .r13 arg rfl
    have hd' : reg t.data .rdi = arg.eval E := ht.regs .rdi arg rfl
    exact (hzR .r13 (by simp [nsp])).trans ((hsv .r13 rfl).trans (hh.trans (hd'.symm.trans hdi)))

private theorem value_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hrs : ReadOneSpec a) (hext : ByteExtend) (next : FpCont a s0 L m0 k)
    {w sp pt tv mem : Array EW} {beta mf bf : EW} {s : TState} {d : MachineData}
    (A : ClSt a L m0 w sp pt tv mem beta mf bf s (claimsOf L pt mem mf bf) d)
    (hr : ValueRun s0 L w sp pt tv mem beta mf bf s) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b36Offset)⟩ := by
  have hm : Mid 80 (after b36 (fS 88)) := by native_decide
  have hw : W0 80 88 (after b36 (fS 88)) := by native_decide
  refine claimBlock h (infix_of b36_in_code (by simp [b36]) hp) run_b36
    (after_eq run_b36 ▸ hm) (after_eq run_b36 ▸ hw) (by native_decide) A.fr fun t hf ht hs htpc ↦ ?_
  have wf := wf0 h A.fr.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b36Offset + b36.length)).toBitVec)
  have hkeep : KeepIv claimIv m0 d.dmem t.data.dmem :=
    keepIv_block wf ht (writesIn_of_mid (after_eq run_b36 ▸ hm)) (W0.reg0 (after_eq run_b36 ▸ hw)) (by native_decide) (by native_decide)
  have kreg : Keeps cs (after b36 (fS 88)) := by native_decide
  have ⟨hTs, hCl⟩ := tc_keep h (ht.kept wf) hs (fun _ hf ↦ .inl (frame_stack (pre_stack h) hf)) A.ts A.cl
  rw [Nat.add_assoc, b36_next] at htpc
  refine readOne h hrs hf htpc hTs ((ht.regs _ (.ptr 0 408) rfl).trans (eval_ptr0 408))
    ((ht.regs _ (.reg .r12) rfl).trans A.regs.r12) fun u hu hout huts hs' hsv ↦ ?_
  have ku : KeepIv claimIv m0 t.data.dmem u.dmem :=
    keepLocalT h hf.frame.sp (by native_decide) le_rs hs' (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have hCu := (A.sm.keep hkeep).keep ku
  have hclu := clKeepRead h hf.frame.sp le_rs (by native_decide) hs' hCl
  have regs := A.regs.keep fun r hx ↦ (hsv r (claimRegs_saved r hx).1).trans
    ((after_eq run_b36 ▸ kreg).reg ht (claimRegs_saved r hx).2.1)
  cases he : readScalar.run s with
  | none =>
    have hz : WordAt u.dmem (loc m0 408) 0 := by rw [he] at hout; exact hout
    refine phaseTest hp h b37_in_code (by simp [b37]) b37_next run_b37 (by native_decide) hu
      (fun _ ↦ by rw [hr, he]; rfl) fun _ _ _ _ hn ↦ ?_
    have hl := load4_of_tag (env := frameEnv m0 u 7088 [] (fun _ ↦ 0) 0) (r := 0) (.inl rfl) hz
    change (!CmpOp.apply .eq .W32 ((frameEnv m0 u 7088 [] (fun _ ↦ 0) 0).load 0 408 4) 1#64) = false at hn
    rw [hl] at hn
    contradiction
  | some z =>
    obtain ⟨v, s'⟩ := z
    rw [he] at hout huts
    have hv : EWAt u.dmem (loc m0 416) v := by simpa only [off_off] using hout.2
    refine phaseTest hp h b37_in_code (by simp [b37]) b37_next run_b37 (by native_decide) hu
      (fun hb ↦ by
        change (tag32 408).eval (frameEnv m0 u 7088 [] (fun _ ↦ 0) 0) = true at hb
        rw [tag32_false hout.1] at hb
        contradiction) fun d' hf' hd hregs _ ↦ ?_
    exact appendPrefix hp h hext next ⟨hf', hd ▸ hCu,
      regs.keep (fun r hm ↦ hregs r (claimRegs_saved r hm).2.2), hd ▸ huts v s' rfl, hd ▸ hclu⟩ (hd ▸ hv)
      (by rw [hr, he]; rfl)

/-- The four remaining pushes, followed by the bytecode value. -/
theorem claims_rest (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hclaim : PushClaimSpec) (hrs : ReadOneSpec a) (hext : ByteExtend) (next : FpCont a s0 L m0 k)
    {d : MachineData} {w sp pt tv mem : Array EW} {beta mf bf : EW} {s : TState}
    (A : ClSt a L m0 w sp pt tv mem beta mf bf s #[⟨0, pt.extract 0 L.logMemory, mem.getD 0 0⟩] d)
    (hr : ValueRun s0 L w sp pt tv mem beta mf bf s) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b28Offset)⟩ := by
  have lm := (pre_lay h).log_memory_le
  have lb := (pre_lay h).log_bytecode_le
  refine pushBlock hp h hclaim b28_in_code (by simp [b28]) b28_next run_b28
    (by native_decide) (by native_decide) (by native_decide) rfl rfl rfl rfl rfl (by native_decide) lm (by native_decide) (by native_decide)
    A (by simp [claimCap]) (claimMemValue A.sm.memory A.sm.msz (i := 1) (by native_decide)) A.regs.r15 fun _ A₂ hal₂ ↦ ?_
  refine pushTest hp h b29_in_code (by simp [b29]) b29_next run_b29 (by native_decide) A₂ hal₂ fun _ A₃ ↦ ?_
  refine pushBlock hp h hclaim b30_in_code (by simp [b30]) b30_next run_b30
    (by native_decide) (by native_decide) (by native_decide) rfl rfl rfl rfl rfl (by native_decide) lm (by native_decide) (by native_decide)
    A₃ (by simp [claimCap]) (claimMemValue A₃.sm.memory A₃.sm.msz (i := 2) (by native_decide)) A₃.regs.r15 fun _ A₄ hal₄ ↦ ?_
  refine pushTest hp h b31_in_code (by simp [b31]) b31_next run_b31 (by native_decide) A₄ hal₄ fun _ A₅ ↦ ?_
  refine pushBlock hp h hclaim b32_in_code (by simp [b32]) b32_next run_b32
    (by native_decide) (by native_decide) (by native_decide) rfl rfl rfl rfl rfl (by native_decide) lm (by native_decide) (by native_decide)
    A₅ (by simp [claimCap]) A₅.sm.mfAt A₅.regs.r15 fun _ A₆ hal₆ ↦ ?_
  refine pushTest hp h b33_in_code (by simp [b33]) b33_next run_b33 (by native_decide) A₆ hal₆ fun _ A₇ ↦ ?_
  refine pushBlock hp h hclaim b34_in_code (by simp [b34]) b34_next run_b34
    (by native_decide) (by native_decide) (by native_decide) rfl rfl rfl rfl rfl (by native_decide) lb (by native_decide) (by native_decide)
    A₇ (by simp [claimCap]) A₇.sm.bfAt A₇.regs.rbx fun _ A₈ hal₈ ↦ ?_
  refine pushTest hp h b35_in_code (by simp [b35]) b35_next run_b35 (by native_decide) A₈ hal₈ fun _ A₉ ↦ ?_
  refine value_spec hp h hrs hext next ?_ hr
  rw [claimsOf_limbs A₉.sm.msz]
  exact A₉

end
end NativeRustcVmX64.Bus.VerifyBusBalance
