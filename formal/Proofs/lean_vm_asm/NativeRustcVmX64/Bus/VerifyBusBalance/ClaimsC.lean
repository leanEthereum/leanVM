module

public import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimsB
public meta import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimExec

/-! The remaining claims, bytecode share, and extension of the bytecode point. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt BufEWAt ewOf)

set_option linter.concreteInstances false

set_option Elab.async false
sym_part shareBegin := exec b34 (fS 88)
sym_part shareExtend := exec b37 extendByteS

public section

private structure ShareRegs (m0 : MachineData) (L : LayoutW) (pt : Array EW) (d : MachineData) : Prop where
  rbx : reg d .rbx = loc m0 3832
  rbp : reg d .rbp = L.logBytecode.toUInt64.toBitVec
  r12 : reg d .r12 = pt.size.toUInt64.toBitVec
  r13 : reg d .r13 = reg m0 .rdi
  r14 : reg d .r14 = reg m0 .rsi
  r15 : reg d .r15 = (min L.logMemory pt.size).toUInt64.toBitVec

private theorem ShareRegs.keep {m0 L pt d d'} (h : ShareRegs m0 L pt d)
    (hr : ∀ r ∈ claimRegs, reg d' r = reg d r) : ShareRegs m0 L pt d' :=
  ⟨(hr .rbx (by simp)).trans h.rbx, (hr .rbp (by simp)).trans h.rbp,
    (hr .r12 (by simp)).trans h.r12, (hr .r13 (by simp)).trans h.r13,
    (hr .r14 (by simp)).trans h.r14, (hr .r15 (by simp)).trans h.r15⟩

private abbrev fpIv : List (Nat × Nat) := claimIv ++ [(184, 192), (1952, 1976), (2072, 2096)]
private abbrev shareIv : List (Nat × Nat) := coreIv ++ [(104, 112), (224, 272), (2000, 2072)]

private theorem FpMem.keep {m0 L w pt tv mem beta mf bf share bv d d'}
    (h : FpMem m0 L w pt tv mem beta mf bf share bv d) (hs : KeepIv fpIv m0 d d') :
    FpMem m0 L w pt tv mem beta mf bf share bv d' := by
  have hc : KeepIv coreIv m0 d d' := fun j ⟨p, hp, hl, hh⟩ ↦
    hs j ⟨p, List.mem_append_left _ (List.mem_append_left _ hp), hl, hh⟩
  have hw {o : Nat} {x : UInt64} (h : WordAt d (loc m0 o) x) (hi : (o, o + 8) ∈ fpIv) :
      WordAt d' (loc m0 o) x :=
    NativeRustcVm.Layout.WordAt.of_same h (hs.sameIn hi le_rfl le_rfl) le_rfl
  exact ⟨h.toClaimCore.keep hc, hw h.w88 (by simp), hw h.w104 (by simp), hw h.w184 (by simp),
    NativeRustcVm.Tables.EWsAt.of_same h.memory
      (hs.sameIn (lo := 2000) (hi := 2072) (n := 72) (by simp) (by decide) (by decide))
      (by rw [Array.length_toList, h.msz]), h.msz,
    NativeRustcVm.Layout.EWAt.of_same h.mfAt
      (hs.sameIn (lo := 224) (hi := 272) (n := 24) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same h.bfAt
      (hs.sameIn (lo := 224) (hi := 272) (n := 24) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same h.shareAt
      (hs.sameIn (lo := 2072) (hi := 2096) (n := 24) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same h.bvAt
      (hs.sameIn (lo := 1952) (hi := 1976) (n := 24) (by simp) (by decide) (by decide)) le_rfl⟩

private theorem cl_ult (u v : BitVec 64) :
    CmpOp.apply .ult .W64 u v = decide (u.toNat < v.toNat) := rfl

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

/-- Clear the bytecode buffer, extend it by its exact point slice, and keep the live frame. -/
private theorem extendByte (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hext : ByteExtend) (next : FpCont a s0 L m0 k)
    {d : MachineData} {w pt tv mem : Array EW} {beta mf bf share bv : EW} {bp : Array EW} {s4 : TState}
    (fr : St m0 88 d) (hrun : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf share bp bv, s4))
    (F : FpMem m0 L w pt tv mem beta mf bf share bv d.dmem)
    (hpAt : EWsAt d.dmem (loc m0 272) bp.toList) (hpSize : bp.size ≤ 67)
    (len : reg d .rdx = bp.size.toUInt64.toBitVec)
    (hts : TStateAt d.dmem (reg m0 .rdi) a s4) (hcl : ClaimsWAt d.dmem (reg m0 .rcx) (claimsOf L pt mem mf bf))
    (hregs : ShareRegs m0 L pt d) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b37Offset)⟩ := by
  have hS := pre_stack h
  let env := frameEnv m0 d 7168 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0)
    (Host.addrOf (k + b37Offset + b37.length)).toBitVec
  let dest := off (reg m0 .rdx) busBytecodePointOff
  have hwf : env.WF := wfBus h fr.frame.kept
  have hm : Match env extendByteS d := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨fr.frame.rsp_eval, trivial⟩ trivial trivial ⟨by
      show env.load 0 96 8 = reg m0 .rdx + BitVec.ofInt 64 0
      rw [load_loc F.wordBus, UInt64.toBitVec_ofBitVec, ofInt_zero64, BitVec.add_zero], trivial⟩
  refine exec_then (infix_of b37_in_code (by simp [b37]) hp) shareExtend.run hwf (fun _ _ ↦ rfl) hm fun t ht hpt ↦ ?_
  have hw : W01 80 88 144008 144016 shareExtend.out := by decide
  have hmid : Mid 80 shareExtend.out := by decide
  have hbus := pre_bus h
  have hbn : NativeRustcVm.NoWrap (reg m0 .rdx) busBytes := hbus.2.1
  have dstOff : Apart dest (8 + 24 * 67) (stackBelow m0 NN) (NN + 8) := by
    have hn : (reg m0 .rdx).toNat + 153560 ≤ 2 ^ 64 := by simpa only [NativeRustcVm.NoWrap, busBytes_eq] using hbn
    have e : dest.toNat = (reg m0 .rdx).toNat + 144008 := by
      unfold dest
      rw [busBytecodePointOff_eq, toNat_off (by omega)]
    exact NativeRustcVm.Apart.mono hbus.2.2.2.2.1 (by rw [e]; omega)
      (by rw [e, busBytes_eq]; omega) le_rfl le_rfl
  have subBus : busBytecodePointOff + (8 + 24 * 67) ≤ busBytes := by
    rw [busBytecodePointOff_eq, busBytes_eq]
    decide
  have hdest : ∀ q, InRange dest (8 + 24 * 67) q → outs m0 q := fun q hq ↦
    .inr (.inl (inRange_of_off hbn subBus hq))
  have hs : NativeRustcVm.SameOutside d.dmem t.data.dmem
      (fun q ↦ InRange (fb m0) 7168 q ∨ InRange (reg m0 .rdx) busBytes q) := by
    intro q hq
    refine ht.get?_mem0 hwf fun hw' ↦ hq (written_fb1 hS N_ge ?_ hbn hw')
    intro w hW
    rcases hw w hW with hl | hr
    · exact .inl ⟨hl.1, by omega⟩
    · exact .inr ⟨hr.1, by rw [busBytes_eq]; omega⟩
  have hft : St m0 80 t.data := fr.blk hS hwf ht hmid
    (fun q hq ↦ wr1 hS hw (by decide) (by rw [busBytes_eq]; decide) hbn
      (fun _ hb ↦ .inr (.inl hb)) hq)
  have hkeep : KeepIv fpIv m0 d.dmem t.data.dmem :=
    keepIv_block hwf ht (writesIn_of_mid hmid) (W01.reg0 hw) (by decide) (by decide)
  have Ft := F.keep hkeep
  have ⟨hts', hcl'⟩ := tc_keep h (ht.kept hwf) hs (fun q hq ↦ hq.elim
    (fun hf ↦ .inl (frame_stack hS hf)) .inr) hts hcl
  have hlen : reg t.data .rdx = bp.size.toUInt64.toBitVec := (ht.regs .rdx (.reg .rdx) rfl).trans len
  have htSize : (reg t.data .rdx).toNat = bp.size := by rw [hlen, toNat_u64 (by omega)]
  have htPtr : reg t.data .rsi = loc m0 272 := (ht.regs _ _ rfl).trans (eval_ptr0 272)
  have htDst : reg t.data .rdi = dest := by
    rw [show reg t.data .rdi = _ from ht.regs _ _ rfl, NativeRustcVmX64.Arrays.eval_add,
      NativeRustcVmX64.Arrays.eval_load, load_loc F.wordBus, UInt64.toBitVec_ofBitVec,
      NativeRustcVmX64.Arrays.eval_lit, ← busBytecodePointOff_eq]
  have hzero : WordAt t.data.dmem dest 0 := by
    rw [show dest = off (reg m0 .rdx) 144008 from congrArg (off (reg m0 .rdx)) busBytecodePointOff_eq]
    exact wordAt_write ht (r := 1) (o := 144008) (v := .lit 0) rfl
      (by rw [busBytes_eq]; decide) (by decide)
  have hpt' : EWsAt t.data.dmem (loc m0 272) bp.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hpAt
      (keepB hwf ht (writesIn_of_mid hmid)
        (n := 24 * bp.size) (by omega) (miss01 hw (.inr (by decide)))) (by simp)
  have he : 7168 - 80 + bufEWExtendStack ≤ NN := le_ext
  have hdestN : NativeRustcVm.NoWrap dest (8 + 24 * 67) := by
    unfold dest NativeRustcVm.NoWrap
    have hn : (reg m0 .rdx).toNat + 153560 ≤ 2 ^ 64 := by simpa only [NativeRustcVm.NoWrap, busBytes_eq] using hbn
    rw [busBytecodePointOff_eq, toNat_off (by omega)]
    omega
  refine callF h (c := 80) (Nc := bufEWExtendStack) (lo := 0) (len := 0) (by decide) he (by decide)
    (X := InRange dest (8 + 24 * 67)) (fun _ hq ↦ .inl (hdest _ hq)) hext hft hpt ?_ ?_
    fun u hu hq hsame hsv ↦ ?_
  · unfold BufEWExtendPre
    rw [htDst, htPtr, htSize, NativeRustcVm.wordOf_of_wordAt hzero]
    have hl := cal_localIn h hft (by decide) he (j := 272) (n := 24 * bp.size) (by decide) (by omega)
    refine ⟨cal_stack h hft (by decide) he, by decide, ⟨?_, hdestN⟩, hl.1,
      apart_loc hS dstOff (by omega), (cal_in h hft (by decide) he ⟨⟨?_, hdestN⟩, dstOff⟩).2, hl.2⟩
    · exact mapped_off (Mapped.keeps hbus.1 hft.frame.kept) subBus
    · exact mapped_off hbus.1 subBus
  · intro u hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hx ↦ ?_, hq.2.2⟩
    rw [htDst] at hx
    exact hx.elim .inr .inl
  · have hb : (NativeRustcVm.wordOf t.data.dmem dest).toNat = 0 := by rw [NativeRustcVm.wordOf_of_wordAt hzero]; rfl
    have hbuf : NativeRustcVm.bufEWOf t.data.dmem dest = [] := by
      unfold NativeRustcVm.bufEWOf
      rw [hb]
      rfl
    have hslice : (slice t.data (loc m0 272) (reg t.data .rdx)).toList = bp.toList := by
      unfold slice
      rw [htSize, ← Array.length_toList (xs := bp), NativeRustcVm.ewsOf_of_ewsAt hpt', List.toList_toArray]
    have hout := hq.1
    rw [htDst, htSize, hb, ite_eq_left (by omega), htPtr, hbuf, hslice, List.nil_append] at hout
    obtain ⟨hal, hbp⟩ := hout
    have huKeep : KeepIv fpIv m0 t.data.dmem u.dmem := by
      refine keepIv_call hS hft.frame.sp (by decide) he hsame (by decide) (by decide) fun j hj hh ↦ ?_
      exact clOutFrame h (inIv_lt (by decide) hj) (hdest _ hh)
    have ⟨hs4, hcl4⟩ := tc_keep h hq.2.2.2 hsame
      (fun q hx ↦ hx.elim (fun hs ↦ .inl (callee_stack hS hft.frame.sp (by decide) he hs))
        (fun hb ↦ .inr (inRange_of_off hbn subBus hb))) hts' hcl'
    have hsreg : Keeps cs shareExtend.out := by decide
    have ru (r : Reg64) (hc : r ∈ claimRegs) : reg u r = reg d r := by
      exact (hsv r (claimRegs_saved r hc).1).trans
        (hsreg.reg ht (claimRegs_saved r hc).2.1)
    rw [Nat.add_assoc, b37_next]
    refine testAlPhase hp h b38_in_code (by simp [b38]) b38_next run_b38 (by decide) hu hal
      fun z hz hd hk ↦ next ⟨hz, hrun, hd ▸ Ft.keep huKeep, hd ▸ hbp, hd ▸ hcl4, hd ▸ hs4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hk .rbx (by simp [nsp])).trans ((ru .rbx (by simp)).trans hregs.rbx)
    · exact (hk .r12 (by simp [nsp])).trans ((ru .r12 (by simp)).trans hregs.r12)
    · exact (hk .r13 (by simp [nsp])).trans ((ru .r13 (by simp)).trans hregs.r13)
    · exact (hk .r14 (by simp [nsp])).trans ((ru .r14 (by simp)).trans hregs.r14)
    · exact (hk .r15 (by simp [nsp])).trans ((ru .r15 (by simp)).trans hregs.r15)
    · exact (hk .rbp (by simp [nsp])).trans ((ru .rbp (by simp)).trans hregs.rbp)

private theorem shareResult (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hext : ByteExtend) (next : FpCont a s0 L m0 k)
    {d : MachineData} {w pt tv mem : Array EW} {beta mf bf : EW} {s : TState}
    (fr : St m0 88 d) (hrun : ShareRun s0 L w pt tv mem beta mf bf s)
    (A : ClaimCore m0 L w pt tv beta d.dmem)
    (h104 : WordAt d.dmem (loc m0 104) (min L.logBytecode pt.size).toUInt64)
    (hmem : EWsAt d.dmem (loc m0 2000) mem.toList) (msz : mem.size = 3)
    (hmf : EWAt d.dmem (loc m0 224) mf) (hbf : EWAt d.dmem (loc m0 248) bf)
    (h88 : WordAt d.dmem (loc m0 88) (UInt64.ofBitVec (loc m0 2320)))
    (regs : ShareRegs m0 L pt d) (hcl : ClaimsWAt d.dmem (reg m0 .rcx) (claimsOf L pt mem mf bf))
    (hout : OptShareAt d.dmem (loc m0 112) (((bytecodeShare w (pt.extract 0 L.logBytecode)).run s).map (·.1)))
    (hpout : ∀ x s', (bytecodeShare w (pt.extract 0 L.logBytecode)).run s = some (x, s') →
      EWsAt d.dmem (loc m0 272) x.2.1.toList ∧ TStateAt d.dmem (reg m0 .rdi) a s') :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b35Offset)⟩ := by
  have hS := pre_stack h
  cases he : (bytecodeShare w (pt.extract 0 L.logBytecode)).run s with
  | none =>
    have hzero : WordAt d.dmem (loc m0 112) 0 := by rw [he] at hout; exact hout
    have hz : (tag32 112).eval (frameEnv m0 d 7168 [] (fun _ ↦ 0) 0) = true := by
      have hh := load4_of_tag (env := frameEnv m0 d 7168 [] (fun _ ↦ 0) 0) (r := 0)
        (w := 0) (.inl rfl) hzero
      change (!CmpOp.apply .eq .W32 ((frameEnv m0 d 7168 [] (fun _ ↦ 0) 0).load 0 112 4) 1#64) = true
      rw [hh]
      rfl
    exact phaseTest hp h b35_in_code (by simp [b35]) b35_next run_b35 (by decide) fr
      (fun _ ↦ by rw [hrun, he]; rfl) fun _ _ _ _ hn ↦ by
        change (tag32 112).eval _ = false at hn
        rw [hz] at hn
        cases hn
  | some out =>
    obtain ⟨⟨share, bp, bv⟩, s4⟩ := out
    rw [he] at hout
    obtain ⟨htag, hvshare, hlen, hbv⟩ := hout
    obtain ⟨hbp, hs4⟩ := hpout _ _ he
    have hbpLen := bytecodeShare_size he
    have psz := A.psz
    have bpCap : bp.size ≤ 67 := by
      change bp.size = (pt.extract 0 L.logBytecode).size + 4 at hbpLen
      rw [Array.size_extract] at hbpLen
      omega
    have hr : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf share bp bv, s4) := by
      rw [hrun, he]; rfl
    refine phaseTest hp h b35_in_code (by simp [b35]) b35_next run_b35 (by decide) fr
      (fun hf ↦ by
        change (tag32 112).eval _ = true at hf
        rw [tag32_false htag] at hf
        cases hf) fun u fu hd hk _ ↦ ?_
    have uregs := regs.keep (fun r hm ↦ hk r (claimRegs_saved r hm).2.2)
    have hw : W0 184 2096 (after b36 (fS 88)) := by decide
    have hm : Mid 88 (after b36 (fS 88)) := by decide
    refine claimBlock h (infix_of b36_in_code (by simp [b36]) hp) run_b36 (after_eq run_b36 ▸ hm)
      (after_eq run_b36 ▸ hw) (by decide) fu fun z fz hz hs hpc ↦ ?_
    have hwf := wf0 h fu.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b36Offset + b36.length)).toBitVec)
    have kv : KeepIv (shareIv ++ [(88, 96), (272, 1880)]) m0 u.dmem z.data.dmem :=
      keepIv_block' hwf hz (writesIn_of_mid (after_eq run_b36 ▸ hm)) (by decide) (by decide +kernel)
    have kv' : KeepIv shareIv m0 d.dmem z.data.dmem := fun j ⟨p, hp, hl, hh⟩ ↦
      hd ▸ kv j ⟨p, List.mem_append_left _ hp, hl, hh⟩
    have hbp' : EWsAt z.data.dmem (loc m0 272) bp.toList := NativeRustcVm.Tables.EWsAt.of_same (hd ▸ hbp)
      (kv.sameIn (lo := 272) (hi := 1880) (n := 24 * bp.size) (by simp) (by decide) (by omega)) (by simp)
    have hlen' : WordAt u.dmem (loc m0 144) bp.size.toUInt64 := by rw [hd]; simpa only [off_off] using hlen
    have hvshare' : EWAt u.dmem (loc m0 120) share := by rw [hd]; simpa only [off_off] using hvshare
    have hbv' : EWAt u.dmem (loc m0 152) bv := by rw [hd]; simpa only [off_off] using hbv
    have hshZ := clCopyEW hz (src := 120) (dst := 2072) (by decide) hvshare' (by decide) (by decide) (by decide)
    have hbvZ := clCopyEW hz (src := 152) (dst := 1952) (by decide) hbv' (by decide) (by decide) (by decide)
    have h184 : WordAt z.data.dmem (loc m0 184) pt.size.toUInt64 := by
      have hw := wordAt_write hz (r := 0) (o := 184) (v := .reg .r12) rfl (by decide) (by decide)
      change WordAt z.data.dmem (loc m0 184) (UInt64.ofBitVec (reg u .r12)) at hw
      rwa [uregs.r12, UInt64.ofBitVec_toBitVec] at hw
    have F : FpMem m0 L w pt tv mem beta mf bf share bv z.data.dmem :=
      ⟨A.keep (fun j ⟨p, hp, hl, hh⟩ ↦ kv' j ⟨p, List.mem_append_left _ hp, hl, hh⟩),
        NativeRustcVm.Layout.WordAt.of_same (hd ▸ h88)
          (kv.sameIn (lo := 88) (hi := 96) (by simp) (by decide) (by decide)) le_rfl,
        NativeRustcVm.Layout.WordAt.of_same h104
          (kv'.sameIn (lo := 104) (hi := 112) (by simp) (by decide) (by decide)) le_rfl, h184,
        NativeRustcVm.Tables.EWsAt.of_same hmem
          (kv'.sameIn (lo := 2000) (hi := 2072) (n := 72) (by simp) (by decide) (by decide))
          (by rw [Array.length_toList, msz]), msz,
        NativeRustcVm.Layout.EWAt.of_same hmf
          (kv'.sameIn (lo := 224) (hi := 272) (n := 24) (by simp) (by decide) (by decide)) le_rfl,
        NativeRustcVm.Layout.EWAt.of_same hbf
          (kv'.sameIn (lo := 224) (hi := 272) (n := 24) (by simp) (by decide) (by decide)) le_rfl,
        hshZ, hbvZ⟩
    have hew : Keeps cs (after b36 (fS 88)) := by decide
    have zregs := uregs.keep (fun r hh ↦ (after_eq run_b36 ▸ hew).reg hz (claimRegs_saved r hh).2.1)
    have ⟨zt, zcl⟩ := tc_keep h (hz.kept hwf) hs (fun _ hq ↦ .inl (frame_stack hS hq)) (hd ▸ hs4) (hd ▸ hcl)
    have zlen : reg z.data .rdx = bp.size.toUInt64.toBitVec := (hz.regs _ (.load 0 144 8) rfl).trans (load_loc hlen')
    have hlt : (bp.size.toUInt64.toBitVec).toNat < (68#64).toNat := by rw [toNat_u64 (by omega)]; exact Nat.lt_succ_of_le bpCap
    have zpc : z.pc = Host.addrOf (k + b36Offset + b36.length) := by
      unfold PcOk at hpc
      change (z.pc = if !CmpOp.apply .ult .W64
        ((frameEnv m0 u 7168 [] (fun _ ↦ 0) (Host.addrOf (k + b36Offset + b36.length)).toBitVec).load 0 144 8)
        68#64 then Kraken.Labels.label! lF else Host.addrOf (k + b36Offset + b36.length)) at hpc
      rwa [load_loc hlen', cl_ult, decide_eq_true hlt] at hpc
    exact at_pc (nextBlock zpc b36_next) (extendByte hp h hext next fz hr F hbp' bpCap zlen zt zcl zregs)

private theorem share_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hbs : ByteShareSpec a) (hext : ByteExtend) (next : FpCont a s0 L m0 k)
    {d : MachineData} {w pt tv mem : Array EW} {beta mf bf : EW} {s : TState}
    (A : ClSt a L m0 w pt tv mem beta mf bf s (claimsOf L pt mem mf bf) d)
    (hRun : ShareRun s0 L w pt tv mem beta mf bf s) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b34Offset)⟩ := by
  have hS := pre_stack h
  have psz := A.sm.psz
  have hw : W0 80 1880 shareBegin.out := by decide +kernel
  have hm : Mid 80 shareBegin.out := by decide +kernel
  refine claimBlock h (infix_of b34_in_code (by simp [b34]) hp) shareBegin.run hm hw (by decide)
    A.fr fun t hf ht hs hpc ↦ ?_
  have hwf := wf0 h A.fr.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b34Offset + b34.length)).toBitVec)
  have k₁ : KeepIv shareIv m0 d.dmem t.data.dmem := keepIv_block' hwf ht
    (writesIn_of_mid hm) (by decide) (by decide +kernel)
  have C₁ := A.sm.toClaimCore.keep (fun j ⟨p, hp, hl, hh⟩ ↦ k₁ j ⟨p, List.mem_append_left _ hp, hl, hh⟩)
  have ⟨hts, hcl⟩ := tc_keep h (ht.kept hwf) hs (fun _ hx ↦ .inl (frame_stack hS hx)) A.ts A.cl
  have h88 : WordAt t.data.dmem (loc m0 88) (UInt64.ofBitVec (loc m0 2320)) := by
    have hv := wordAt_write ht (r := 0) (o := 88) (v := .reg .rbx) rfl (by decide) (by decide)
    change WordAt t.data.dmem (loc m0 88) (UInt64.ofBitVec (reg d .rbx)) at hv
    rwa [A.regs.rbx] at hv
  have eo : reg t.data .rdi = loc m0 112 := (ht.regs _ _ rfl).trans (eval_ptr0 112)
  have et : reg t.data .rsi = reg m0 .rdi := (ht.regs _ (.reg .r13) rfl).trans A.regs.r13
  have ew : reg t.data .rdx = loc m0 3832 := (ht.regs _ _ rfl).trans (eval_ptr0 3832)
  have ex : reg t.data .rcx = loc m0 2320 := (ht.regs _ (.reg .rbx) rfl).trans A.regs.rbx
  have en : reg t.data .r8 = (min L.logBytecode pt.size).toUInt64.toBitVec :=
    (ht.regs _ (.load 0 104 8) rfl).trans (load_loc A.sm.w104)
  have ep : reg t.data .r9 = loc m0 272 := (ht.regs _ _ rfl).trans (eval_ptr0 272)
  have n8 : (reg t.data .r8).toNat = min L.logBytecode pt.size := by rw [en, toNat_u64 (by omega)]
  have regs₁ : ShareRegs m0 L pt t.data :=
    ⟨(ht.regs _ _ rfl).trans (eval_ptr0 3832), (ht.regs _ (.reg .rbp) rfl).trans A.regs.rbp,
      (ht.regs _ (.reg .r12) rfl).trans A.regs.r12, (ht.regs _ (.reg .r13) rfl).trans A.regs.r13,
      (ht.regs _ (.reg .r14) rfl).trans A.regs.r14, (ht.regs _ (.reg .r15) rfl).trans A.regs.r15⟩
  have hle : 7168 - 80 + bytecodeShareStack ≤ NN := le_share
  have Ato {j n : Nat} (hjn : j + n ≤ 7168) : Apart (loc m0 j) n (reg m0 .rdi) tstateBytes :=
    Apart.symm' (apart_loc hS (pre_tok h).1 hjn)
  have blockNW : NativeRustcVm.NoWrap (loc m0 112) 1768 :=
    (cal_local h hf (by decide) hle (j := 112) (n := 1768) (by decide) (by decide)).2.1
  let R := fun q ↦ InRange (loc m0 112) 64 q ∨ InRange (loc m0 272) (24 * sharePointSlots) q ∨
    InRange (reg m0 .rdi) tstateBytes q
  refine callF h (c := 80) (Nc := bytecodeShareStack) (lo := 112) (len := 1768)
    (X := R) (by decide) hle (by decide) (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (inRange_mono hq (by decide))
      · exact .inr (inRange_of_off blockNW (o := 160) (l := 24 * sharePointSlots) (by decide)
          (by rw [off_off]; exact hq))
      · exact .inl (.inl hq)) (hbs s) hf hpc ?_ ?_ fun u hu hq hsame hsv ↦ ?_
  · unfold BytecodeSharePre
    rw [eo, et, ew, ex, ep, n8]
    refine ⟨cal_stack h hf (by decide) hle, cal_rc h hf (by decide) hle, hts, cal_tok h hf (by decide) hle,
      cal_localIn h hf (by decide) hle (by decide) (by decide), by unfold busPointCap; omega,
      ?_, cal_local h hf (by decide) hle (by decide) (by decide),
      cal_local h hf (by decide) hle (by decide) (by decide),
      loc_apart hS (by decide) (by decide) (.inl (by decide)),
      loc_apart hS (by decide) (by omega) (.inl (by decide)),
      Ato (by decide), Ato (by omega), cal_got h hf (by decide) hle (by decide) ?_⟩
    · unfold SliceOk
      rw [n8]
      exact cal_localIn h hf (by decide) hle (by decide) (by omega)
    · intro l hl b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
      · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
      · exact got_apart_frame (pre_got h) hS hl N_ge (ob := 112) (len := 64) (by decide)
      · exact got_apart_frame (pre_got h) hS hl N_ge (ob := 272) (len := 24 * sharePointSlots) (by decide)
      · exact got_apart_frame (pre_got h) hS hl N_ge (ob := 3832) (len := 24 * 16) (by decide)
      · exact got_apart_frame (pre_got h) hS hl N_ge (ob := 2320) (len := 24 * min L.logBytecode pt.size) (by omega)
      · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
  · intro u hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ ?_, hq.2.2.2⟩
    rw [eo, et, ep] at hq'
    rcases hq' with hq' | hq' | hq' | hq'
    · exact .inr (.inl hq')
    · exact .inr (.inr (.inl hq'))
    · exact .inr (.inr (.inr hq'))
    · exact .inl hq'
  · obtain ⟨hout, hnext, -, hkept⟩ := hq
    have hw' : (NativeRustcVm.ewsOf t.data.dmem (loc m0 3832) 16).toArray = w := by
      have hh := NativeRustcVm.ewsOf_of_ewsAt C₁.weights
      rw [Array.length_toList, C₁.wsz] at hh
      rw [hh, Array.toArray_toList]
    rw [eo, ew, ex, en, hw', localSlice C₁.ptAt psz] at hout
    rw [et, ep, ew, ex, en, hw', localSlice C₁.ptAt psz] at hnext
    have hsp : rspOf t.data = loc m0 80 := hf.frame.sp
    have k₂ : KeepIv (shareIv ++ [(88, 96)]) m0 t.data.dmem u.dmem := by
      refine keepIv_call hS hsp (by decide) hle hsame (by decide) (by decide) fun j hj hx ↦ ?_
      rcases hx with hx | hx | hx
      · exact loc_notIn hS (by have := inIv_lt (B := 7168) (by decide) hj; omega) (by decide)
          (inIv_apart (o := 112) (n := 64) (by decide) hj) hx
      · exact loc_notIn hS (by have := inIv_lt (B := 7168) (by decide) hj; omega) (by decide)
          (inIv_apart (o := 272) (n := 24 * sharePointSlots) (by decide) hj) hx
      · exact clOutFrame h (inIv_lt (B := 7168) (by decide) hj) (.inl hx)
    have h88u := NativeRustcVm.Layout.WordAt.of_same h88
      (k₂.sameIn (lo := 88) (hi := 96) (by simp) (by decide) (by decide)) le_rfl
    have keep : KeepIv shareIv m0 d.dmem u.dmem := k₁.trans fun j ⟨p, hm, hl, hh⟩ ↦
      k₂ j ⟨p, List.mem_append_left _ hm, hl, hh⟩
    have hclu : ClaimsWAt u.dmem (reg m0 .rcx) (claimsOf L pt mem mf bf) := by
      refine NativeRustcVm.Tables.ClaimsWAt.of_same hcl (Same.of_sameOutside hsame fun j hj hj' ↦ ?_)
      have hc := pre_cl h
      have hno : ¬InRange (stackBelow m0 NN) NN (reg m0 .rcx + BitVec.ofNat 64 j) := fun hs ↦
        NativeRustcVm.Apart.not_inRange_add hc.2.2.2.2.1 hc.2.1 (noWrap_stackBelow hS) hj
          (inRange_mono hs (by omega))
      rcases hj' with hj' | hj' | hj' | hj'
      · exact hno (callee_stack hS hsp (by decide) hle hj')
      · exact hno (loc_stack hS (by decide) hj')
      · exact hno (loc_stack hS (by decide) hj')
      · exact NativeRustcVm.Apart.not_inRange_add hc.2.2.1 hc.2.1 (pre_ts h).footprint.1.2 hj hj'
    have cm := A.sm.toClaimCore.keep (fun j ⟨p, hp, hl, hh⟩ ↦ keep j ⟨p, List.mem_append_left _ hp, hl, hh⟩)
    have h104 := NativeRustcVm.Layout.WordAt.of_same A.sm.w104
      (keep.sameIn (lo := 104) (hi := 112) (by simp) (by decide) (by decide)) le_rfl
    have hmem := NativeRustcVm.Tables.EWsAt.of_same A.sm.memory
      (keep.sameIn (lo := 2000) (hi := 2072) (n := 72) (by simp) (by decide) (by decide))
      (by rw [Array.length_toList, A.sm.msz])
    have hmf := NativeRustcVm.Layout.EWAt.of_same A.sm.mfAt
      (keep.sameIn (lo := 224) (hi := 272) (n := 24) (by simp) (by decide) (by decide)) le_rfl
    have hbf := NativeRustcVm.Layout.EWAt.of_same A.sm.bfAt
      (keep.sameIn (lo := 224) (hi := 272) (n := 24) (by simp) (by decide) (by decide)) le_rfl
    rw [Nat.add_assoc, b34_next]
    exact shareResult hp h hext next hu hRun cm h104 hmem A.sm.msz hmf hbf h88u
      (regs₁.keep (fun r hr ↦ hsv r (claimRegs_saved r hr).1)) hclu hout hnext

/-- The four remaining pushes, followed by the bytecode share. -/
theorem claims_rest (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hclaim : PushClaimSpec) (hbs : ByteShareSpec a) (hext : ByteExtend) (next : FpCont a s0 L m0 k)
    {d : MachineData} {w pt tv mem : Array EW} {beta mf bf : EW} {s : TState}
    (A : ClSt a L m0 w pt tv mem beta mf bf s #[⟨0, pt.extract 0 L.logMemory, mem.getD 0 0⟩] d)
    (hal : boolRet d = 1) (hr : ShareRun s0 L w pt tv mem beta mf bf s) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b25Offset)⟩ := by
  have lm := (pre_lay h).log_memory_le
  have lb := (pre_lay h).log_bytecode_le
  refine pushTest hp h b25_in_code (by simp [b25]) b25_next run_b25 (by decide) A hal fun _ A₁ ↦ ?_
  refine pushBlock hp h hclaim b26_in_code (by simp [b26]) b26_next run_b26
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) lm (by decide) (by decide)
    A₁ (by simp [claimCap]) (claimMemValue A₁.sm.memory A₁.sm.msz (i := 1) (by decide)) A₁.regs.r15 fun _ A₂ hal₂ ↦ ?_
  refine pushTest hp h b27_in_code (by simp [b27]) b27_next run_b27 (by decide) A₂ hal₂ fun _ A₃ ↦ ?_
  refine pushBlock hp h hclaim b28_in_code (by simp [b28]) b28_next run_b28
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) lm (by decide) (by decide)
    A₃ (by simp [claimCap]) (claimMemValue A₃.sm.memory A₃.sm.msz (i := 2) (by decide)) A₃.regs.r15 fun _ A₄ hal₄ ↦ ?_
  refine pushTest hp h b29_in_code (by simp [b29]) b29_next run_b29 (by decide) A₄ hal₄ fun _ A₅ ↦ ?_
  refine pushBlock hp h hclaim b30_in_code (by simp [b30]) b30_next run_b30
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) lm (by decide) (by decide)
    A₅ (by simp [claimCap]) A₅.sm.mfAt A₅.regs.r15 fun _ A₆ hal₆ ↦ ?_
  refine pushTest hp h b31_in_code (by simp [b31]) b31_next run_b31 (by decide) A₆ hal₆ fun _ A₇ ↦ ?_
  refine pushBlock hp h hclaim b32_in_code (by simp [b32]) b32_next run_b32
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) lb (by decide) (by decide)
    A₇ (by simp [claimCap]) A₇.sm.bfAt (load_loc A₇.sm.w104) fun _ A₈ hal₈ ↦ ?_
  refine pushTest hp h b33_in_code (by simp [b33]) b33_next run_b33 (by decide) A₈ hal₈ fun _ A₉ ↦ ?_
  refine share_spec hp h hbs hext next ?_ hr
  rw [claimsOf_limbs A₉.sm.msz]
  exact A₉

end
end NativeRustcVmX64.Bus.VerifyBusBalance
