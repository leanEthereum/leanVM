module

public import NativeRustcVmArm.Code.Vm.AccumulateSide.Names
public import NativeRustcVmArm.Code.Vm.BufEW63Extend.Names
public import NativeRustcVmArm.Code.Vm.BytecodeShare.Names
public import NativeRustcVmArm.Code.Vm.BufEW67Extend.Names
public import NativeRustcVmArm.Code.Vm.Kpow.Names
public import NativeRustcVmArm.Code.Vm.VerifyBusBalanceClosure0.Names
public import NativeRustcVmArm.Bus.VerifyBusBalance.SharePre

/-!
# `verify_bus_balance`'s bytecode share

From `b32` (`k + NativeRustcVmArm.Vm.VerifyBusBalance.b32Offset`), after the claims: `b32`
empties the bytecode point and calls `bytecode_share`; `b33` checks its tag; `b34` keeps the share
at `5264`, the claimed value in X23, X26, and checks the point's length (`< 68`); `b35` keeps the
bus point's address at `112`, empties the bus's bytecode point and calls `Buf<EW, 67>::extend`
with the bytecode point; `b36` checks it; then the push side (`share_spec`).
-/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

/-- **The bytecode share** (`b32`, `k + NativeRustcVmArm.Vm.VerifyBusBalance.b32Offset`). -/
theorem share_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hbs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.BytecodeShare.entryLabel) (BytecodeSharePre a s)
      (BytecodeSharePost a s))
    (hext67 : Spec (Labels.label NativeRustcVmArm.Vm.BufEW67Extend.entryLabel) (BufEWExtendPre 67)
      (BufEWExtendPost 67))
    (hkp : Spec (Labels.label NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63))
    (hfc : Spec (Labels.label NativeRustcVmArm.Vm.VerifyBusBalanceClosure0.entryLabel) FpClosurePre FpClosurePost)
    {w pt tv mem : Array EW} {beta mf bf : EW} {s3 : TState} {m : MachineData}
    (A : AtShare a s0 L m0 w pt tv mem beta mf bf s3 m) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyBusBalance.b32Offset)⟩ := by
  have hS := pre_stack h
  have hN := hS.2.1
  have c := ctx h
  have hbus := pre_bus h
  have hbnw := hbus.2.1
  have hpsz := A.mem'.psz
  have hlb := (pre_lay h).log_bytecode_le
  have n4 : (min L.logBytecode pt.size).toUInt64.toNat = min L.logBytecode pt.size :=
    UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  -- `b32`: the bytecode point emptied; `bytecode_share`.
  have hwf1 := Bus.wf_frame hS N_ge A.fr.kept
  have hm1 := Bus.match_frame hS N_ge rfl A.fr.sp
  refine exec_then (b32_in_code.trans hp.1 (by simp [b32])) run_b32 hwf1 hm1
    fun st1 hm1' hpc1 ↦ ?_
  have hfr1 : Fr m0 5504 verifyBusBalanceStack slots keep (outs m0) st1.data :=
    Bus.Fr.block A.fr hN N_ge hm1' hwf1 rfl (by decide +kernel) (by decide) slots_le
  have ks1 : KeepIv shareIv m0 m.dmem st1.data.dmem :=
    keepIv_block hm1' hwf1 (sizes := [5504]) rfl (by decide) (by decide +kernel)
  have sm1 := A.mem'.of_keep ks1
  have tc1 := keep_tc h (hm1'.kept hwf1) (hm1'.sameOutside hwf1)
    (fun q hq ↦ .inl (written_stack hS (by decide) hq)) A.ts A.cl
  have hat1 := Fr.at_ c hfr1 (outs_not_rc h)
  have R1 : RegsEq csL m st1.data := regsEq_block hm1' (by decide)
  have y0 : st1.data.regs.X0.toBitVec = loc m0 5280 := reg_ptr (x := .X0) 5280 hm1' rfl
  have y1 : st1.data.regs.X1 = m0.regs.X0 := (reg_of hm1' (r := .X1) (r' := .X23) rfl).trans A.x23
  have y2 : st1.data.regs.X2.toBitVec = loc m0 2840 := reg_ptr (x := .X2) 2840 hm1' rfl
  have y3 : st1.data.regs.X3 = UInt64.ofBitVec (loc m0 3152) := by
    apply UInt64.toBitVec_inj.mp
    rw [show st1.data.regs.X3 = st1.data.regs.getXReg .X3 from rfl,
      reg_of hm1' (r := .X3) (r' := .X25) rfl, A.x25]
  have y4 : st1.data.regs.X4 = (min L.logBytecode pt.size).toUInt64 :=
    (reg_of hm1' (r := .X4) (r' := .X29) rfl).trans A.x29
  have y5 : st1.data.regs.X5.toBitVec = loc m0 4192 := reg_ptr (x := .X5) 4192 hm1' rfl
  have hpb : 16 * sharePointSlots = 1072 := rfl
  have hpre : BytecodeSharePre a s3 st1.data := by
    unfold BytecodeSharePre
    rw [y0, y1, y2, y3, y4, y5, n4, UInt64.toBitVec_ofBitVec, hpb]
    refine ⟨hfr1.stackOk hS rfl le_share, c.rcAt hat1 le_share, tc1.1, c.tstateOk hat1 le_share,
      loc_inOk h hfr1 le_share (by omega), by unfold busPointCap; omega,
      loc_inOk h hfr1 le_share (by omega), c.outOk hat1 le_share (o := 5280) (n := 48) (by omega),
      c.outOk hat1 le_share (o := 4192) (n := 1072) (by omega),
      loc_apart' hS (by omega) (by omega) (.inr (by omega)),
      loc_apart' hS (by omega) (by omega) (.inr (by omega)),
      c.apart_of_stack (o := 2840) (k := 256) (by omega) c.tok.1,
      c.apart_of_stack (o := 3152) (by omega) c.tok.1⟩
  simp only [PcOk] at hpc1
  refine Fr.callLocal (o := 4192) (n := 1136)
    (X := fun q ↦ InRange (loc m0 5280) 48 q ∨ InRange (loc m0 4192) 1072 q ∨
      InRange m0.regs.X0.toBitVec tstateBytes q)
    hfr1 hN le_share keep_callee (slots_lo (by omega)) (by omega) (outs_not_frame h)
    (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (loc_mono hS (by omega) (by omega) (by omega) hq)
      · exact .inr (loc_mono hS (by omega) (by omega) (by omega) hq)
      · exact .inl (.inl hq))
    (hbs a s3) hpc1 hpre
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun q hq' ↦ by
      rw [y0, y5, y1, hpb] at hq'
      rcases hq' with hq' | hq' | hq' | hq'
      · exact .inr (.inl hq')
      · exact .inr (.inr (.inl hq'))
      · exact .inr (.inr (.inr hq'))
      · exact .inl hq', hq.2.2.2⟩)
    fun m2 hfr2 hq2 hcs2 hs2 ↦ ?_
  have hW : (NativeRustcVm.ewsOf st1.data.dmem st1.data.regs.X2.toBitVec 16).toArray = w := by
    rw [y2]
    have := NativeRustcVm.ewsOf_of_ewsAt sm1.hw
    rw [Array.length_toList, sm1.wsz] at this
    rw [this]
  have hP : slice st1.data st1.data.regs.X3 st1.data.regs.X4 = pt.extract 0 L.logBytecode := by
    rw [y3, y4]; exact slice_prefix sm1.hpt hpsz _
  dsimp only [BytecodeSharePost] at hq2
  rw [hW, hP, y0, y5, y1, UInt64.toBitVec_ofBitVec] at hq2
  obtain ⟨hopt, hres, -, -⟩ := hq2
  -- what the call kept
  have stk2 : ∀ q, InRange (stackBelow st1.data bytecodeShareStack) bytecodeShareStack q →
      InRange (stackBelow m0 verifyBusBalanceStack) verifyBusBalanceStack q := fun q hq ↦
    callee_stack hS hfr1.sp le_share hq
  have ks2 : KeepIv shareIv m0 st1.data.dmem m2.dmem :=
    keepIv_call hS hfr1.sp le_share hs2 (by decide) fun j hj hq ↦ by
      have hj5 := inIv_lt (B := 4192) (by decide) hj
      rcases hq with hq | hq | hq
      · exact loc_not_loc hS (by omega) (by omega) (.inl (by omega)) hq
      · exact loc_not_loc hS (by omega) (by omega) (.inl (by omega)) hq
      · exact loc_not_ts h (by omega) hq
  have sm2 := sm1.of_keep ks2
  have hcl2 : ClaimsWAt m2.dmem m0.regs.X3.toBitVec (claimsOf L pt mem mf bf) := by
    refine NativeRustcVm.Tables.ClaimsWAt.of_same tc1.2 (Same.of_sameOutside hs2
      fun j hj hq ↦ ?_)
    have hc := (pre_cl h).2.1
    have hin : InRange m0.regs.X3.toBitVec claimsBytes
        (m0.regs.X3.toBitVec + BitVec.ofNat 64 j) :=
      NativeRustcVm.inRange_add hj (by unfold NoWrap at hc; rw [claimsBytes_eq] at hc hj ⊢; omega)
    rcases hq with hq | hq | hq | hq
    · exact NativeRustcVm.Apart.not_inRange (pre_cl h).2.2.2.2.1 hc (Bus.stack_noWrap hS) hin
        (stk2 _ hq)
    · exact cl_not_loc h hin (by omega) hq
    · exact cl_not_loc h hin (by omega) hq
    · exact NativeRustcVm.Apart.not_inRange (pre_cl h).2.2.1 hc (pre_ts h).footprint.1.2 hin hq
  have R2 : RegsEq csL st1.data m2 := regsEq_call hcs2 (by decide)
  rw [NativeRustcVmArm.Vm.VerifyBusBalance.b32_length, NativeRustcVmArm.Vm.VerifyBusBalance.b32Length]
  cases hr : (bytecodeShare w (pt.extract 0 L.logBytecode)).run s3 with
  | none =>
    rw [hr] at hopt
    refine Fr.runBlock hS N_ge rfl hfr2 (b33_in_code.trans hp.1 (by simp [b33])) run_b33 rfl rfl
      (by decide) (by decide) fun st3 hfr3 _ _ hpc3 ↦ ?_
    refine fail_cond hp h hpc3 ?_ hfr3 (by rw [A.run, hr]; rfl)
    show CmpOp.apply .eq .W64 ((Env.ofMachine m2 [(base m0 5504, 5504)]).load 0 5280 8)
      (BitVec.ofNat 64 0) = true
    rw [Transcript.load_ofMachine rfl (show NativeRustcVm.WordAt m2.dmem (loc m0 5280) 0 from hopt),
      eq_lit_word _ (by decide)]
    rfl
  | some p =>
  obtain ⟨x, s4⟩ := p
  rw [hr] at hopt hres
  obtain ⟨o1, o2, o3, o4⟩ := hopt
  obtain ⟨hbp, hts4⟩ := hres x s4 rfl
  have hsz := bytecodeShare_size hr
  rw [Array.size_extract] at hsz
  have ns : x.2.1.size.toUInt64.toNat = x.2.1.size :=
    UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  have e2 := NativeRustcVm.ewAt_iff.mp o2
  have e4 := NativeRustcVm.ewAt_iff.mp o4
  have w5288 : NativeRustcVm.WordAt m2.dmem (loc m0 5288) x.1.c0 := by
    simpa only [off, NativeRustcVm.addr_add_add] using e2.1
  have w5296 : NativeRustcVm.WordAt m2.dmem (loc m0 5296) x.1.c1 := by
    simpa only [off, NativeRustcVm.addr_add_add] using e2.2
  have w5304 : NativeRustcVm.WordAt m2.dmem (loc m0 5304) x.2.1.size.toUInt64 := by
    simpa only [off, NativeRustcVm.addr_add_add] using o3
  have w5312 : NativeRustcVm.WordAt m2.dmem (loc m0 5312) x.2.2.c0 := by
    simpa only [off, NativeRustcVm.addr_add_add] using e4.1
  have w5320 : NativeRustcVm.WordAt m2.dmem (loc m0 5320) x.2.2.c1 := by
    simpa only [off, NativeRustcVm.addr_add_add] using e4.2
  have hrun : (verifyBusBalance L).run s0 =
      some (resultOf L w beta pt tv mem mf bf x.1 x.2.1 x.2.2, s4) := by
    rw [A.run, hr]; rfl
  -- `b33`: the share's tag.
  refine Fr.runBlock hS N_ge rfl hfr2 (b33_in_code.trans hp.1 (by simp [b33])) run_b33 rfl rfl
    (by decide) (by decide) fun st3 hfr3 hd3 hm3 hpc3 ↦ ?_
  have hc3 : SBool.eval (Env.ofMachine m2 [(base m0 5504, 5504)])
      (.cmp .eq .W64 (.load 0 5280 8) (.lit 0)) = false := by
    show CmpOp.apply .eq .W64 ((Env.ofMachine m2 [(base m0 5504, 5504)]).load 0 5280 8)
      (BitVec.ofNat 64 0) = false
    rw [Transcript.load_ofMachine rfl o1, eq_lit_word _ (by decide)]
    rfl
  have R3 : RegsEq csL m2 st3.data := regsEq_block hm3 (by decide)
  rw [← hd3] at w5288 w5296 w5304 w5312 w5320 hbp hts4 hcl2
  -- `b34`: the share kept, the claimed value read, the point's length checked.
  have hwf4 := Bus.wf_frame hS N_ge hfr3.kept
  have hm4 := Bus.match_frame hS N_ge rfl hfr3.sp
  refine exec_at (b34_in_code.trans hp.1 (by simp [b34])) run_b34 hwf4 (pass_cond hpc3 hc3) hm4
    fun st4 hm4' hpc4 ↦ ?_
  have hfr4 : Fr m0 5504 verifyBusBalanceStack slots keep (outs m0) st4.data :=
    Bus.Fr.block hfr3 hN N_ge hm4' hwf4 rfl (by decide) (by decide) slots_le
  have hsh4 : NativeRustcVm.EWAt st4.data.dmem (loc m0 5264) x.1 :=
    NativeRustcVm.ewAt_iff.mpr ⟨wr_eval hm4' (o := 5264) (by omega) (.load 0 5288 8) (by decide)
      (by
        show (Env.ofMachine st3.data _).load 0 5288 8 = _
        exact Transcript.load_ofMachine rfl w5288), by
      rw [NativeRustcVm.addr_add_add]
      exact wr_eval hm4' (o := 5272) (by omega) (.load 0 5296 8) (by decide) (by
        show (Env.ofMachine st3.data _).load 0 5296 8 = _
        exact Transcript.load_ofMachine rfl w5296)⟩
  have hc4 : SBool.eval (Env.ofMachine st3.data [(base m0 5504, 5504)])
      (.not (.cmp .ult .W64 (.load 0 5304 8) (.lit 68))) = false := by
    show (!CmpOp.apply .ult .W64 ((Env.ofMachine st3.data [(base m0 5504, 5504)]).load 0 5304 8)
      (BitVec.ofNat 64 68)) = false
    rw [Transcript.load_ofMachine rfl w5304, ult_lit_word _ (by decide), ns,
      decide_eq_true (by omega : x.2.1.size < 68)]
    rfl
  have R4 : RegsEq [.X19, .X20, .X21, .X22, .X24, .X25, .X27, .X28, .X29] st3.data
      st4.data := regsEq_block hm4' (by decide)
  have k4 : KeepIv [(120, 152), (176, 5264)] m0 st3.data.dmem st4.data.dmem :=
    keepIv_block hm4' hwf4 (sizes := [5504]) rfl (by decide) (by decide)
  have tc4 := keep_tc h (hm4'.kept hwf4) (hm4'.sameOutside hwf4)
    (fun q hq ↦ .inl (written_stack hS (by decide) hq)) hts4 hcl2
  have u2 : st4.data.regs.X2 = x.2.1.size.toUInt64 := reg_ld' (x := .X2) hm4' rfl w5304
  have u23 : st4.data.regs.getXReg .X23 = x.2.2.c0 := reg_ld' hm4' rfl w5312
  have u26 : st4.data.regs.getXReg .X26 = x.2.2.c1 := reg_ld' hm4' rfl w5320
  have R14 : RegsEq [.X19, .X20, .X21, .X22, .X24, .X25, .X27, .X28, .X29] m st4.data :=
    fun r hr ↦ by
      have hr' : r ∈ csL := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h']
      rw [R4 r hr, R3 r hr', R2 r hr', R1 r hr']
  -- `b35`: the bus point's address kept, the bytecode point emptied, `extend`.
  have hwf5 : (Env.ofMachine st4.data [(base m0 5504, 5504), (m0.regs.X2.toBitVec, 108864)]).WF :=
    Bus.wf_frame2 hS N_ge hfr4.kept ⟨hbus.1, hbus.2.1⟩ hbus.2.2.2.2.1
  have hm5 := match_frameW (n := 108864) hS N_ge rfl hfr4.sp (r := .X20)
    (by rw [R14 .X20 (by simp), A.x20])
  refine exec_at (b35_in_code.trans hp.1 (by simp [b35])) run_b35 hwf5 (pass_cond hpc4 hc4) hm5
    fun st5 hm5' hpc5 ↦ ?_
  have hfr5 : Fr m0 5504 verifyBusBalanceStack slots keep (outs m0) st5.data :=
    Fr.ofBlockW hfr4 hm5 hm5' hwf5 rfl rfl (fun r hr ↦ by simp at hr) rfl N_ge hN slots_le
      (writeOk_bus (by decide))
  have k5 : KeepIv [(120, 152), (176, 5264), (5264, 5280)] m0 st4.data.dmem st5.data.dmem :=
    keepIv_block hm5' hwf5 (sizes := [5504, 108864]) rfl (by decide) (by decide)
  have tc5 := keep_tc h (hm5'.kept hwf5) (hm5'.sameOutside hwf5)
    (fun q hq ↦ written_fb h (by decide) hq) tc4.1 tc4.2
  have R5 : RegsEq [.X19, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] st4.data
      st5.data := regsEq_block hm5' (by decide)
  have z20 : st5.data.regs.getXReg .X20 = m0.regs.X2 :=
    UInt64.toBitVec_inj.mp (by rw [hm5'.regs .X20 _ rfl, eval_ptr_off rfl]; simp)
  have w112 : NativeRustcVm.WordAt st5.data.dmem (loc m0 112)
      (UInt64.ofBitVec (m0.regs.X2.toBitVec + BitVec.ofNat 64 106704)) :=
    wr_eval hm5' (o := 112) (by omega) (.ptr 1 (106704 : Nat)) (by decide)
      (by rw [eval_ptr_off rfl]; rfl)
  have w0 : NativeRustcVm.WordAt st5.data.dmem (off m0.regs.X2.toBitVec 107768) 0 :=
    Transcript.wordAt_write hm5' (r := 1) (o := 107768) rfl (by decide) (v := .lit 0) (by decide)
  have v0 : st5.data.regs.X0.toBitVec = m0.regs.X2.toBitVec + BitVec.ofNat 64 107768 := by
    rw [show st5.data.regs.X0 = st5.data.regs.getXReg .X0 from rfl, hm5'.regs .X0 _ rfl,
      eval_ptr_off rfl]; rfl
  have v1 : st5.data.regs.X1.toBitVec = loc m0 4192 := reg_ptr (x := .X1) 4192 hm5' rfl
  have v2 : st5.data.regs.X2.toNat = x.2.1.size := by
    rw [show st5.data.regs.X2 = st5.data.regs.getXReg .X2 from rfl,
      reg_of hm5' (r := .X2) (r' := .X2) rfl]
    exact (congrArg UInt64.toNat u2).trans ns
  have hbo : ∀ o, o < 108864 →
      (m0.regs.X2.toBitVec + BitVec.ofNat 64 o).toNat = m0.regs.X2.toBitVec.toNat + o :=
    fun o ho ↦ NativeRustcVm.toNat_add_ofNat (by have : m0.regs.X2.toBitVec.toNat + busBytes ≤ 2 ^ 64 := hbnw; rw [busBytes_eq] at this; omega)
  have hbnw' : m0.regs.X2.toBitVec.toNat + 108864 ≤ 2 ^ 64 := hbnw
  have hw0 : NativeRustcVm.wordOf st5.data.dmem st5.data.regs.X0.toBitVec = 0 := by
    rw [v0]; exact NativeRustcVm.wordOf_of_wordAt w0
  have hbp5 : NativeRustcVm.EWsAt st5.data.dmem (loc m0 4192) x.2.1.toList := by
    refine NativeRustcVm.Tables.EWsAt.of_same hbp ((k4.trans (k5.mono (ivSub (by decide)))).sameIn (lo := 176) (hi := 5264)
      (by simp) (o := 4192) (n := 16 * x.2.1.size) (by omega) (by omega)) (by rw [Array.length_toList])
  have hloc5 := loc_toNat (m0 := m0) hS (o := 4192) (by omega)
  have hlocb : (loc m0 4192).toNat + 1072 ≤ m0.regs.SP.toNat := by rw [hloc5]; have := hS.2.1; have := N_ge; omega
  have hbap : Apart m0.regs.X2.toBitVec 108864 (stackBelow m0 verifyBusBalanceStack)
      verifyBusBalanceStack := hbus.2.2.2.2.1
  have hstk : (stackBelow m0 verifyBusBalanceStack).toNat = m0.regs.SP.toNat - 18304 := by
    rw [N_eq]; exact Sumcheck.toNat_stackBelow (by rw [← N_eq]; exact hN)
  rw [N_eq] at hbap hstk
  unfold Apart at hbap
  have hNv : 18304 ≤ m0.regs.SP.toNat := by have := hS.2.1; rw [N_eq] at this; exact this
  have hspl := m0.regs.SP.toNat_lt
  simp only [PcOk] at hpc5
  refine Fr.callSpec hfr5 hN le_ext keep_callee slots_le (outs_not_frame h) hext67 hpc5 ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q hq' ↦ ?_, hq.2.2⟩)
    fun m6 hfr6 hq6 hcs6 ↦ ?_
  · refine ⟨by rw [hw0]; decide, ⟨fun i hi ↦ hfr5.kept _ ?_, ?_⟩,
      ⟨fun i hi ↦ hfr5.kept _ ?_, ?_⟩, ?_⟩
    · rw [v0, NativeRustcVm.addr_add_add]; exact hbus.1 _ (by rw [busBytes_eq]; omega)
    · unfold NoWrap; rw [v0, hbo _ (by omega)]; omega
    · rw [v2] at hi; rw [v1]
      rw [NativeRustcVm.addr_add_add]
      exact (frame_mapped hS N_ge).1 _ (by omega)
    · unfold NoWrap; rw [v1, v2, hloc5]; omega
    · unfold Apart; rw [v0, v1, v2, hbo _ (by omega), hloc5]; omega
  · rcases hq' with hq' | hq'
    · right
      rw [v0] at hq'
      exact .inr (.inl (bus_sub hbnw (o := 107768) (n := 1080) (by rw [busBytes_eq]; omega) hq'))
    · left; exact hq'
  · obtain ⟨h6a, h6c, h6s⟩ := hq6
    have hle67 : (NativeRustcVm.wordOf st5.data.dmem st5.data.regs.X0.toBitVec).toNat +
        st5.data.regs.X2.toNat ≤ 67 := by rw [hw0, v2]; simp; omega
    simp only [hle67, ↓reduceIte] at h6a
    obtain ⟨h6x0, h6buf⟩ := h6a
    have h6c' : SameOutside st5.data.dmem m6.dmem (fun q ↦
        InRange (stackBelow st5.data bufExtendStack) bufExtendStack q ∨
          InRange st5.data.regs.X0.toBitVec (8 + 16 * 67) q) :=
      NativeRustcVm.SameOutside.mono h6c fun q hq ↦ hq.symm
    have hbe : NativeRustcVm.bufEWOf st5.data.dmem st5.data.regs.X0.toBitVec = [] := by
      unfold NativeRustcVm.bufEWOf; rw [hw0]; rfl
    have hsl : (slice st5.data st5.data.regs.X1 st5.data.regs.X2).toList = x.2.1.toList := by
      have := NativeRustcVm.ewsOf_of_ewsAt hbp5
      rw [Array.length_toList] at this
      unfold slice
      rw [v1, v2, this]
    rw [hbe, hsl, List.nil_append, v0] at h6buf
    have hX6 : ∀ q, (InRange (stackBelow st5.data bufExtendStack) bufExtendStack q ∨
        InRange st5.data.regs.X0.toBitVec (8 + 16 * 67) q) →
        InRange (stackBelow m0 verifyBusBalanceStack) verifyBusBalanceStack q ∨
          InRange m0.regs.X2.toBitVec busBytes q := fun q hq ↦ by
      rcases hq with hq | hq
      · unfold InRange bufExtendStack at hq; omega
      · rw [v0] at hq
        exact .inr (bus_sub hbnw (o := 107768) (n := 1080) (by rw [busBytes_eq]; omega) hq)
    have k6 : KeepIv [(120, 152), (176, 5264), (5264, 5280)] m0 st5.data.dmem m6.dmem :=
      keepIv_call hS hfr5.sp le_ext (X := InRange st5.data.regs.X0.toBitVec (8 + 16 * 67)) h6c'
        (by decide) fun j hj hq ↦ by
          rw [v0] at hq
          exact bus_not_loc h (bus_sub hbnw (o := 107768) (n := 1080) (by rw [busBytes_eq]; omega) hq)
            (o := j) (n := 1) (by have := inIv_lt (B := 5280) (by decide) hj; omega)
            (NativeRustcVm.inRange_self (by omega))
    have tc6 := keep_tc h h6s.2.2 h6c' (fun q hq ↦ hX6 q hq) tc5.1 tc5.2
    have w112' : NativeRustcVm.WordAt m6.dmem (loc m0 112)
        (UInt64.ofBitVec (m0.regs.X2.toBitVec + BitVec.ofNat 64 106704)) :=
      keep_loc hS hfr5.sp le_ext h6c' (by simp [NativeRustcVm.length_wordBytes]) (fun q hq ↦ by
        rw [v0] at hq
        exact bus_not_loc h (bus_sub hbnw (o := 107768) (n := 1080) (by rw [busBytes_eq]; omega) hq)
          (by simp [NativeRustcVm.length_wordBytes])) w112
    have R6 : RegsEq [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] st5.data
        m6 := regsEq_call hcs6 (by decide)
    -- `b36`: `extend`'s result.
    refine Fr.runBlock hS N_ge rfl hfr6 (b36_in_code.trans hp.1 (by simp [b36])) run_b36 rfl rfl
      (by decide) (by decide) fun st7 hfr7 hd7 hm7 hpc7 ↦ ?_
    have hc7 : SBool.eval (Env.ofMachine m6 [(base m0 5504, 5504)])
        (.cmp .eq .W32 (.reg .X0) (.lit 0)) = false := by
      show CmpOp.eq.apply .W32 (m6.regs.getXReg .X0).toBitVec (BitVec.ofNat 64 0) = _
      rw [show m6.regs.getXReg .X0 = m6.regs.X0 from rfl, h6x0]
      rfl
    have R7 : RegsEq [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] m6
        st7.data := regsEq_block hm7 (by decide)
    have R57 := (R6.trans R7)
    have kk : KeepIv [(120, 152), (176, 5264), (5264, 5280)] m0 st4.data.dmem st7.data.dmem :=
      (k5.trans k6).trans (KeepIv.rfl' hd7)
    have sm4 := sm2.of_keep ((KeepIv.rfl' hd3).trans (k4.mono (ivSub (by decide))))
    have sm7 := sm4.of_keep (kk.mono (ivSub (by decide)))
    have hsh7 : NativeRustcVm.EWAt st7.data.dmem (loc m0 5264) x.1 :=
      NativeRustcVm.Layout.EWAt.of_same hsh4 (kk.sameIn (lo := 5264) (hi := 5280) (by simp)
        (by omega) (by omega)) le_rfl
    have hbp7 : NativeRustcVm.BufEWAt st7.data.dmem (off m0.regs.X2.toBitVec busBytecodePointOff)
        bytecodePointCap x.2.1.toList := by
      rw [hd7]; exact h6buf
    have g : ∀ r, r ∈ [XReg.X19, .X21, .X22, .X24, .X25, .X27, .X28, .X29] →
        st7.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦ by
      have hr' : r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h']
      have hr5 : r ∈ [XReg.X19, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h']
      have hr4 : r ∈ [XReg.X19, .X20, .X21, .X22, .X24, .X25, .X27, .X28, .X29] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h']
      rw [R57 r hr', R5 r hr5, R14 r hr4]
    refine at_pc (pass_cond hpc7 hc7) (push_spec hp h hkp hacc hext hfc
      { fr := hfr7, run := hrun, mem' := sm7.push' (by rw [hd7]; exact w112') hsh7, hbp := hbp7,
        x20 := ((reg_of hm7 (r := .X20) (r' := .X20) rfl).trans (R6 .X20 (by simp))).trans z20, x19 := (g .X19 (by simp)).trans A.x19,
        x21 := (g .X21 (by simp)).trans A.x21, x22 := (g .X22 (by simp)).trans A.x22,
        x23 := (R57 .X23 (by simp)).trans ((R5 .X23 (by simp)).trans u23),
        x26 := (R57 .X26 (by simp)).trans ((R5 .X26 (by simp)).trans u26),
        x25 := by rw [g .X25 (by simp)]; exact A.x25,
        x24 := by rw [g .X24 (by simp)]; exact A.x24, x27 := (g .X27 (by simp)).trans A.x27,
        x29 := (g .X29 (by simp)).trans A.x29, x28 := by rw [g .X28 (by simp)]; exact A.x28,
        ts := by rw [hd7]; exact tc6.1, cl := by rw [hd7]; exact tc6.2 })

end

end NativeRustcVmArm.Bus.VerifyBusBalance
