module

public import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimsC
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names

/-! Read the two cubic counters, clear the external claims and push the first claim. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false

public section

structure BeforeCounters (m0 : MachineData) (L : LayoutW) (w sp pt tv mem : Array EW) (beta : EW)
    (d : Mem 64) : Prop extends ClaimCore m0 L w sp pt tv beta d where
  wordCl : WordAt d (loc m0 96) (UInt64.ofBitVec (reg m0 .rcx))
  pointLen : WordAt d (loc m0 112) pt.size.toUInt64
  memory : EWsAt d (loc m0 336) mem.toList
  msz : mem.size = 3

abbrev counterIv : List (Nat × Nat) := coreIv ++ [(96, 104), (112, 120), (336, 408)]

theorem BeforeCounters.keep {m0 L w sp pt tv mem beta d d'} (h : BeforeCounters m0 L w sp pt tv mem beta d)
    (hs : KeepIv counterIv m0 d d') : BeforeCounters m0 L w sp pt tv mem beta d' :=
  ⟨h.toClaimCore.keep (fun j ⟨p, hp, hl, hh⟩ ↦ hs j ⟨p, List.mem_append_left _ hp, hl, hh⟩),
    NativeRustcVm.Layout.WordAt.of_same h.wordCl (hs.sameIn (lo := 96) (hi := 104) (by simp) (by native_decide) (by native_decide)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same h.pointLen (hs.sameIn (lo := 112) (hi := 120) (by simp) (by native_decide) (by native_decide)) le_rfl,
    NativeRustcVm.Tables.EWsAt.of_same h.memory
      (hs.sameIn (lo := 336) (hi := 408) (n := 72) (by simp) (by native_decide) (by native_decide))
      (by rw [Array.length_toList, h.msz]), h.msz⟩

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

private theorem keepCounterRead (h : VerifyBusBalancePre a s0 L m0) {ivs : List (Nat × Nat)} {x u : MachineData}
    (hf : St m0 80 x)
    (hs : NativeRustcVm.SameOutside x.dmem u.dmem
      (fun q ↦ InRange (stackBelow x readScalarStack) readScalarStack q ∨ LocalT m0 408 32 q))
    (hle : ivs.all (fun p ↦ decide (p.2 ≤ 7088)) = true)
    (hge : ivs.all (fun p ↦ decide (80 ≤ p.1)) = true)
    (hdis : ivs.all (fun p ↦ decide (p.2 ≤ 408) || decide (408 + 32 ≤ p.1)) = true) :
    KeepIv ivs m0 x.dmem u.dmem :=
  keepLocalT h hf.frame.sp (by native_decide) le_rs hs (by native_decide) hle hge hdis

private theorem tagNone {d : MachineData} (h : WordAt d.dmem (loc m0 408) 0) :
    (tag8 408).eval (frameEnv m0 d 7088 [] (fun _ ↦ 0) 0) = true := by
  have hw := load1_of_tag (env := frameEnv m0 d 7088 [] (fun _ ↦ 0) 0) (r := 0) (w := 0) (.inl rfl) h
  change CmpOp.apply .eq .W8 ((frameEnv m0 d 7088 [] (fun _ ↦ 0) 0).load 0 408 1) 0#64 = true
  rw [hw]
  rfl

private theorem scalarTest (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    {b : List Directive} {i j : Nat} {S : SState} (hi : b.IsInfixAt code i) (hne : b ≠ []) (hn : i + b.length = j)
    (hr : exec b (fS 88) = some (S, .cond (tag8 408) lF)) (hok : TestOk S)
    {d : MachineData} (hf : St m0 88 d) {s : TState}
    (hout : OptEWAt d.dmem (loc m0 408) ((readScalar.run s).map (·.1)))
    (ht : NextAt d.dmem (reg m0 .rdi) a (readScalar.run s))
    (hfail : readScalar.run s = none → (verifyBusBalance L).run s0 = none)
    (next : ∀ x s' u, readScalar.run s = some (x, s') → St m0 88 u → u.dmem = d.dmem →
      (∀ r ∈ nsp, reg u r = reg d r) → EWAt u.dmem (loc m0 416) x →
      TStateAt u.dmem (reg m0 .rdi) a s' → Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨u, Host.addrOf (k + j)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + i)⟩ := by
  cases he : readScalar.run s with
  | none =>
    have hz : WordAt d.dmem (loc m0 408) 0 := by rw [he] at hout; exact hout
    exact phaseTest hp h hi hne hn hr hok hf (fun _ ↦ hfail he) fun _ _ _ _ hn ↦ by rw [tagNone hz] at hn; cases hn
  | some out =>
    obtain ⟨x, s'⟩ := out
    rw [he] at hout ht
    have htag : WordAt d.dmem (loc m0 408) 1 := hout.1
    have hx : EWAt d.dmem (loc m0 416) x := by simpa only [off_off] using hout.2
    exact phaseTest hp h hi hne hn hr hok hf
      (fun hs ↦ by rw [tag8_false htag] at hs; cases hs)
      fun u hu hd hk _ ↦ next x s' u he hu hd hk (hd ▸ hx) (hd ▸ ht x s' rfl)

structure CounterRegs (m0 : MachineData) (L : LayoutW) (pt : Array EW) (d : MachineData) : Prop where
  rbx : reg d .rbx = (min L.logBytecode pt.size).toUInt64.toBitVec
  rbp : reg d .rbp = L.logBytecode.toUInt64.toBitVec
  r12 : reg d .r12 = loc m0 2168
  r13 : reg d .r13 = reg m0 .rdi
  r14 : reg d .r14 = reg m0 .rsi
  r15 : reg d .r15 = (min L.logMemory pt.size).toUInt64.toBitVec

omit [Host] in
theorem CounterRegs.keep {pt : Array EW} {d d' : MachineData} (h : CounterRegs m0 L pt d)
    (hr : ∀ r ∈ claimRegs, reg d' r = reg d r) : CounterRegs m0 L pt d' :=
  ⟨(hr .rbx (by simp)).trans h.rbx, (hr .rbp (by simp)).trans h.rbp,
    (hr .r12 (by simp)).trans h.r12, (hr .r13 (by simp)).trans h.r13,
    (hr .r14 (by simp)).trans h.r14, (hr .r15 (by simp)).trans h.r15⟩

private theorem firstClaim (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hclaim : PushClaimSpec) (hrs : ReadOneSpec a) (hext : ByteExtend) (next : FpCont a s0 L m0 k)
    {d : MachineData} {w sp pt tv mem : Array EW} {beta mf bf : EW} {s : TState}
    (fr : St m0 88 d) (A : BeforeCounters m0 L w sp pt tv mem beta d.dmem) (regs : CounterRegs m0 L pt d)
    (hts : TStateAt d.dmem (reg m0 .rdi) a s) (hmf : EWAt d.dmem (loc m0 192) mf)
    (hbf : EWAt d.dmem (loc m0 416) bf)
    (hptr : WordAt d.dmem (loc m0 120) (UInt64.ofBitVec (loc m0 2168))) (hr : ValueRun s0 L w sp pt tv mem beta mf bf s) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b26Offset)⟩ := by
  have hS := pre_stack h
  have hC := pre_cl h
  let E := frameEnv m0 d 7088 [(reg m0 .rcx, 8)] (fun _ ↦ 0) (Host.addrOf (k + b26Offset + b26.length)).toBitVec
  have clSize : 8 ≤ claimsBytes := by native_decide
  have hc8 : NativeRustcVm.NoWrap (reg m0 .rcx) 8 := by
    exact Nat.le_trans (Nat.add_le_add_left clSize _) hC.2.1
  have hwf : E.WF := Bus.wf1 hS N_ge fr.frame.kept ⟨fun i hi ↦ hC.1 i (Nat.lt_of_lt_of_le hi clSize), hc8⟩
    (NativeRustcVm.Apart.mono hC.2.2.2.2.1 le_rfl (Nat.add_le_add_left clSize _) le_rfl le_rfl)
  have he : Match E clearClaimS d := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨fr.frame.rsp_eval, trivial⟩ trivial trivial ⟨by
      show E.load 0 96 8 = reg m0 .rcx + BitVec.ofInt 64 0
      rw [load_loc A.wordCl, UInt64.toBitVec_ofBitVec, ofInt_zero64, BitVec.add_zero], trivial⟩
  refine exec_then (infix_of b26_in_code (by simp [b26]) hp) run_b26 hwf (fun _ _ ↦ rfl) he fun t ht hpc ↦ ?_
  have hw : W01 80 240 0 8 (after b26 clearClaimS) := by native_decide
  have hm : Mid 80 (after b26 clearClaimS) := by native_decide
  have hwout : ∀ q, InRange (reg m0 .rcx) 8 q → outs m0 q := fun _ hq ↦ .inr (.inr (inRange_mono hq (by native_decide)))
  have hf := fr.blk hS hwf ht (after_eq run_b26 ▸ hm)
    (fun q hq ↦ wr1 hS (after_eq run_b26 ▸ hw) (by native_decide) (by native_decide) hc8 hwout hq)
  have hs : NativeRustcVm.SameOutside d.dmem t.data.dmem
      (fun q ↦ InRange (fb m0) 7088 q ∨ InRange (reg m0 .rcx) 8 q) := by
    intro q hq
    refine ht.get?_mem0 hwf fun hw' ↦ hq (written_fb1 hS N_ge ?_ hc8 hw')
    intro w hW
    rcases hw w ((after_eq run_b26).symm ▸ hW) with hl | hr
    · exact .inl ⟨hl.1, by omega⟩
    · exact .inr ⟨hr.1, hr.2.2⟩
  have hts' := ts_keep h (ht.kept hwf) hs
    (fun _ hq ↦ hq.elim (fun hq ↦ .inl (frame_stack hS hq)) (fun hq ↦ .inr (.inr (inRange_mono hq (by native_decide))))) hts
  have kv : KeepIv (counterIv ++ [(120, 128), (192, 216)]) m0 d.dmem t.data.dmem :=
    keepIv_block' hwf ht (writesIn_of_mid (after_eq run_b26 ▸ hm)) (by native_decide) (by native_decide)
  have At := A.keep (fun j ⟨p, hp, hl, hh⟩ ↦ kv j ⟨p, List.mem_append_left _ hp, hl, hh⟩)
  have hmf' := NativeRustcVm.Layout.EWAt.of_same hmf
    (kv.sameIn (lo := 192) (hi := 216) (by simp) (by native_decide) (by native_decide)) le_rfl
  have hbf' := clCopyEW ht (src := 416) (dst := 216) (by native_decide) hbf (by native_decide) (by native_decide) (by native_decide)
  have ptr := NativeRustcVm.Layout.WordAt.of_same hptr
    (kv.sameIn (lo := 120) (hi := 128) (by simp) (by native_decide) (by native_decide)) le_rfl
  have mc : ClaimMem m0 L w sp pt tv mem beta mf bf t.data.dmem :=
    ⟨At.toClaimCore, At.wordCl, At.pointLen, ptr, At.memory, At.msz, hmf', hbf'⟩
  have hc0 : WordAt t.data.dmem (reg m0 .rcx) 0 := by
    have hw := wordAt_write ht (r := 1) (o := 0) (v := .lit 0) rfl (by native_decide) (by native_decide)
    change WordAt t.data.dmem (off (reg m0 .rcx) 0) 0 at hw
    simpa only [off_zero] using hw
  have cl0 : ClaimsWAt t.data.dmem (reg m0 .rcx) #[] := ⟨by native_decide, hc0, fun _ hi ↦ by cases hi⟩
  have e1 : reg t.data .rdi = reg m0 .rcx := by
    refine (ht.regs _ (.load 0 96 8) rfl).trans ?_
    rw [NativeRustcVmX64.Arrays.eval_load, load_loc A.wordCl, UInt64.toBitVec_ofBitVec]
  have e2 : (reg t.data .rsi).toNat = 0 := by rw [show reg t.data .rsi = _ from ht.regs _ (.lit 0) rfl]; rfl
  have hval := claimMemValue At.memory At.msz (i := 0) (by native_decide)
  have pointArg : (Sym.load 0 120 8).eval E = loc m0 2168 := by
    rw [NativeRustcVmX64.Arrays.eval_load, load_loc hptr, UInt64.toBitVec_ofBitVec]
  refine claimCall h hclaim hf hpc hts' cl0 (by native_decide) At.ptAt At.psz (pre_lay h).log_memory_le
    (by native_decide) (by native_decide) hval e1 e2 ((ht.regs .rdx (.load 0 120 8) rfl).trans pointArg)
    ((ht.regs _ (.reg .r15) rfl).trans regs.r15) ((ht.regs _ _ rfl).trans (eval_ptr0 336))
    fun u hu hAl hCl hTs hRegs hKeep ↦ ?_
  have hK : Keeps [.rbx, .rbp, .r14, .r15] (after b26 clearClaimS) := by native_decide
  have huRegs (r : Reg64) (hc : calleeSaved r = true) (hr : r ∈ [.rbx, .rbp, .r14, .r15]) :=
    (hRegs r hc).trans ((after_eq run_b26 ▸ hK).reg ht hr)
  have ur13 := (hRegs .r13 rfl).trans ((ht.regs .r13 (.load 0 120 8) rfl).trans pointArg)
  have cm := mc.keep hKeep
  rw [Nat.add_assoc, b26_next]
  have hwf27 := wf0 h hu.frame.kept (vars := fun _ ↦ 0) (ret := 0)
  refine exec_then (infix_of b27_in_code (by simp [b27]) hp) run_b27 hwf27 nofun (match_fS hu)
    fun z hz hpc27 ↦ ?_
  have hm27 : Mid 88 (after b27 (fS 88)) := by native_decide
  have hw27 : (after b27 (fS 88)).mem = [] := by native_decide
  rw [← after_eq run_b27] at hz
  have hf27 := (hu.block0 hS N_ge hwf27 hz hm27 slots_le (by simp [hw27])).1
  have hd27 := hz.dmem_eq hwf27 hw27
  have hp27 : z.pc = Host.addrOf (k + b28Offset) := by
    change z.pc = (if alZ.eval (frameEnv m0 u 7088 [] (fun _ ↦ 0) 0) = true then _ else _) at hpc27
    simpa only [alZ_false hAl, Bool.false_eq_true, ite_false, Nat.add_assoc, b27_next] using hpc27
  have hregs27 : Keeps [.rbx, .rbp, .r13, .r14, .r15] (after b27 (fS 88)) := by native_decide
  have r12 : reg z.data .r12 = reg m0 .rdi := by
    refine (hz.regs .r12 (.load 0 128 8) rfl).trans ?_
    rw [NativeRustcVmX64.Arrays.eval_load, load_loc cm.wordT, UInt64.toBitVec_ofBitVec]
  refine at_pc hp27 (claims_rest hp h hclaim hrs hext next ⟨hf27, hd27 ▸ cm, ⟨?_, ?_, r12, ?_, ?_, ?_⟩,
    hd27 ▸ hTs, hd27 ▸ hCl⟩ hr)
  · exact (hregs27.reg hz (by simp)).trans ((huRegs .rbx rfl (by simp)).trans regs.rbx)
  · exact (hregs27.reg hz (by simp)).trans ((huRegs .rbp rfl (by simp)).trans regs.rbp)
  · exact (hregs27.reg hz (by simp)).trans ur13
  · exact (hregs27.reg hz (by simp)).trans ((huRegs .r14 rfl (by simp)).trans regs.r14)
  · exact (hregs27.reg hz (by simp)).trans ((huRegs .r15 rfl (by simp)).trans regs.r15)

abbrev CounterRun (s0 : TState) (L : LayoutW) (w sp pt tv mem : Array EW) (beta : EW) (s : TState) : Prop :=
  (verifyBusBalance L).run s0 = (readScalar.run s).bind fun x ↦ (readScalar.run x.2).bind fun y ↦
    (readScalar.run y.2).bind fun z ↦
      some (resultOf L w beta pt tv mem x.1 y.1 z.1 (pt.extract 0 L.logBytecode ++ sp), z.2)

theorem counters_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hspec : ReadOneSpec a) (hclaim : PushClaimSpec) (hext : ByteExtend)
    (next : FpCont a s0 L m0 k) {d : MachineData} {w sp pt tv mem : Array EW} {beta : EW} {s : TState}
    (fr : St m0 88 d) (A : BeforeCounters m0 L w sp pt tv mem beta d.dmem) (regs : CounterRegs m0 L pt d)
    (hts : TStateAt d.dmem (reg m0 .rdi) a s) (hr : CounterRun s0 L w sp pt tv mem beta s) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b22Offset)⟩ := by
  have hS := pre_stack h
  have hw : W0 80 128 (after b22 (fS 88)) := by native_decide
  have hm : Mid 80 (after b22 (fS 88)) := by native_decide
  refine claimBlock h (infix_of b22_in_code (by simp [b22]) hp) run_b22 (after_eq run_b22 ▸ hm)
    (after_eq run_b22 ▸ hw) (by native_decide) fr fun t hf ht hs hpc ↦ ?_
  have wf := wf0 h fr.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b22Offset + b22.length)).toBitVec)
  have k₁ : KeepIv counterIv m0 d.dmem t.data.dmem :=
    keepIv_block' wf ht (writesIn_of_mid (after_eq run_b22 ▸ hm)) (by native_decide) (by native_decide)
  have ht' := ts_keep h (ht.kept wf) hs (fun _ hx ↦ .inl (frame_stack hS hx)) hts
  have ptr : WordAt t.data.dmem (loc m0 120) (UInt64.ofBitVec (loc m0 2168)) := by
    have hp := wordAt_write ht (r := 0) (o := 120) (v := .reg .r12) rfl (by native_decide) (by native_decide)
    simpa only [Sym.eval, Env.ofMachine_regs, regs.r12] using hp
  refine readOne h hspec hf hpc ht' ((ht.regs _ _ rfl).trans (eval_ptr0 408))
    ((ht.regs _ (.reg .r13) rfl).trans regs.r13) fun u hu hOut hTs hSame hRegs ↦ ?_
  have k₂ : KeepIv (counterIv ++ [(120, 128)]) m0 t.data.dmem u.dmem := keepCounterRead h hf hSame (by native_decide) (by native_decide) (by native_decide)
  have hk : Keeps cs (after b22 (fS 88)) := by native_decide
  have regs₂ := regs.keep (fun r hr ↦ (hRegs r (claimRegs_saved r hr).1).trans
    ((after_eq run_b22 ▸ hk).reg ht (claimRegs_saved r hr).2.1))
  rw [Nat.add_assoc, b22_next]
  refine scalarTest hp h b23_in_code (by simp [b23]) b23_next run_b23 (by native_decide) hu hOut hTs
    (fun he ↦ by rw [hr, he]; rfl) fun mf s1 z hRead fz hd zRegs zmf zts ↦ ?_
  have Az := A.keep (k₁.trans fun j ⟨p, hp, hl, hh⟩ ↦ k₂ j ⟨p, List.mem_append_left _ hp, hl, hh⟩)
  have pz := NativeRustcVm.Layout.WordAt.of_same ptr
    (k₂.sameIn (lo := 120) (hi := 128) (by simp) (by native_decide) (by native_decide)) le_rfl
  have Az' : BeforeCounters m0 L w sp pt tv mem beta z.dmem := hd ▸ Az
  have rz := regs₂.keep (fun r hr ↦ zRegs r (claimRegs_saved r hr).2.2)
  have hw₃ : W0 80 216 (after b24 (fS 88)) := by native_decide
  have hm₃ : Mid 80 (after b24 (fS 88)) := by native_decide
  refine claimBlock h (infix_of b24_in_code (by simp [b24]) hp) run_b24 (after_eq run_b24 ▸ hm₃)
    (after_eq run_b24 ▸ hw₃) (by native_decide) fz fun t₃ ft₃ mt₃ hs₃ hpc₃ ↦ ?_
  have wf₃ := wf0 h fz.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b24Offset + b24.length)).toBitVec)
  have k₃ : KeepIv (counterIv ++ [(120, 128)]) m0 z.dmem t₃.data.dmem := keepIv_block' wf₃ mt₃
    (writesIn_of_mid (after_eq run_b24 ▸ hm₃)) (by native_decide) (by native_decide)
  have m₃ := clCopyEW mt₃ (src := 416) (dst := 192) (by native_decide) zmf (by native_decide) (by native_decide) (by native_decide)
  have ht₃ := ts_keep h (mt₃.kept wf₃) hs₃ (fun _ hx ↦ .inl (frame_stack hS hx)) zts
  refine readOne h hspec ft₃ hpc₃ ht₃ ((mt₃.regs _ _ rfl).trans (eval_ptr0 408))
    ((mt₃.regs _ (.reg .r13) rfl).trans rz.r13) fun u₃ hu₃ hOut₃ hTs₃ hs₄ hRegs₃ ↦ ?_
  have k₄ : KeepIv (counterIv ++ [(120, 128), (192, 216)]) m0 t₃.data.dmem u₃.dmem :=
    keepCounterRead h ft₃ hs₄ (by native_decide) (by native_decide) (by native_decide)
  have pt₃ := NativeRustcVm.Layout.WordAt.of_same (hd ▸ pz)
    (k₃.sameIn (lo := 120) (hi := 128) (by simp) (by native_decide) (by native_decide)) le_rfl
  have pu₃ := NativeRustcVm.Layout.WordAt.of_same pt₃
    (k₄.sameIn (lo := 120) (hi := 128) (by simp) (by native_decide) (by native_decide)) le_rfl
  have C₄ := (Az'.keep (fun j ⟨p, hp, hl, hh⟩ ↦ k₃ j ⟨p, List.mem_append_left _ hp, hl, hh⟩)).keep (fun j ⟨p, hm, hl, hh⟩ ↦ k₄ j ⟨p, List.mem_append_left _ hm, hl, hh⟩)
  have m₄ := NativeRustcVm.Layout.EWAt.of_same m₃
    (k₄.sameIn (lo := 192) (hi := 216) (by simp) (by native_decide) (by native_decide)) le_rfl
  have hk₃ : Keeps cs (after b24 (fS 88)) := by native_decide
  have ru := rz.keep (fun r hr ↦ (hRegs₃ r (claimRegs_saved r hr).1).trans
    ((after_eq run_b24 ▸ hk₃).reg mt₃ (claimRegs_saved r hr).2.1))
  rw [Nat.add_assoc, b24_next]
  refine scalarTest hp h b25_in_code (by simp [b25]) b25_next run_b25 (by native_decide) hu₃ hOut₃ hTs₃
    (fun he ↦ by
      rw [hr, hRead]
      simp only [Option.bind_some, he, Option.bind_none]) fun bf s2 d₄ hb fd₄ hd₄ r₄ bf₄ ts₄ ↦ ?_
  have hrun : ValueRun s0 L w sp pt tv mem beta mf bf s2 := by
    rw [ValueRun, hr, hRead]
    simp only [Option.bind_some, hb]
  exact firstClaim hp h hclaim hspec hext next fd₄ (hd₄ ▸ C₄)
    (ru.keep (fun r hr ↦ r₄ r (claimRegs_saved r hr).2.2)) ts₄ (hd₄ ▸ m₄) bf₄ (hd₄ ▸ pu₃) hrun

end
end NativeRustcVmX64.Bus.VerifyBusBalance
