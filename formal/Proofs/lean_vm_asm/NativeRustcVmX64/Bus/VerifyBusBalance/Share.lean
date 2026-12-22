module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Keep
public import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimExec
public import Bridge.NativeRustcVmX64.Code.Vm.BytecodeShare.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW67Extend.Names

/-! The shared claim-phase frame, the bytecode share and the extension of its point. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt BufEWAt ewOf)

set_option linter.concreteInstances false

public section

/-- The state kept through the reads, claim pushes and bytecode share. -/
structure ClaimCore (m0 : MachineData) (L : LayoutW) (w pt tv : Array EW) (beta : EW)
    (d : Mem 64) : Prop where
  wordBus : WordAt d (loc m0 96) (UInt64.ofBitVec (reg m0 .rdx))
  push : BusLayoutWAt d (loc m0 4216) (pushL L)
  pull : BusLayoutWAt d (loc m0 5184) (pullL L)
  count : BusLayoutWAt d (loc m0 6152) (countL L)
  weights : EWsAt d (loc m0 3832) w.toList
  wsz : w.size = 16
  betaAt : EWAt d (loc m0 2144) beta
  gkr : GkrStateWAt d (loc m0 2240) ⟨tv, pt⟩

abbrev coreIv : List (Nat × Nat) := [(96, 104), (2144, 7120)]

theorem ClaimCore.psz {m0 L w pt tv beta d} (h : ClaimCore m0 L w pt tv beta d) : pt.size ≤ 63 := by
  have hp := h.gkr.point.1
  simpa only [Array.length_toList, busPointCap] using hp

theorem ClaimCore.ptn {m0 L w pt tv beta d} (h : ClaimCore m0 L w pt tv beta d) :
    WordAt d (loc m0 2312) pt.size.toUInt64 := by
  have hw := h.gkr.point.2.1
  change WordAt d (off (loc m0 2240) 72) pt.toList.length.toUInt64 at hw
  rwa [off_off, Array.length_toList] at hw

theorem ClaimCore.ptAt {m0 L w pt tv beta d} (h : ClaimCore m0 L w pt tv beta d) :
    EWsAt d (loc m0 2320) pt.toList := by
  have he := h.gkr.point.2.2
  change EWsAt d (off (off (loc m0 2240) 72) 8) pt.toList at he
  rwa [off_off, off_off] at he

theorem ClaimCore.keep {m0 L w pt tv beta d d'} (h : ClaimCore m0 L w pt tv beta d)
    (hs : KeepIv coreIv m0 d d') : ClaimCore m0 L w pt tv beta d' := by
  have i0 : (96, 104) ∈ coreIv := by simp
  have i1 : (2144, 7120) ∈ coreIv := by simp
  have hs' {o n : Nat} (ho : 2144 ≤ o) (hn : o + n ≤ 7120) : Same d d' (loc m0 o) n := hs.sameIn i1 ho hn
  have hp : BufEWAt d' (off (loc m0 2240) 72) busPointCap pt.toList := by
    rw [off_off]
    exact NativeRustcVm.Layout.BufEWAt.of_same (by simpa only [off_off] using h.gkr.point)
      (hs' (o := 2312) (n := 1520) (by decide) (by decide)) (by decide)
  exact ⟨NativeRustcVm.Layout.WordAt.of_same h.wordBus (hs.sameIn i0 (by decide) (by decide)) le_rfl,
    BusLayoutWAt.of_same h.push (hs' (by decide) (by decide)),
    BusLayoutWAt.of_same h.pull (hs' (by decide) (by decide)),
    BusLayoutWAt.of_same h.count (hs' (by decide) (by decide)),
    NativeRustcVm.Tables.EWsAt.of_same h.weights (hs' (n := 384) (by decide) (by decide))
      (by rw [Array.length_toList, h.wsz]), h.wsz,
    NativeRustcVm.Layout.EWAt.of_same h.betaAt (hs' (n := 24) (by decide) (by decide)) le_rfl,
    ⟨h.gkr.values_size, NativeRustcVm.Tables.EWsAt.of_same h.gkr.values
      (hs' (n := 72) (by decide) (by decide)) (by rw [Array.length_toList, h.gkr.values_size]), hp⟩⟩

/-- The registers set up by the scalar block and kept by the five pushes. -/
structure ClaimRegs (m0 : MachineData) (L : LayoutW) (pt : Array EW) (d : MachineData) : Prop where
  rbx : reg d .rbx = loc m0 2320
  rbp : reg d .rbp = L.logBytecode.toUInt64.toBitVec
  r12 : reg d .r12 = pt.size.toUInt64.toBitVec
  r13 : reg d .r13 = reg m0 .rdi
  r14 : reg d .r14 = reg m0 .rsi
  r15 : reg d .r15 = (min L.logMemory pt.size).toUInt64.toBitVec

abbrev claimRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

theorem claimRegs_saved : ∀ r ∈ claimRegs, calleeSaved r = true ∧ r ∈ cs ∧ r ∈ nsp := by
  intro r hr
  simp only [claimRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp [cs], by simp [nsp]⟩

theorem ClaimRegs.keep {m0 L pt d d'} (h : ClaimRegs m0 L pt d)
    (hr : ∀ r ∈ claimRegs, reg d' r = reg d r) : ClaimRegs m0 L pt d' :=
  ⟨(hr .rbx (by simp)).trans h.rbx, (hr .rbp (by simp)).trans h.rbp,
    (hr .r12 (by simp)).trans h.r12, (hr .r13 (by simp)).trans h.r13,
    (hr .r14 (by simp)).trans h.r14, (hr .r15 (by simp)).trans h.r15⟩

/-- The values the claims use and the succeeding fingerprint phase needs. -/
structure ClaimMem (m0 : MachineData) (L : LayoutW) (w pt tv mem : Array EW)
    (beta mf bf : EW) (d : Mem 64) : Prop extends ClaimCore m0 L w pt tv beta d where
  wordCl : WordAt d (loc m0 88) (UInt64.ofBitVec (reg m0 .rcx))
  w104 : WordAt d (loc m0 104) (min L.logBytecode pt.size).toUInt64
  memory : EWsAt d (loc m0 2000) mem.toList
  msz : mem.size = 3
  mfAt : EWAt d (loc m0 224) mf
  bfAt : EWAt d (loc m0 248) bf

abbrev claimIv : List (Nat × Nat) := coreIv ++ [(88, 96), (104, 112), (224, 272), (2000, 2072)]

theorem ClaimMem.keep {m0 L w pt tv mem beta mf bf d d'} (h : ClaimMem m0 L w pt tv mem beta mf bf d)
    (hs : KeepIv claimIv m0 d d') : ClaimMem m0 L w pt tv mem beta mf bf d' := by
  have hc : KeepIv coreIv m0 d d' := fun j ⟨p, hp, hl, hh⟩ ↦ hs j ⟨p, List.mem_append_left _ hp, hl, hh⟩
  exact ⟨h.toClaimCore.keep hc,
    NativeRustcVm.Layout.WordAt.of_same h.wordCl (hs.sameIn (lo := 88) (hi := 96) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same h.w104 (hs.sameIn (lo := 104) (hi := 112) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Tables.EWsAt.of_same h.memory
      (hs.sameIn (lo := 2000) (hi := 2072) (n := 72) (by simp) (by decide) (by decide))
      (by rw [Array.length_toList, h.msz]), h.msz,
    NativeRustcVm.Layout.EWAt.of_same h.mfAt
      (hs.sameIn (lo := 224) (hi := 272) (n := 24) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same h.bfAt
      (hs.sameIn (lo := 224) (hi := 272) (n := 24) (by simp) (by decide) (by decide)) le_rfl⟩

structure ClSt (a : NativeRustcVm.Region) (L : LayoutW) (m0 : MachineData) (w pt tv mem : Array EW)
    (beta mf bf : EW) (s : TState) (claims : Array ColumnClaimW) (d : MachineData) : Prop where
  fr : St m0 88 d
  sm : ClaimMem m0 L w pt tv mem beta mf bf d.dmem
  regs : ClaimRegs m0 L pt d
  ts : TStateAt d.dmem (reg m0 .rdi) a s
  cl : ClaimsWAt d.dmem (reg m0 .rcx) claims

/-- The frame at the `b39` handoff, before storing the bytecode value to the bus. -/
structure FpMem (m0 : MachineData) (L : LayoutW) (w pt tv mem : Array EW)
    (beta mf bf share bv : EW) (d : Mem 64) : Prop extends ClaimCore m0 L w pt tv beta d where
  w88 : WordAt d (loc m0 88) (UInt64.ofBitVec (loc m0 2320))
  w104 : WordAt d (loc m0 104) (min L.logBytecode pt.size).toUInt64
  w184 : WordAt d (loc m0 184) pt.size.toUInt64
  memory : EWsAt d (loc m0 2000) mem.toList
  msz : mem.size = 3
  mfAt : EWAt d (loc m0 224) mf
  bfAt : EWAt d (loc m0 248) bf
  shareAt : EWAt d (loc m0 2072) share
  bvAt : EWAt d (loc m0 1952) bv

structure AtFp (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (w pt tv mem : Array EW) (beta mf bf share : EW) (bp : Array EW) (bv : EW) (s4 : TState)
    (d : MachineData) : Prop where
  fr : St m0 88 d
  run : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf share bp bv, s4)
  memAt : FpMem m0 L w pt tv mem beta mf bf share bv d.dmem
  bpAt : BufEWAt d.dmem (off (reg m0 .rdx) busBytecodePointOff) bytecodePointCap bp.toList
  cl : ClaimsWAt d.dmem (reg m0 .rcx) (claimsOf L pt mem mf bf)
  ts : TStateAt d.dmem (reg m0 .rdi) a s4
  rbx : reg d .rbx = loc m0 3832
  r12 : reg d .r12 = pt.size.toUInt64.toBitVec
  r13 : reg d .r13 = reg m0 .rdi
  r14 : reg d .r14 = reg m0 .rsi
  r15 : reg d .r15 = (min L.logMemory pt.size).toUInt64.toBitVec
  rbp : reg d .rbp = L.logBytecode.toUInt64.toBitVec

abbrev FpCont [Host] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData) (k : Nat) :=
  ∀ {w pt tv mem beta mf bf share bp bv s4 d}, AtFp a s0 L m0 w pt tv mem beta mf bf share bp bv s4 d →
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b39Offset)⟩

theorem toNat_u64 {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toBitVec.toNat = n := by
  rw [UInt64.toNat_toBitVec]
  exact UInt64.toNat_ofNat_of_lt' h

theorem localSlice {m : MachineData} {a : BitVec 64} {pt : Array EW} (h : EWsAt m.dmem a pt.toList)
    (hp : pt.size ≤ 63) (j : Nat) :
    slice m a (min j pt.size).toUInt64.toBitVec = pt.extract 0 j := by
  unfold slice
  rw [toNat_u64 (by omega)]
  have he := NativeRustcVm.ewsOf_of_ewsAt (h.take j)
  rw [List.length_take, Array.length_toList] at he
  rw [he]
  apply Array.ext'
  simp

theorem clCopyEW [Kraken.Labels] {m0 st st' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} (hm : Match (frameEnv m0 st 7168 rest (fun _ ↦ 0) ret) S st')
    {dst src : Nat} (hcap : dst + 24 ≤ 7176) {x : EW} (hx : EWAt st.dmem (loc m0 src) x)
    (h₀ : ∀ j < 8, findWrite 0 (dst + j) S.mem = some (.load 0 src 8, j))
    (h₁ : ∀ j < 8, findWrite 0 (dst + 8 + j) S.mem = some (.load 0 (src + 8) 8, j))
    (h₂ : ∀ j < 8, findWrite 0 (dst + 16 + j) S.mem = some (.load 0 (src + 16) 8, j)) :
    EWAt st'.dmem (loc m0 dst) x := by
  have hw := NativeRustcVmX64.Arrays.ewAt_of_writes hm (r := 0) rfl hcap h₀ h₁ h₂
  have he := NativeRustcVmX64.Arrays.ewOf_loads (frameEnv m0 st 7168 rest (fun _ ↦ 0) ret) 0 src
  change ewOf st.dmem (loc m0 src) = _ at he
  simp only [NativeRustcVmX64.Arrays.eval_load] at hw
  rw [← he, NativeRustcVm.ewOf_of_ewAt hx] at hw
  exact hw

theorem nextBlock [Host] {p off off' : Nat} {b : List Directive} {d : MachineState}
    (h : d.pc = Host.addrOf (p + off + b.length)) (he : off + b.length = off') :
    d.pc = Host.addrOf (p + off') := by rw [h, Nat.add_assoc, he]

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

/-- Step a block that writes only to the frame, keeping its symbolic effects available. -/
theorem claimBlock (h : VerifyBusBalancePre a s0 L m0) {b : List Directive} {j o : Nat}
    {S : SState} {x : Exit} (hin : b.IsInfixAt Host.prog j) (hr : exec b (fS 88) = some (S, x))
    (hm : Mid o S) {lo hi : Nat} (hw : W0 lo hi S) (hhi : hi ≤ 7168)
    {d : MachineData} (hf : St m0 88 d) {R : MachineState → Prop}
    (cont : ∀ t : MachineState, St m0 o t.data →
      Match (frameEnv m0 d 7168 [] (fun _ ↦ 0) (Host.addrOf (j + b.length)).toBitVec) S t.data →
      NativeRustcVm.SameOutside d.dmem t.data.dmem (InRange (fb m0) 7168) →
      PcOk (frameEnv m0 d 7168 [] (fun _ ↦ 0) (Host.addrOf (j + b.length)).toBitVec) x
        (Host.addrOf (j + b.length)) t → Eventually (step1 Host.exe) R t) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf j⟩ := by
  have hwf := wf0 h hf.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (j + b.length)).toBitVec)
  refine exec_then hin hr hwf (fun _ _ ↦ rfl) (match_fS hf) fun t ht hpt ↦ ?_
  exact cont t (hf.blk (pre_stack h) hwf ht hm (fun _ ↦ wr0 (pre_stack h) hw hhi))
    ht (blk_same (pre_stack h) hwf ht hw hhi) hpt

theorem clOutFrame (h : VerifyBusBalancePre a s0 L m0) {j : Nat} (hj : j < 7168) :
    ¬outs m0 (loc m0 j) := by
  intro ho
  exact outs_not_frame h _ ho (by
    have hh := loc_inR (pre_stack h) (o := 0) (n := 7176) (Nat.zero_le j) (by omega) (by decide)
    simpa only [loc, off_zero] using hh)

/-- The transcript and a local interval are the only non-stack writes of a scalar call. -/
abbrev LocalT (m0 : MachineData) (o n : Nat) (q : BitVec 64) : Prop :=
  InRange (loc m0 o) n q ∨ InRange (reg m0 .rdi) tstateBytes q

theorem keepLocalT (h : VerifyBusBalancePre a s0 L m0)
    {c N o n : Nat} {s : MachineData} {t : Mem 64} {ivs : List (Nat × Nat)}
    (hsp : rspOf s = loc m0 c) (hc : c ≤ 7168) (hle : 7168 - c + N ≤ NN)
    (hs : NativeRustcVm.SameOutside s.dmem t (fun q ↦ InRange (stackBelow s N) N q ∨ LocalT m0 o n q))
    (ho : o + n ≤ 7176) (hlt : ivs.all (fun p ↦ decide (p.2 ≤ 7168)) = true)
    (hge : ivs.all (fun p ↦ decide (c ≤ p.1)) = true)
    (hap : ivs.all (fun p ↦ decide (p.2 ≤ o) || decide (o + n ≤ p.1)) = true) :
    KeepIv ivs m0 s.dmem t := by
  let d : MachineData := { s with dmem := t }
  change KeepIv ivs m0 s.dmem d.dmem
  refine keepIv_call (pre_stack h) hsp hc hle (m2 := d) hs hlt hge fun j hj hq ↦ ?_
  have hl := inIv_lt hlt hj
  exact hq.elim (loc_notIn (pre_stack h) (by omega) ho (inIv_apart hap hj))
    (fun ht ↦ clOutFrame h hl (.inl ht))

theorem phaseTest (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    {b : List Directive} {j j' : Nat} {S : SState} {c : SBool}
    (hi : b.IsInfixAt code j) (hne : b ≠ []) (hn : j + b.length = j')
    (hr : exec b (fS 88) = some (S, .cond c lF)) (hok : TestOk S) {d : MachineData} (hfr : St m0 88 d)
    (hfail : c.eval (frameEnv m0 d 7168 [] (fun _ ↦ 0) 0) = true → (verifyBusBalance L).run s0 = none)
    (next : ∀ d', St m0 88 d' → d'.dmem = d.dmem → (∀ r ∈ nsp, reg d' r = reg d r) →
      c.eval (frameEnv m0 d 7168 [] (fun _ ↦ 0) 0) = false →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d', Host.addrOf (k + j')⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + j)⟩ := by
  refine test_spec hp h (infix_of hi hne hp) rfl (hr.trans (by rw [after_eq hr])) ?_ hfr hfail
    fun d' hf hm hk hc ↦ ?_
  · rwa [after_eq hr]
  · rw [Nat.add_assoc, hn]
    exact next d' hf hm hk hc

theorem testAlPhase (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    {b : List Directive} {j j' : Nat} {S : SState} (hi : b.IsInfixAt code j) (hne : b ≠ [])
    (hn : j + b.length = j') (hr : exec b (fS 88) = some (S, .cond alZ lF)) (hok : TestOk S)
    {d : MachineData} (hfr : St m0 88 d) (hal : boolRet d = 1)
    (next : ∀ d', St m0 88 d' → d'.dmem = d.dmem → (∀ r ∈ nsp, reg d' r = reg d r) →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d', Host.addrOf (k + j')⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + j)⟩ :=
  phaseTest hp h hi hne hn hr hok hfr (fun hf ↦ by rw [alZ_false hal] at hf; cases hf)
    fun d' hf hm hk _ ↦ next d' hf hm hk

abbrev ShareRun (aState : TState) (L : LayoutW) (w pt tv mem : Array EW)
    (beta mf bf : EW) (s : TState) : Prop :=
  (verifyBusBalance L).run aState =
    ((bytecodeShare w (pt.extract 0 L.logBytecode)).run s).bind fun y ↦
      some (resultOf L w beta pt tv mem mf bf y.1.1 y.1.2.1 y.1.2.2, y.2)

abbrev ByteExtend [Kraken.Labels] := Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BufEW67Extend.entryLabel)
  (BufEWExtendPre 67) (BufEWExtendPost 67)

abbrev ByteShareSpec [Kraken.Labels] (a : NativeRustcVm.Region) :=
  ∀ s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BytecodeShare.entryLabel)
    (BytecodeSharePre a s) (BytecodeSharePost a s)


end
end NativeRustcVmX64.Bus.VerifyBusBalance
