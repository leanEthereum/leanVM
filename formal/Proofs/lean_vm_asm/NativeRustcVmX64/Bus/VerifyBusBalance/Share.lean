module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Keep
public import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimExec
public import NativeRustcVmX64.Bus.VerifyBusBalance.FpState
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW67Extend.Names

/-! The shared claim-phase frame and the extension of the bytecode point. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt BufEWAt ewOf)

set_option linter.concreteInstances false

public section

/-- The state kept through the reads, the claim pushes and the bytecode point: the weights `w`
of the slot point `sp`. -/
structure ClaimCore (m0 : MachineData) (L : LayoutW) (w sp pt tv : Array EW) (beta : EW)
    (d : Mem 64) : Prop where
  wordBus : WordAt d (loc m0 104) (UInt64.ofBitVec (reg m0 .rcx))
  wordT : WordAt d (loc m0 120) (UInt64.ofBitVec (reg m0 .rdi))
  wordPub : WordAt d (loc m0 232) (UInt64.ofBitVec (reg m0 .rdx))
  push : BusLayoutWAt d (loc m0 4264) (pushL L)
  pull : BusLayoutWAt d (loc m0 5152) (pullL L)
  count : BusLayoutWAt d (loc m0 6040) (countL L)
  weights : EWsAt d (loc m0 3880) w.toList
  wsz : w.size = 16
  slot : EWsAt d (loc m0 1928) sp.toList
  ssz : sp.size = 4
  betaAt : EWAt d (loc m0 2096) beta
  gkr : GkrStateWAt d (loc m0 2288) ⟨tv, pt⟩

abbrev coreIv : List (Nat × Nat) := [(104, 112), (120, 128), (232, 240), (1928, 6928)]

theorem ClaimCore.psz {m0 L w sp pt tv beta d} (h : ClaimCore m0 L w sp pt tv beta d) : pt.size ≤ 63 := by
  have hp := h.gkr.point.1
  simpa only [Array.length_toList, busPointCap] using hp

theorem ClaimCore.ptn {m0 L w sp pt tv beta d} (h : ClaimCore m0 L w sp pt tv beta d) :
    WordAt d (loc m0 2360) pt.size.toUInt64 := by
  have hw := h.gkr.point.2.1
  change WordAt d (off (loc m0 2288) 72) pt.toList.length.toUInt64 at hw
  rwa [off_off, Array.length_toList] at hw

theorem ClaimCore.ptAt {m0 L w sp pt tv beta d} (h : ClaimCore m0 L w sp pt tv beta d) :
    EWsAt d (loc m0 2368) pt.toList := by
  have he := h.gkr.point.2.2
  change EWsAt d (off (off (loc m0 2288) 72) 8) pt.toList at he
  rwa [off_off, off_off] at he

theorem ClaimCore.keep {m0 L w sp pt tv beta d d'} (h : ClaimCore m0 L w sp pt tv beta d)
    (hs : KeepIv coreIv m0 d d') : ClaimCore m0 L w sp pt tv beta d' := by
  have i0 : (104, 112) ∈ coreIv := by simp
  have i1 : (120, 128) ∈ coreIv := by simp
  have i2 : (232, 240) ∈ coreIv := by simp
  have i3 : (1928, 6928) ∈ coreIv := by simp
  have hs' {o n : Nat} (ho : 1928 ≤ o) (hn : o + n ≤ 6928) : Same d d' (loc m0 o) n := hs.sameIn i3 ho hn
  have hp : BufEWAt d' (off (loc m0 2288) 72) busPointCap pt.toList := by
    rw [off_off]
    exact NativeRustcVm.Layout.BufEWAt.of_same (by simpa only [off_off] using h.gkr.point)
      (hs' (o := 2360) (n := 1520) (by decide) (by decide)) (by decide)
  exact ⟨NativeRustcVm.Layout.WordAt.of_same h.wordBus (hs.sameIn i0 (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same h.wordT (hs.sameIn i1 (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same h.wordPub (hs.sameIn i2 (by decide) (by decide)) le_rfl,
    BusLayoutWAt.of_same h.push (hs' (by decide) (by decide)),
    BusLayoutWAt.of_same h.pull (hs' (by decide) (by decide)),
    BusLayoutWAt.of_same h.count (hs' (by decide) (by decide)),
    NativeRustcVm.Tables.EWsAt.of_same h.weights (hs' (n := 384) (by decide) (by decide))
      (by rw [Array.length_toList, h.wsz]), h.wsz,
    NativeRustcVm.Tables.EWsAt.of_same h.slot (hs' (n := 96) (by decide) (by decide))
      (by rw [Array.length_toList, h.ssz]), h.ssz,
    NativeRustcVm.Layout.EWAt.of_same h.betaAt (hs' (n := 24) (by decide) (by decide)) le_rfl,
    ⟨h.gkr.values_size, NativeRustcVm.Tables.EWsAt.of_same h.gkr.values
      (hs' (n := 72) (by decide) (by decide)) (by rw [Array.length_toList, h.gkr.values_size]), hp⟩⟩

/-- The registers through the pushes: the two point-prefix lengths, the point and `t`. -/
structure ClaimRegs (m0 : MachineData) (L : LayoutW) (pt : Array EW) (d : MachineData) : Prop where
  rbx : reg d .rbx = reg m0 .rdi
  rbp : reg d .rbp = L.logBytecode.toUInt64.toBitVec
  r12 : reg d .r12 = loc m0 2368
  r13 : reg d .r13 = (min L.logBytecode pt.size).toUInt64.toBitVec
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

/-- The values the claims use and the fingerprint phase needs. -/
structure ClaimMem (m0 : MachineData) (L : LayoutW) (w sp pt tv mem : Array EW)
    (beta mf bf : EW) (d : Mem 64) : Prop extends ClaimCore m0 L w sp pt tv beta d where
  wordCl : WordAt d (loc m0 112) (UInt64.ofBitVec (reg m0 .r8))
  pointLen : WordAt d (loc m0 88) pt.size.toUInt64
  pointPtr : WordAt d (loc m0 96) (UInt64.ofBitVec (loc m0 2368))
  memory : EWsAt d (loc m0 312) mem.toList
  msz : mem.size = 3
  mfAt : EWAt d (loc m0 184) mf
  bfAt : EWAt d (loc m0 208) bf

abbrev claimIv : List (Nat × Nat) := coreIv ++ [(112, 120), (88, 104), (184, 232), (312, 384)]

theorem ClaimMem.keep {m0 L w sp pt tv mem beta mf bf d d'}
    (h : ClaimMem m0 L w sp pt tv mem beta mf bf d) (hs : KeepIv claimIv m0 d d') :
    ClaimMem m0 L w sp pt tv mem beta mf bf d' := by
  have hc : KeepIv coreIv m0 d d' := fun j ⟨p, hp, hl, hh⟩ ↦ hs j ⟨p, List.mem_append_left _ hp, hl, hh⟩
  exact ⟨h.toClaimCore.keep hc,
    NativeRustcVm.Layout.WordAt.of_same h.wordCl (hs.sameIn (lo := 112) (hi := 120) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same h.pointLen (hs.sameIn (lo := 88) (hi := 104) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same h.pointPtr (hs.sameIn (lo := 88) (hi := 104) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Tables.EWsAt.of_same h.memory
      (hs.sameIn (lo := 312) (hi := 384) (n := 72) (by simp) (by decide) (by decide))
      (by rw [Array.length_toList, h.msz]), h.msz,
    NativeRustcVm.Layout.EWAt.of_same h.mfAt
      (hs.sameIn (lo := 184) (hi := 232) (n := 24) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same h.bfAt
      (hs.sameIn (lo := 184) (hi := 232) (n := 24) (by simp) (by decide) (by decide)) le_rfl⟩

structure ClSt (a : NativeRustcVm.Region) (L : LayoutW) (m0 : MachineData) (w sp pt tv mem : Array EW)
    (beta mf bf : EW) (s : TState) (claims : Array ColumnClaimW) (d : MachineData) : Prop where
  fr : St m0 88 d
  sm : ClaimMem m0 L w sp pt tv mem beta mf bf d.dmem
  regs : ClaimRegs m0 L pt d
  ts : TStateAt d.dmem (reg m0 .rdi) a s
  cl : ClaimsWAt d.dmem (reg m0 .r8) claims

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

theorem clCopyEW [Labels] {m0 st st' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} (hm : Match (frameEnv m0 st 6976 rest (fun _ ↦ 0) ret) S st')
    {dst src : Nat} (hcap : dst + 24 ≤ 6984) {x : EW} (hx : EWAt st.dmem (loc m0 src) x)
    (h₀ : ∀ j < 8, findWrite 0 (dst + j) S.mem = some (.load 0 src 8, j))
    (h₁ : ∀ j < 8, findWrite 0 (dst + 8 + j) S.mem = some (.load 0 (src + 8) 8, j))
    (h₂ : ∀ j < 8, findWrite 0 (dst + 16 + j) S.mem = some (.load 0 (src + 16) 8, j)) :
    EWAt st'.dmem (loc m0 dst) x := by
  have hw := NativeRustcVmX64.Arrays.ewAt_of_writes hm (r := 0) rfl hcap h₀ h₁ h₂
  have he := NativeRustcVmX64.Arrays.ewOf_loads (frameEnv m0 st 6976 rest (fun _ ↦ 0) ret) 0 src
  change ewOf st.dmem (loc m0 src) = _ at he
  simp only [NativeRustcVmX64.Arrays.eval_load] at hw
  rw [← he, NativeRustcVm.ewOf_of_ewAt hx] at hw
  exact hw

theorem nextBlock [Host] {p off off' : Nat} {b : List Directive} {d : MachineState}
    (h : d.pc = Host.addrOf (p + off + b.length)) (he : off + b.length = off') :
    d.pc = Host.addrOf (p + off') := by rw [h, Nat.add_assoc, he]

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData} {k : Nat}

/-- Step a block that writes only to the frame, keeping its symbolic effects available. -/
theorem claimBlock (h : VerifyBusBalancePre a s0 L pub m0) {b : List Directive} {j o : Nat}
    {S : SState} {x : Exit} (hin : b.IsInfixAt Host.prog j) (hr : exec b (fS 88) = some (S, x))
    (hm : Mid o S) {lo hi : Nat} (hw : W0 lo hi S) (hhi : hi ≤ 6976)
    {d : MachineData} (hf : St m0 88 d) {R : MachineState → Prop}
    (cont : ∀ t : MachineState, St m0 o t.data →
      Match (frameEnv m0 d 6976 [] (fun _ ↦ 0) (Host.addrOf (j + b.length)).toBitVec) S t.data →
      NativeRustcVm.SameOutside d.dmem t.data.dmem (InRange (fb m0) 6976) →
      PcOk (frameEnv m0 d 6976 [] (fun _ ↦ 0) (Host.addrOf (j + b.length)).toBitVec) x
        (Host.addrOf (j + b.length)) t → Eventually (step1 Host.exe) R t) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf j⟩ := by
  have hwf := wf0 h hf.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (j + b.length)).toBitVec)
  refine exec_then hin hr hwf (fun _ _ ↦ rfl) (match_fS hf) fun t ht hpt ↦ ?_
  exact cont t (hf.blk (pre_stack h) hwf ht hm (fun _ ↦ wr0 (pre_stack h) hw hhi))
    ht (blk_same (pre_stack h) hwf ht hw hhi) hpt

theorem clOutFrame (h : VerifyBusBalancePre a s0 L pub m0) {j : Nat} (hj : j < 6976) :
    ¬outs m0 (loc m0 j) := by
  intro ho
  exact outs_not_frame h _ ho (by
    have hh := loc_inR (pre_stack h) (o := 0) (n := 6984) (Nat.zero_le j) (by omega) (by decide)
    simpa only [loc, off_zero] using hh)

/-- The transcript and a local interval are the only non-stack writes of a scalar call. -/
abbrev LocalT (m0 : MachineData) (o n : Nat) (q : BitVec 64) : Prop :=
  InRange (loc m0 o) n q ∨ InRange (reg m0 .rdi) tstateBytes q

theorem keepLocalT (h : VerifyBusBalancePre a s0 L pub m0)
    {c N o n : Nat} {s : MachineData} {t : Mem 64} {ivs : List (Nat × Nat)}
    (hsp : rspOf s = loc m0 c) (hc : c ≤ 6976) (hle : 6976 - c + N ≤ NN)
    (hs : NativeRustcVm.SameOutside s.dmem t (fun q ↦ InRange (stackBelow s N) N q ∨ LocalT m0 o n q))
    (ho : o + n ≤ 6984) (hlt : ivs.all (fun p ↦ decide (p.2 ≤ 6976)) = true)
    (hge : ivs.all (fun p ↦ decide (c ≤ p.1)) = true)
    (hap : ivs.all (fun p ↦ decide (p.2 ≤ o) || decide (o + n ≤ p.1)) = true) :
    KeepIv ivs m0 s.dmem t := by
  let d : MachineData := { s with dmem := t }
  change KeepIv ivs m0 s.dmem d.dmem
  refine keepIv_call (pre_stack h) hsp hc hle (m2 := d) hs hlt hge fun j hj hq ↦ ?_
  have hl := inIv_lt hlt hj
  exact hq.elim (loc_notIn (pre_stack h) (by omega) ho (inIv_apart hap hj))
    (fun ht ↦ clOutFrame h hl (.inl ht))

theorem phaseTest (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    {b : List Directive} {j j' : Nat} {S : SState} {c : SBool}
    (hi : b.IsInfixAt code j) (hne : b ≠ []) (hn : j + b.length = j')
    (hr : exec b (fS 88) = some (S, .cond c lF)) (hok : TestOk S) {d : MachineData} (hfr : St m0 88 d)
    (hfail : c.eval (frameEnv m0 d 6976 [] (fun _ ↦ 0) 0) = true → (verifyBusBalance L pub).run s0 = none)
    (next : ∀ d', St m0 88 d' → d'.dmem = d.dmem → (∀ r ∈ nsp, reg d' r = reg d r) →
      c.eval (frameEnv m0 d 6976 [] (fun _ ↦ 0) 0) = false →
      Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d', Host.addrOf (k + j')⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d, Host.addrOf (k + j)⟩ := by
  refine test_spec hp h (infix_of hi hne hp) rfl (hr.trans (by rw [after_eq hr])) ?_ hfr hfail
    fun d' hf hm hk hc ↦ ?_
  · rwa [after_eq hr]
  · rw [Nat.add_assoc, hn]
    exact next d' hf hm hk hc

theorem testAlPhase (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    {b : List Directive} {j j' : Nat} {S : SState} (hi : b.IsInfixAt code j) (hne : b ≠ [])
    (hn : j + b.length = j') (hr : exec b (fS 88) = some (S, .cond alZ lF)) (hok : TestOk S)
    {d : MachineData} (hfr : St m0 88 d) (hal : boolRet d = 1)
    (next : ∀ d', St m0 88 d' → d'.dmem = d.dmem → (∀ r ∈ nsp, reg d' r = reg d r) →
      Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d', Host.addrOf (k + j')⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d, Host.addrOf (k + j)⟩ :=
  phaseTest hp h hi hne hn hr hok hfr (fun hf ↦ by rw [alZ_false hal] at hf; cases hf)
    fun d' hf hm hk _ ↦ next d' hf hm hk

abbrev ByteExtend [Labels] := Spec (Labels.label NativeRustcVmX64.Vm.BufEW67Extend.entryLabel)
  (BufEWExtendPre 67) (BufEWExtendPost 67)


end
end NativeRustcVmX64.Bus.VerifyBusBalance
