module

public import NativeRustcVmX64.Bus.VerifyBusBalance.HeadCalls
public import Bridge.NativeRustcVmX64.Code.Vm.BusLayout.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names

/-!
# `verify_bus_balance`'s three layouts (x86-64)

From the entry: `b0` saves the registers, writes the claims pointer at `112` and the framework
sizes at `384` and calls `bus_layout` on the push side; `b1` checks it; `b2` stores the transcript
pointer at `120` and copies the layout to `4272`; `b3` stores its depth at `4264` and calls
`bus_layout` on the pull side; `b4`, `b5` copy it to `5184`; `b6` calls `bus_layout` on the count
side; `b7`, `b8` store the push side's depth at `88`, the public input's pointer at `232` and the
bus pointer at `104`, and copy the count layout to `6104` (`head_spec`, then `AtChallenges`).
-/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData} {k : Nat}

/-- The three layouts at the start of challenge sampling. -/
structure AtChallenges (a : NativeRustcVm.Region) (s : TState) (L : LayoutW)
    (m0 d : MachineData) : Prop where
  fr : St m0 88 d
  wordCl : NativeRustcVm.WordAt d.dmem (loc m0 112) (UInt64.ofBitVec (reg m0 .r8))
  wordBus : NativeRustcVm.WordAt d.dmem (loc m0 104) (UInt64.ofBitVec (reg m0 .rcx))
  wordDepth : NativeRustcVm.WordAt d.dmem (loc m0 88) (pushL L).depth.toUInt64
  wordT : NativeRustcVm.WordAt d.dmem (loc m0 120) (UInt64.ofBitVec (reg m0 .rdi))
  wordPub : NativeRustcVm.WordAt d.dmem (loc m0 232) (UInt64.ofBitVec (reg m0 .rdx))
  push : BusLayoutWAt d.dmem (loc m0 4264) (pushL L)
  pull : BusLayoutWAt d.dmem (loc m0 5184) (pullL L)
  count : BusLayoutWAt d.dmem (loc m0 6104) (countL L)
  xbp : reg d .rbp = L.logBytecode.toUInt64.toBitVec
  x14 : reg d .r14 = reg m0 .rsi
  x15 : reg d .r15 = L.logMemory.toUInt64.toBitVec
  ts : TStateAt d.dmem (reg m0 .rdi) a s

omit [Host] in
theorem cs_saved (r : Reg64) (hr : r ∈ cs) : calleeSaved r = true ∧ r ∈ nsp := by
  simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp [nsp]⟩

/-- **The three layouts** (`b0` to `b8`): the state at `b9`. -/
theorem head_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hbl : ∀ L bl, Spec (Labels.label NativeRustcVmX64.Vm.BusLayout.entryLabel) (BusLayoutPre L bl) (BusLayoutPost L bl))
    (hmc : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hg : ∀ d, AtChallenges a s0 L m0 d →
      Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d, Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b9Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨m0, Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b0Offset)⟩ := by
  have hS := pre_stack h
  have hlo := pre_layOk h
  have hlay := pre_lay h
  have hlm := hlay.log_memory_le
  have hlb := hlay.log_bytecode_le
  obtain ⟨rows, -, -, -, hrows⟩ := hlay.rows
  have hob : optBusLayoutBytes = 928 := rfl
  have hl16 : 16 ≤ layoutBytes := by decide
  -- `b0`: the prologue, the claims pointer, the framework sizes; `bus_layout` of the push side.
  have hwf0 : (frameEnv m0 m0 7072 [(reg m0 .rsi, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b0Offset + b0.length)).toBitVec).WF :=
    Bus.wf1 hS N_ge (fun _ h ↦ h) ⟨fun i hi ↦ hlo.1.1 i (by omega),
      by have := hlo.1.2; unfold NativeRustcX64.NoWrap at this ⊢; omega⟩
      (NativeRustcVm.Apart.mono hlo.2 le_rfl (by omega) le_rfl le_rfl)
  have hm0 : Match (frameEnv m0 m0 7072 [(reg m0 .rsi, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b0Offset + b0.length)).toBitVec) eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, by
      show reg m0 .rsi = reg m0 .rsi + BitVec.ofInt 64 0
      rw [ofInt_zero64, BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0 (fun _ _ ↦ rfl) hm0
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, hw0, wr0', hr121, hrcx1, hrdx1, hrsi1, hrdi1, hrbp1, hr81, hr91, hr151, hr131,
    hr141, hrbx1⟩ := ok_b0
  have fr1 : St m0 80 st1.data :=
    Fr.of_prologue hS N_ge hwf0 hm1 hpro slots_le slots_cs fun w hw ↦ (hw0 w hw).1
  have hs1 := blk_same hS hwf0 hm1 hw0 (by omega)
  have ts1 := ts_keep h (hm1.kept hwf0) hs1 (fun q hq ↦ .inl (frame_stack hS hq)) (pre_ts h)
  have hsp1 : rspOf st1.data = loc m0 80 := fr1.frame.sp
  have lm0 : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rsi) 0) L.logMemory.toUInt64 := by
    rw [off_zero]; exact hlay.log_memory
  have e0 : (Sym.load 1 0 8).eval (frameEnv m0 m0 7072 [(reg m0 .rsi, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b0Offset + b0.length)).toBitVec) = L.logMemory.toUInt64.toBitVec :=
    load_ofMachine (r := 1) rfl lm0
  have e8 : (Sym.load 1 8 8).eval (frameEnv m0 m0 7072 [(reg m0 .rsi, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b0Offset + b0.length)).toBitVec) = L.logBytecode.toUInt64.toBitVec :=
    load_ofMachine (r := 1) rfl hlay.log_bytecode
  have wW1 : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 7072 →
      (∀ t < 8, findWrite 0 (o + t) (after b0 eS).mem = some (v, t)) →
      NativeRustcVm.WordAt st1.data.dmem (loc m0 o) (UInt64.ofBitVec (v.eval
        (frameEnv m0 m0 7072 [(reg m0 .rsi, 16)] (fun _ ↦ 0)
          (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b0Offset + b0.length)).toBitVec))) :=
    fun ho hw ↦ wordAt_write hm1 (r := 0) (b := fb m0) (sz := 7072 + 8) rfl (by omega) hw
  have w384 : NativeRustcVm.WordAt st1.data.dmem (loc m0 384) 0 :=
    wW1 (o := 384) (v := .lit 0) (by omega) (wr0'.find (List.Mem.head _))
  have w392 : NativeRustcVm.WordAt st1.data.dmem (loc m0 392) 1 :=
    wW1 (o := 392) (v := .lit 1) (by omega) (wr0'.find (List.Mem.tail _ (List.Mem.head _)))
  have w400 : NativeRustcVm.WordAt st1.data.dmem (loc m0 400) L.logMemory.toUInt64 := by
    have := wW1 (o := 400) (v := .load 1 0 8) (by omega)
      (wr0'.find (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    rwa [e0, UInt64.ofBitVec_toBitVec] at this
  have w408 : NativeRustcVm.WordAt st1.data.dmem (loc m0 408) L.logBytecode.toUInt64 := by
    have := wW1 (o := 408) (v := .load 1 8 8) (by omega) (wr0'.find
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    rwa [e8, UInt64.ofBitVec_toBitVec] at this
  have wCl : NativeRustcVm.WordAt st1.data.dmem (loc m0 112) (UInt64.ofBitVec (reg m0 .r8)) :=
    wW1 (o := 112) (v := .reg .r8) (by omega) (wr0'.find
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  have xT : reg st1.data .r13 = reg m0 .rdi := hm1.regs .r13 _ hrbx1
  have xMem : reg st1.data .r15 = L.logMemory.toUInt64.toBitVec := (hm1.regs .r15 _ hrbp1).trans e0
  have xPub : reg st1.data .r12 = reg m0 .rdx := hm1.regs .r12 _ hr121
  have xBytecode : reg st1.data .rbp = L.logBytecode.toUInt64.toBitVec :=
    (hm1.regs .rbp _ hr131).trans e8
  have x114 : reg st1.data .r14 = reg m0 .rsi := by
    rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ hr141]
    show reg m0 .rsi + BitVec.ofInt 64 0 = _
    rw [ofInt_zero64, BitVec.add_zero]
  have xBus : reg st1.data .rbx = reg m0 .rcx := hm1.regs .rbx _ hr151
  have x1si : reg st1.data .rsi = loc m0 384 := (hm1.regs .rsi _ hrsi1).trans (eval_ptr0 384)
  have x1dx : (reg st1.data .rdx).toNat = 4 := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx1]; rfl
  have hle : 7072 - 80 + busLayoutStack ≤ NN := le_bl
  simp only [PcOk] at hpc1
  refine bl_call h hbl fr1 hpc1 (side := 0) (it := .pushBlocks) side0_bytes (by simp)
    (by rw [side0_len]; omega) (by rw [side0_len, maxBlocks_eq]) side0_own hrows
    (fw := fwRows L) (fw_nats x1si x1dx w384 w392 w400 w408 hlm hlb)
    (by omega) (fun s hs ↦ by simp [fwRows] at hs; rcases hs with rfl | rfl | rfl | rfl <;> omega)
    (by rw [x1si, x1dx]; exact cal_localIn h fr1 (by omega) hle (by omega) (by omega))
    (by rw [x1si, x1dx]; exact loc_apart hS (by omega) (by omega) (by omega))
    (by
      intro l hl _
      rw [x1si, x1dx]
      exact got_apart_frame (pre_got h) hS hl N_ge (by omega))
    ((hm1.regs .rdi _ hrdi1).trans (eval_ptr0 2288)) (hm1.regs .rcx _ hrcx1)
    (by rw [show reg st1.data .r8 = _ from hm1.regs .r8 _ hr81, side0_len]; rfl)
    (by
      rw [show reg st1.data .r9 = _ from hm1.regs .r9 _ hr91]
      show reg m0 .rsi + BitVec.ofInt 64 0 = _
      rw [ofInt_zero64, BitVec.add_zero])
    fun m2 fr2 ho2 hk2 hcs2 hs2 ↦ ?_
  have hle0 : 7072 - 80 + 0 ≤ NN := le_mem
  have e672 : off (loc m0 2288) 8 = loc m0 2296 := by
    show off (off (fb m0) 2288) 8 = off (fb m0) 2296; rw [off_off]
  have hP2 : BusLayoutWAt m2.dmem (loc m0 2296) (pushL L) := by
    have := ho2.2; rw [e672] at this; exact this
  have k2 : KeepIv [(112, 120), (384, 416)] m0 st1.data.dmem m2.dmem :=
    keepIv_call hS hsp1 (by omega) hle hs2 (by decide) (by decide)
      (notLocalIv h (by decide) (by decide) (by decide))
  have ts2 := call_keep_ts h fr1 hle (by rw [hob]; omega) hk2 hs2 ts1
  have c2 : ∀ r ∈ cs, reg m2 r = reg st1.data r := fun r hr' ↦ hcs2 r (cs_saved r hr').1
  -- `b1`: the push side's tag.
  rw [show k + NativeRustcVmX64.Vm.VerifyBusBalance.b0Offset + b0.length = k + NativeRustcVmX64.Vm.VerifyBusBalance.b1Offset from by rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyBusBalance.b0_next]]
  refine test_spec hp h (j := NativeRustcVmX64.Vm.VerifyBusBalance.b1Offset) (n := b1.length) (infix_of b1_in_code (by simp [b1]) hp) rfl exit_b1
    ok_b1 fr2 (fun hc ↦ by rw [tag32_false ho2.1] at hc; cases hc) fun d3 fr3 hd3 hk3 _ ↦ ?_
  have c3 : ∀ r ∈ cs, reg d3 r = reg st1.data r := fun r hr' ↦
    (hk3 r (cs_saved r hr').2).trans (c2 r hr')
  -- `b2`: save the transcript pointer, then copy the push placement arrays.
  rw [show k + NativeRustcVmX64.Vm.VerifyBusBalance.b1Offset + b1.length = k + NativeRustcVmX64.Vm.VerifyBusBalance.b2Offset from by rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyBusBalance.b1_next]]
  have hwf4 := wf_copy h fr3.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b2Offset + b2.length)).toBitVec)
  refine exec_then (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf4 (fun _ _ ↦ rfl)
    (match_copy h fr3) fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hmid4, hw4, wr4, hrdi4, hrsi4, hrdx4, hr124, hk4⟩ := ok_b2
  have fr4 : St m0 80 st4.data := St.blk fr3 hS hwf4 hm4 hmid4 fun q hq ↦ wr0 hS hw4 (by omega) hq
  have hin4 := writesIn_of_mid hmid4
  have hs4 := blk_same hS hwf4 hm4 hw4 (by omega)
  have hsp4 : rspOf st4.data = loc m0 80 := fr4.frame.sp
  have k4 : KeepIv [(112, 120), (384, 416)] m0 d3.dmem st4.data.dmem :=
    keepIv_block' hwf4 hm4 hin4 (by decide) (by decide +kernel)
  have kS4 : KeepIv [(2288, 3280)] m0 d3.dmem st4.data.dmem :=
    keepIv_block hwf4 hm4 hin4 (W0.reg0 hw4) (by decide) (by decide)
  have ts4 := ts_keep h (hm4.kept hwf4) hs4 (fun q hq ↦ .inl (frame_stack hS hq))
    (show TStateAt d3.dmem (reg m0 .rdi) a s0 by rw [hd3]; exact ts2)
  have hP4 : BusLayoutWAt st4.data.dmem (loc m0 2296) (pushL L) :=
    BusLayoutWAt.of_same (show BusLayoutWAt d3.dmem (loc m0 2296) (pushL L) by rw [hd3]; exact hP2)
      (kS4.sameIn (lo := 2288) (hi := 3280) (by simp) (by omega) (by rw [busLayoutBytes_eq]; omega))
  have wT : NativeRustcVm.WordAt st4.data.dmem (loc m0 120) (UInt64.ofBitVec (reg m0 .rdi)) := by
    have := wordAt_write hm4 (r := 0) (b := fb m0) (sz := 7072 + 8) (o := 120) (v := .reg .r13) rfl
      (by omega) (wr4.find (List.Mem.head _))
    rwa [show (Sym.reg .r13).eval (frameEnv m0 d3 7072 [(gotAddr "memcpy", 8)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b2Offset + b2.length)).toBitVec) = reg m0 .rdi from
        (c3 .r13 (by simp [cs])).trans xT] at this
  have x412 : reg st4.data .r13 = (pushL L).depth.toUInt64.toBitVec :=
    (hm4.regs .r13 _ hr124).trans (load_loc (show NativeRustcVm.WordAt d3.dmem (loc m0 2296) _ by
      rw [hd3]; exact hP2.depth))
  have c4 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg st4.data r = reg st1.data r :=
    fun r hr' ↦ (hk4.reg hm4 hr').trans (c3 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, cs] at hr' ⊢
      rcases hr' with h' | h' | h' | h' | h' <;> simp [h']))
  simp only [PcOk] at hpc4
  refine mc_call h hmc fr4 hpc4 (dst := 4272) (src := 2304) (n := 912) (by omega) (by omega)
    (by omega) (by omega) (by omega) ((hm4.regs .rdi _ hrdi4).trans (eval_ptr0 4272))
    ((hm4.regs .rsi _ hrsi4).trans (eval_ptr0 2304))
    (by rw [show reg st4.data .rdx = _ from hm4.regs .rdx _ hrdx4]; rfl)
    fun m5 fr5 hb5 hk5 hcs5 hs5 ↦ ?_
  have k5 : KeepIv [(112, 128), (384, 416)] m0 st4.data.dmem m5.dmem :=
    keepIv_call hS hsp4 (by omega) hle0 hs5 (by decide) (by decide)
      (notLocalIv h (by omega) (by decide) (by decide))
  have ts5 := call_keep_ts h fr4 hle0 (by omega) hk5 hs5 ts4
  have c5 : ∀ r ∈ cs, reg m5 r = reg st4.data r := fun r hr' ↦ hcs5 r (cs_saved r hr').1
  -- `b3`: the push side's depth at `4264`; `bus_layout` of the pull side.
  rw [show k + NativeRustcVmX64.Vm.VerifyBusBalance.b2Offset + b2.length = k + NativeRustcVmX64.Vm.VerifyBusBalance.b3Offset from by rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyBusBalance.b2_next]]
  have hwf6 := wf0 h fr5.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b3Offset + b3.length)).toBitVec)
  refine exec_then (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hwf6 (fun _ _ ↦ rfl)
    (match_fS fr5) fun st6 hm6 hpc6 ↦ ?_
  obtain ⟨hmid6, hw6, wr6, hrcx6, hrdx6, hrsi6, hrdi6, hr86, hr96, hk6⟩ := ok_b3
  have fr6 : St m0 80 st6.data := St.blk fr5 hS hwf6 hm6 hmid6 fun q hq ↦ wr0 hS hw6 (by omega) hq
  have hin6 := writesIn_of_mid hmid6
  have hs6 := blk_same hS hwf6 hm6 hw6 (by omega)
  have hsp6 : rspOf st6.data = loc m0 80 := fr6.frame.sp
  have k6 : KeepIv [(112, 128), (384, 416)] m0 m5.dmem st6.data.dmem :=
    keepIv_block' hwf6 hm6 hin6 (by decide) (by decide +kernel)
  have ts6 := ts_keep h (hm6.kept hwf6) hs6 (fun q hq ↦ .inl (frame_stack hS hq)) ts5
  have c6 : ∀ r ∈ cs, reg st6.data r = reg st4.data r := fun r hr' ↦
    (hk6.reg hm6 hr').trans (c5 r hr')
  have w2808 : NativeRustcVm.WordAt st6.data.dmem (loc m0 4264) (pushL L).depth.toUInt64 := by
    have := wordAt_write hm6 (r := 0) (b := fb m0) (sz := 7072 + 8) (o := 4264) (v := .reg .r13)
      rfl (by omega) (wr6.find (List.Mem.head _))
    rwa [show (Sym.reg .r13).eval (frameEnv m0 m5 7072 [] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b3Offset + b3.length)).toBitVec) = _ from (c5 .r13 (by simp [cs])).trans x412,
      UInt64.ofBitVec_toBitVec] at this
  have hP6 : BusLayoutWAt st6.data.dmem (loc m0 4264) (pushL L) :=
    blw_copy hP4 w2808 (by
      have e1 : off (loc m0 2296) 8 = loc m0 2304 := by
        show off (off (fb m0) 2296) 8 = off (fb m0) 2304; rw [off_off]
      have e2 : off (loc m0 4264) 8 = loc m0 4272 := by
        show off (off (fb m0) 4264) 8 = off (fb m0) 4272; rw [off_off]
      rw [e1, e2]
      exact copy_keep hb5 (keepB hwf6 hm6 hin6 (j := 4272) (n := 912) (by omega)
        (miss0 hw6 (by omega))))
  have kF6 : KeepIv [(384, 416)] m0 st1.data.dmem st6.data.dmem := by
    have s {d d' : Mem 64} (h : KeepIv [(112, 120), (384, 416)] m0 d d') : KeepIv [(384, 416)] m0 d d' :=
      fun j ⟨p, hp, hj⟩ ↦ h j ⟨p, List.mem_cons_of_mem _ hp, hj⟩
    have t {d d' : Mem 64} (h : KeepIv [(112, 128), (384, 416)] m0 d d') : KeepIv [(384, 416)] m0 d d' :=
      fun j ⟨p, hp, hj⟩ ↦ h j ⟨p, List.mem_cons_of_mem _ hp, hj⟩
    exact (s k2).trans ((KeepIv.rfl' hd3).trans ((s k4).trans ((t k5).trans (t k6))))
  have fw6 : ∀ {o : Nat} {x : UInt64}, 384 ≤ o → o + 8 ≤ 416 →
      NativeRustcVm.WordAt st1.data.dmem (loc m0 o) x →
      NativeRustcVm.WordAt st6.data.dmem (loc m0 o) x := fun h1 h2 hw ↦
    NativeRustcVm.Layout.WordAt.of_same hw (kF6.sameIn (lo := 384) (hi := 416) (by simp) h1 h2)
      le_rfl
  have x6si : reg st6.data .rsi = loc m0 384 := (hm6.regs .rsi _ hrsi6).trans (eval_ptr0 384)
  have x6dx : (reg st6.data .rdx).toNat = 4 := by
    rw [show reg st6.data .rdx = _ from hm6.regs .rdx _ hrdx6]; rfl
  simp only [PcOk] at hpc6
  refine bl_call h hbl fr6 hpc6 (side := 1) (it := .pullBlocks) side1_bytes (by simp)
    (by rw [side1_len]; omega) (by rw [side1_len, maxBlocks_eq]) side1_own hrows
    (fw := fwRows L) (fw_nats x6si x6dx (fw6 (by omega) (by omega) w384)
      (fw6 (by omega) (by omega) w392) (fw6 (by omega) (by omega) w400)
      (fw6 (by omega) (by omega) w408) hlm hlb)
    (by omega) (fun s hs ↦ by simp [fwRows] at hs; rcases hs with rfl | rfl | rfl | rfl <;> omega)
    (by rw [x6si, x6dx]; exact cal_localIn h fr6 (by omega) hle (by omega) (by omega))
    (by rw [x6si, x6dx]; exact loc_apart hS (by omega) (by omega) (by omega))
    (by
      intro l hl _
      rw [x6si, x6dx]
      exact got_apart_frame (pre_got h) hS hl N_ge (by omega))
    ((hm6.regs .rdi _ hrdi6).trans (eval_ptr0 2288)) (hm6.regs .rcx _ hrcx6)
    (by rw [show reg st6.data .r8 = _ from hm6.regs .r8 _ hr86, side1_len]; rfl)
    ((hm6.regs .r9 _ hr96).trans ((c5 .r14 (by simp [cs])).trans ((c4 .r14 (by simp)).trans x114)))
    fun m7 fr7 ho7 hk7 hcs7 hs7 ↦ ?_
  have hQ7 : BusLayoutWAt m7.dmem (loc m0 2296) (pullL L) := by
    have := ho7.2; rw [e672] at this; exact this
  have kE7 : KeepIv [(112, 128), (4264, 5184)] m0 st6.data.dmem m7.dmem :=
    keepIv_call hS hsp6 (by omega) hle hs7 (by decide) (by decide)
      (notLocalIv h (by decide) (by decide) (by decide))
  have ts7 := call_keep_ts h fr6 hle (by rw [hob]; omega) hk7 hs7 ts6
  have c7 : ∀ r ∈ cs, reg m7 r = reg st4.data r := fun r hr' ↦
    (hcs7 r (cs_saved r hr').1).trans (c6 r hr')
  -- `b4`: the pull side's tag.
  rw [show k + NativeRustcVmX64.Vm.VerifyBusBalance.b3Offset + b3.length = k + NativeRustcVmX64.Vm.VerifyBusBalance.b4Offset from by rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyBusBalance.b3_next]]
  refine test_spec hp h (j := NativeRustcVmX64.Vm.VerifyBusBalance.b4Offset) (n := b4.length) (infix_of b4_in_code (by simp [b4]) hp) rfl exit_b4
    ok_b4 fr7 (fun hc ↦ by rw [tag8_false ho7.1] at hc; cases hc) fun d8 fr8 hd8 hk8 _ ↦ ?_
  have c8 : ∀ r ∈ cs, reg d8 r = reg st4.data r := fun r hr' ↦
    (hk8 r (cs_saved r hr').2).trans (c7 r hr')
  -- `b5`: `memcpy(5184, 2296, 920)`.
  rw [show k + NativeRustcVmX64.Vm.VerifyBusBalance.b4Offset + b4.length = k + NativeRustcVmX64.Vm.VerifyBusBalance.b5Offset from by rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyBusBalance.b4_next]]
  have hwf9 := wf_copy h fr8.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b5Offset + b5.length)).toBitVec)
  refine exec_then (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf9 (fun _ _ ↦ rfl)
    (match_copy h fr8) fun st9 hm9 hpc9 ↦ ?_
  obtain ⟨hmid9, hw9, hrdi9, hrsi9, hrdx9, hk9⟩ := ok_b5
  have fr9 : St m0 80 st9.data := St.blk fr8 hS hwf9 hm9 hmid9 fun q hq ↦ wr0 hS hw9 (by omega) hq
  have hin9 := writesIn_of_mid hmid9
  have hs9 := blk_same hS hwf9 hm9 hw9 (by omega)
  have hsp9 : rspOf st9.data = loc m0 80 := fr9.frame.sp
  have kE9 : KeepIv [(112, 128), (4264, 5184)] m0 d8.dmem st9.data.dmem :=
    keepIv_block hwf9 hm9 hin9 (W0.reg0 hw9) (by decide) (by decide)
  have kS9 : KeepIv [(2288, 3280)] m0 d8.dmem st9.data.dmem :=
    keepIv_block hwf9 hm9 hin9 (W0.reg0 hw9) (by decide) (by decide)
  have ts9 := ts_keep h (hm9.kept hwf9) hs9 (fun q hq ↦ .inl (frame_stack hS hq))
    (show TStateAt d8.dmem (reg m0 .rdi) a s0 by rw [hd8]; exact ts7)
  have hQ9 : BusLayoutWAt st9.data.dmem (loc m0 2296) (pullL L) :=
    BusLayoutWAt.of_same (show BusLayoutWAt d8.dmem (loc m0 2296) (pullL L) by rw [hd8]; exact hQ7)
      (kS9.sameIn (lo := 2288) (hi := 3280) (by simp) (by omega) (by rw [busLayoutBytes_eq]; omega))
  have c9 : ∀ r ∈ cs, reg st9.data r = reg st4.data r := fun r hr' ↦
    (hk9.reg hm9 hr').trans (c8 r hr')
  simp only [PcOk] at hpc9
  refine mc_call h hmc fr9 hpc9 (dst := 5184) (src := 2296) (n := lit% busLayoutBytes) (by omega) (by omega)
    (by omega) (by omega) (by omega) ((hm9.regs .rdi _ hrdi9).trans (eval_ptr0 5184))
    ((hm9.regs .rsi _ hrsi9).trans (eval_ptr0 2296))
    (by rw [show reg st9.data .rdx = _ from hm9.regs .rdx _ hrdx9]; rfl)
    fun m10 fr10 hb10 hk10 hcs10 hs10 ↦ ?_
  have hQ10 : BusLayoutWAt m10.dmem (loc m0 5184) (pullL L) := busLayoutWAt_transfer
    (fun i hi x hx ↦ get_of_copy hb10 i hi x hx) hQ9
  have kE10 : KeepIv [(112, 128), (4264, 5184)] m0 st9.data.dmem m10.dmem :=
    keepIv_call hS hsp9 (by omega) hle0 hs10 (by decide) (by decide)
      (notLocalIv h (by omega) (by decide) (by decide))
  have ts10 := call_keep_ts h fr9 hle0 (by omega) hk10 hs10 ts9
  have c10 : ∀ r ∈ cs, reg m10 r = reg st4.data r := fun r hr' ↦
    (hcs10 r (cs_saved r hr').1).trans (c9 r hr')
  -- `b6`: `bus_layout` of the count side.
  rw [show k + NativeRustcVmX64.Vm.VerifyBusBalance.b5Offset + b5.length = k + NativeRustcVmX64.Vm.VerifyBusBalance.b6Offset from by rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyBusBalance.b5_next]]
  have hwf11 := wf0 h fr10.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b6Offset + b6.length)).toBitVec)
  refine exec_then (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hwf11 (fun _ _ ↦ rfl)
    (match_fS fr10) fun st11 hm11 hpc11 ↦ ?_
  obtain ⟨hmid11, hw11, hrcx11, hrdx11, hrsi11, hrdi11, hr811, hr911, hk11⟩ := ok_b6
  have fr11 : St m0 80 st11.data :=
    St.blk fr10 hS hwf11 hm11 hmid11 fun q hq ↦ wr0 hS hw11 (by omega) hq
  have hin11 := writesIn_of_mid hmid11
  have hs11 := blk_same hS hwf11 hm11 hw11 (by omega)
  have hsp11 : rspOf st11.data = loc m0 80 := fr11.frame.sp
  have kE11 : KeepIv [(112, 128), (4264, 5184)] m0 m10.dmem st11.data.dmem :=
    keepIv_block hwf11 hm11 hin11 (W0.reg0 hw11) (by decide) (by decide)
  have kP11 : KeepIv [(5184, 6104)] m0 m10.dmem st11.data.dmem :=
    keepIv_block hwf11 hm11 hin11 (W0.reg0 hw11) (by decide) (by decide)
  have ts11 := ts_keep h (hm11.kept hwf11) hs11 (fun q hq ↦ .inl (frame_stack hS hq)) ts10
  have c11 : ∀ r ∈ cs, reg st11.data r = reg st4.data r := fun r hr' ↦
    (hk11.reg hm11 hr').trans (c10 r hr')
  have x11si : reg st11.data .rsi = BitVec.ofNat 64 8 := hm11.regs .rsi _ hrsi11
  have x11dx : (reg st11.data .rdx).toNat = 0 := by
    rw [show reg st11.data .rdx = _ from hm11.regs .rdx _ hrdx11]; rfl
  have hb8 : 6992 + busLayoutStack + 8 ≤ NN := by decide
  simp only [PcOk] at hpc11
  refine bl_call h hbl fr11 hpc11 (side := 2) (it := .countBlocks) side2_bytes (by simp)
    (by rw [side2_len]; omega) (by rw [side2_len, maxBlocks_eq]; omega) side2_own hrows
    (fw := #[]) (by rw [x11dx]; rfl) (by omega) (by simp)
    (by
      rw [x11si, x11dx]
      refine ⟨⟨fun i hi ↦ absurd hi (by omega), by
        show (BitVec.ofNat 64 8).toNat + 8 * 0 ≤ 2 ^ 64; simp⟩, ?_⟩
      show (BitVec.ofNat 64 8).toNat + 8 * 0 ≤ (stackBelow st11.data busLayoutStack).toNat ∨ _
      left
      have := rsp_ge hS
      have hl := loc_toNat hS (j := 80) (by omega)
      rw [stackBelow_toNat (by rw [hsp11, hl]; omega), hsp11, hl]
      simp only [BitVec.toNat_ofNat]
      omega)
    (by
      rw [x11si, x11dx]
      show _ ∨ (BitVec.ofNat 64 8).toNat + 8 * 0 ≤ (loc m0 2288).toNat
      right
      have := rsp_ge hS
      rw [loc_toNat hS (by omega)]
      simp only [BitVec.toNat_ofNat]
      omega)
    (by intro _ _ hn; rw [x11dx] at hn; omega)
    ((hm11.regs .rdi _ hrdi11).trans (eval_ptr0 2288)) (hm11.regs .rcx _ hrcx11)
    (by rw [show reg st11.data .r8 = _ from hm11.regs .r8 _ hr811, side2_len]; rfl)
    ((hm11.regs .r9 _ hr911).trans ((c10 .r14 (by simp [cs])).trans ((c4 .r14 (by simp)).trans x114)))
    fun m12 fr12 ho12 hk12 hcs12 hs12 ↦ ?_
  have hC12 : BusLayoutWAt m12.dmem (loc m0 2296) (countL L) := by
    have := ho12.2; rw [e672] at this; exact this
  have kE12 : KeepIv [(112, 128), (4264, 5184)] m0 st11.data.dmem m12.dmem :=
    keepIv_call hS hsp11 (by omega) hle hs12 (by decide) (by decide)
      (notLocalIv h (by decide) (by decide) (by decide))
  have kP12 : KeepIv [(5184, 6104)] m0 st11.data.dmem m12.dmem :=
    keepIv_call hS hsp11 (by omega) hle hs12 (by decide) (by decide)
      (notLocalIv h (by decide) (by decide) (by decide))
  have ts12 := call_keep_ts h fr11 hle (by rw [hob]; omega) hk12 hs12 ts11
  have c12 : ∀ r ∈ cs, reg m12 r = reg st4.data r := fun r hr' ↦
    (hcs12 r (cs_saved r hr').1).trans (c11 r hr')
  -- `b7`: the count side's tag.
  rw [show k + NativeRustcVmX64.Vm.VerifyBusBalance.b6Offset + b6.length = k + NativeRustcVmX64.Vm.VerifyBusBalance.b7Offset from by rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyBusBalance.b6_next]]
  refine test_spec hp h (j := NativeRustcVmX64.Vm.VerifyBusBalance.b7Offset) (n := b7.length) (infix_of b7_in_code (by simp [b7]) hp) rfl exit_b7
    ok_b7 fr12 (fun hc ↦ by rw [tag8_false ho12.1] at hc; cases hc) fun d13 fr13 hd13 hk13 _ ↦ ?_
  have c13 : ∀ r ∈ cs, reg d13 r = reg st4.data r := fun r hr' ↦
    (hk13 r (cs_saved r hr').2).trans (c12 r hr')
  -- `b8`: save the depth, the public input's and the bus pointers, then copy the count layout.
  rw [show k + NativeRustcVmX64.Vm.VerifyBusBalance.b7Offset + b7.length = k + NativeRustcVmX64.Vm.VerifyBusBalance.b8Offset from by rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyBusBalance.b7_next]]
  have hwf14 := wf_copy h fr13.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b8Offset + b8.length)).toBitVec)
  refine exec_then (infix_of b8_in_code (by simp [b8]) hp) exit_b8 hwf14 (fun _ _ ↦ rfl)
    (match_copy h fr13) fun st14 hm14 hpc14 ↦ ?_
  obtain ⟨hmid14, hw14, wr14, hrdi14, hrsi14, hrdx14, hk14⟩ := ok_b8
  have fr14 : St m0 80 st14.data :=
    St.blk fr13 hS hwf14 hm14 hmid14 fun q hq ↦ wr0 hS hw14 (by omega) hq
  have hin14 := writesIn_of_mid hmid14
  have hs14 := blk_same hS hwf14 hm14 hw14 (by omega)
  have hsp14 : rspOf st14.data = loc m0 80 := fr14.frame.sp
  have wsv : ∀ {o : Nat} {v : Sym} {x : BitVec 64}, o + 8 ≤ 7072 →
      (o, v) ∈ [(88, Sym.reg .r13), (232, .reg .r12), (104, .reg .rbx)] →
      v.eval (frameEnv m0 d13 7072 [(gotAddr "memcpy", 8)] (fun _ ↦ 0)
        (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyBusBalance.b8Offset + b8.length)).toBitVec) = x →
      NativeRustcVm.WordAt st14.data.dmem (loc m0 o) (UInt64.ofBitVec x) := by
    intro o v x ho hmem he
    have := wordAt_write hm14 (r := 0) (b := fb m0) (sz := 7080) (o := o) (v := v) rfl (by omega)
      (wr14.find hmem)
    rwa [he] at this
  have wDep : NativeRustcVm.WordAt st14.data.dmem (loc m0 88) (pushL L).depth.toUInt64 := by
    have := wsv (o := 88) (v := .reg .r13) (by omega) (by simp)
      ((c13 .r13 (by simp [cs])).trans x412)
    rwa [UInt64.ofBitVec_toBitVec] at this
  have wPub : NativeRustcVm.WordAt st14.data.dmem (loc m0 232) (UInt64.ofBitVec (reg m0 .rdx)) :=
    wsv (o := 232) (v := .reg .r12) (by omega) (by simp)
      ((c13 .r12 (by simp [cs])).trans ((c4 .r12 (by simp)).trans xPub))
  have wBus : NativeRustcVm.WordAt st14.data.dmem (loc m0 104) (UInt64.ofBitVec (reg m0 .rcx)) :=
    wsv (o := 104) (v := .reg .rbx) (by omega) (by simp)
      ((c13 .rbx (by simp [cs])).trans ((c4 .rbx (by simp)).trans xBus))
  have kE14 : KeepIv [(112, 128), (4264, 5184)] m0 d13.dmem st14.data.dmem :=
    keepIv_block' hwf14 hm14 hin14 (by decide) (by decide +kernel)
  have kP14 : KeepIv [(5184, 6104)] m0 d13.dmem st14.data.dmem :=
    keepIv_block hwf14 hm14 hin14 (W0.reg0 hw14) (by decide) (by decide)
  have kS14 : KeepIv [(2288, 3280)] m0 d13.dmem st14.data.dmem :=
    keepIv_block hwf14 hm14 hin14 (W0.reg0 hw14) (by decide) (by decide)
  have ts14 := ts_keep h (hm14.kept hwf14) hs14 (fun q hq ↦ .inl (frame_stack hS hq))
    (show TStateAt d13.dmem (reg m0 .rdi) a s0 by rw [hd13]; exact ts12)
  have hC14 : BusLayoutWAt st14.data.dmem (loc m0 2296) (countL L) :=
    BusLayoutWAt.of_same (show BusLayoutWAt d13.dmem (loc m0 2296) (countL L) by
      rw [hd13]; exact hC12)
      (kS14.sameIn (lo := 2288) (hi := 3280) (by simp) (by omega) (by rw [busLayoutBytes_eq]; omega))
  have c14 : ∀ r ∈ cs, reg st14.data r = reg st4.data r := fun r hr' ↦
    (hk14.reg hm14 hr').trans (c13 r hr')
  simp only [PcOk] at hpc14
  refine mc_call h hmc fr14 hpc14 (dst := 6104) (src := 2296) (n := lit% busLayoutBytes) (by omega) (by omega)
    (by omega) (by omega) (by omega) ((hm14.regs .rdi _ hrdi14).trans (eval_ptr0 6104))
    ((hm14.regs .rsi _ hrsi14).trans (eval_ptr0 2296))
    (by rw [show reg st14.data .rdx = _ from hm14.regs .rdx _ hrdx14]; rfl)
    fun m15 fr15 hb15 hk15 hcs15 hs15 ↦ ?_
  have hC15 : BusLayoutWAt m15.dmem (loc m0 6104) (countL L) := busLayoutWAt_transfer
    (fun i hi x hx ↦ get_of_copy hb15 i hi x hx) hC14
  have kE15 : KeepIv [(112, 128), (4264, 5184)] m0 st14.data.dmem m15.dmem :=
    keepIv_call hS hsp14 (by omega) hle0 hs15 (by decide) (by decide)
      (notLocalIv h (by omega) (by decide) (by decide))
  have kP15 : KeepIv [(5184, 6104)] m0 st14.data.dmem m15.dmem :=
    keepIv_call hS hsp14 (by omega) hle0 hs15 (by decide) (by decide)
      (notLocalIv h (by omega) (by decide) (by decide))
  have kBus : KeepIv [(88, 128), (232, 240)] m0 st14.data.dmem m15.dmem :=
    keepIv_call hS hsp14 (by omega) hle0 hs15 (by decide) (by decide)
      (notLocalIv h (by omega) (by decide) (by decide))
  have ts15 := call_keep_ts h fr14 hle0 (by omega) hk15 hs15 ts14
  have c15 : ∀ r ∈ cs, reg m15 r = reg st4.data r := fun r hr' ↦
    (hcs15 r (cs_saved r hr').1).trans (c14 r hr')
  -- The state at `b9`.
  rw [show k + NativeRustcVmX64.Vm.VerifyBusBalance.b8Offset + b8.length = k + NativeRustcVmX64.Vm.VerifyBusBalance.b9Offset from by rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyBusBalance.b8_next]]
  have kE : KeepIv [(112, 128), (4264, 5184)] m0 st6.data.dmem m15.dmem :=
    kE7.trans ((KeepIv.rfl' hd8).trans (kE9.trans (kE10.trans (kE11.trans (kE12.trans
      ((KeepIv.rfl' hd13).trans (kE14.trans kE15)))))))
  have kP : KeepIv [(5184, 6104)] m0 m10.dmem m15.dmem :=
    kP11.trans (kP12.trans ((KeepIv.rfl' hd13).trans (kP14.trans kP15)))
  have kC2 : KeepIv [(112, 120), (384, 416)] m0 st1.data.dmem st4.data.dmem :=
    k2.trans ((KeepIv.rfl' hd3).trans k4)
  have wCl4 : NativeRustcVm.WordAt st4.data.dmem (loc m0 112) (UInt64.ofBitVec (reg m0 .r8)) :=
    NativeRustcVm.Layout.WordAt.of_same wCl
      (kC2.sameIn (lo := 112) (hi := 120) (by simp) (by omega) (by omega)) le_rfl
  have wCl' : NativeRustcVm.WordAt st6.data.dmem (loc m0 112) (UInt64.ofBitVec (reg m0 .r8)) :=
    NativeRustcVm.Layout.WordAt.of_same wCl4 ((k5.sameIn (lo := 112) (hi := 128) (by simp)
      (by omega) (by omega)).trans (k6.sameIn (lo := 112) (hi := 128) (by simp) (by omega)
      (by omega))) le_rfl
  have wT' : NativeRustcVm.WordAt st6.data.dmem (loc m0 120) (UInt64.ofBitVec (reg m0 .rdi)) :=
    NativeRustcVm.Layout.WordAt.of_same wT ((k5.sameIn (lo := 112) (hi := 128) (by simp)
      (by omega) (by omega)).trans (k6.sameIn (lo := 112) (hi := 128) (by simp) (by omega)
      (by omega))) le_rfl
  have hb : busLayoutBytes = lit% busLayoutBytes := busLayoutBytes_eq
  exact hg m15 ⟨fr15, NativeRustcVm.Layout.WordAt.of_same wCl'
      (kE.sameIn (lo := 112) (hi := 128) (by simp) (by omega) (by omega)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same wBus
      (kBus.sameIn (lo := 88) (hi := 128) (by simp) (by omega) (by omega)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same wDep
      (kBus.sameIn (lo := 88) (hi := 128) (by simp) (by omega) (by omega)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same wT'
      (kE.sameIn (lo := 112) (hi := 128) (by simp) (by omega) (by omega)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same wPub
      (kBus.sameIn (lo := 232) (hi := 240) (by simp) (by omega) (by omega)) le_rfl,
    BusLayoutWAt.of_same hP6 (kE.sameIn (lo := 4264) (hi := 5184) (by simp) (by omega) (by omega)),
    BusLayoutWAt.of_same hQ10 (kP.sameIn (lo := 5184) (hi := 6104) (by simp) (by omega)
      (by omega)), hC15,
    (c15 .rbp (by simp [cs])).trans ((c4 .rbp (by simp)).trans xBytecode),
    (c15 .r14 (by simp [cs])).trans ((c4 .r14 (by simp)).trans x114),
    (c15 .r15 (by simp [cs])).trans ((c4 .r15 (by simp)).trans xMem), ts15⟩

end

end NativeRustcVmX64.Bus.VerifyBusBalance
