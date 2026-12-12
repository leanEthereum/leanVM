module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Body
public import NativeRustcVmX64.Code.Vm.BitLength.Names
public import NativeRustcVmX64.Code.Vm.TStateGrind.Names
public import NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmX64.Bus.GkrModel
public import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region)

public section

abbrev Stk (m0 : MachineData) := NativeRustcVm.InRange (stackBelow m0 N) N

variable {m0 d d' : MachineData}

theorem stack_write (hs : StackOk m0 N) {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hwf : (frameEnv m0 d F rest vs ret).WF) (hw : FrameOnly S)
    {q : BitVec 64} (hq : Written (frameEnv m0 d F rest vs ret) S q) : Stk m0 q :=
  inRange_frame_stack hs.2.1 hs.1 (by decide) (written_frame hwf hw hq)

theorem stack_block [Labels] (hs : StackOk m0 N) {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hwf : (frameEnv m0 d F rest vs ret).WF) (hw : FrameOnly S)
    (hm : Match (frameEnv m0 d F rest vs ret) S d') : NativeRustcVm.SameOutside d.dmem d'.dmem (Stk m0) :=
  fun _ hq ↦ hm.get?_mem0 hwf (fun hh ↦ hq (stack_write hs hwf hw hh))

theorem stack_call (hs : StackOk m0 N) (hb : BodyAt m0 0 d) {Sc : Nat} (hSc : F + Sc ≤ N)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (stackBelow d Sc) Sc q) : Stk m0 q := by
  have hsp : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  exact (inRange_callee hsp hs.2.1 hs.1 hSc hq).1

theorem protectedGot [Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
    (h : PreOk a s inst first claim iw m0) {Sc : Nat} (hb : BodyAt m0 0 d) (hSc : F + Sc ≤ N)
    {rs : List (BitVec 64 × Nat)}
    (hap : ∀ l ∈ ["memcpy"], ∀ x ∈ rs, NativeRustcX64.Apart (gotAddr l) 8 x.1 x.2) :
    GotAt d Sc rs ["memcpy"] := by
  refine (context h).gotAt (hb.at h) hSc h.got hb.same (fun q hq ↦ ?_) hap
  obtain ⟨r, hr, hq⟩ := hq
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Or.inl hq
  · exact Or.inr ⟨(r.addr, r.size), List.mem_map.mpr ⟨r, List.mem_append_left _ hr, rfl⟩,
      (Areas.ok h.areas (List.mem_append_left _ hr)).2, hq⟩

theorem testAl {d : MachineData} {b : Bool} (h : OkAl d b) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg d .rax) (reg d .rax)) 0#64 = !b := by
  have hx : low .W8 (reg d .rax) = BitVec.ofNat 8 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    change (reg d .rax).toNat % 256 = b.toNat % 256
    cases b <;> exact h
  simp only [CmpOp.apply, BinOp.apply, hx, BitVec.and_self]
  cases b <;> decide

/-- The prologue's registers, instances and transcript at the first challenge multiplication. -/
structure Challenge (a : Region) (s : TState) (inst : Array EW) (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a { s with sponge := s.sponge.squeeze.2 }
  rax : reg d .rax = s.sponge.squeeze.1.c0.toBitVec
  rdx : reg d .rdx = s.sponge.squeeze.1.c1.toBitVec
  rbx : reg d .rbx = reg m0 .r9
  r13 : reg d .r13 = stackArg m0 0
  rbp : reg d .rbp = reg m0 .r8
  r15 : reg d .r15 = tA m0
  firstPtr : frameWord m0 d 16 (reg m0 .rcx)
  instSize : frameWord m0 d 104 (BitVec.ofNat 64 inst.size)
  instPtr : frameWord m0 d 184 (reg m0 .rsi)

/-- In the opening prologue the configured two-claim grind has zero bits. -/
structure BeforeSqueeze (a : Region) (s : TState) (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a s
  rbx : reg d .rbx = reg m0 .r9
  rbp : reg d .rbp = reg m0 .r8
  r13 : reg d .r13 = reg m0 .rdx
  r14 : reg d .r14 = reg m0 .rsi
  r15 : reg d .r15 = tA m0
  firstPtr : frameWord m0 d 16 (reg m0 .rcx)

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

public theorem begin_open (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hbit : Spec (Labels.label NativeRustcVmX64.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost)
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateGrind.entryLabel)
      (GrindPre a s) (GrindPost a s)) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b3Offset) ∧ BeforeSqueeze a s m0 u.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hwf0 := frame_only_wf h.stack (d := m0) (fun _ hx ↦ hx)
    (vs := fun _ ↦ 0) (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
  have hm0 : Match (frameEnv m0 m0 F [] (fun _ ↦ 0) (Host.addrOf (k + b0Offset + b0.length)).toBitVec) entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 (fun _ _ ↦ rfl) rfl hm0
    fun m1 hm1 hp1 ↦ ?_
  obtain ⟨hf0, hw0⟩ := after_eq run_b0 ▸ b0_ok
  have hso1 := stack_block h.stack hwf0 hw0 hm1
  have hb1 : BodyAt m0 0 m1.data := ⟨Frame.of_prologue Frame.entry hwf0 hm1 hf0 slots_le' slots_cs,
    fun q hq ↦ hso1 q fun hh ↦ hq ⟨_, .head _, hh⟩⟩
  have hfirst1 := frame_store hm1 (o := 16) (by decide) (.reg .rcx) (by decide +kernel)
  have hd1 : reg m1.data .rdi = 1#64 := hm1.regs .rdi (.lit 1) (by decide +kernel)
  have hSbit : F + bitLengthStack ≤ N := by decide
  refine call_then hp1 hbit (hb1.callStack h.stack hSbit) fun s1 hpc1 hsp1 hpost1 ↦ ?_
  have hb2 := call_pure h.stack hb1 hSbit hpost1.2.2 hsp1 hpost1.2.1
  have hpc1' : s1.pc = Host.addrOf (k + b1Offset) := by rwa [Nat.add_assoc, b0_next] at hpc1
  have hlen : reg s1.data .rax = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hpost1.1, hd1]
    decide
  have hfirst2 := frame_call_keep (W := fun _ ↦ False) h.stack hb1 hSbit
    (fun q hq ↦ hpost1.2.1 q fun hh ↦ hq (.inl hh)) (o := 16) (by decide) (by simp) hfirst1
  have hrs2 : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg s1.data r = reg m1.data r := by
    intro r hr
    apply hpost1.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hybx : reg s1.data .rbx = reg m0 .r9 :=
    (hrs2 .rbx (by simp)).trans (hm1.regs .rbx (.reg .r9) (by decide +kernel))
  have hybp : reg s1.data .rbp = reg m0 .r8 :=
    (hrs2 .rbp (by simp)).trans (hm1.regs .rbp (.reg .r8) (by decide +kernel))
  have hy13 : reg s1.data .r13 = reg m0 .rdx :=
    (hrs2 .r13 (by simp)).trans (hm1.regs .r13 (.reg .rdx) (by decide +kernel))
  have hy14 : reg s1.data .r14 = reg m0 .rsi :=
    (hrs2 .r14 (by simp)).trans (hm1.regs .r14 (.reg .rsi) (by decide +kernel))
  have hy15 : reg s1.data .r15 = tA m0 :=
    (hrs2 .r15 (by simp)).trans (hm1.regs .r15 (.reg .rdi) (by decide +kernel))
  have hwf1 := frame_only_wf h.stack hb2.fr.kept (vs := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf1 (fun _ _ ↦ rfl) hpc1'
    (mid_match hb2) fun m2 hm2 hp2 ↦ ?_
  have hw1 := after_eq run_b1 ▸ (show FrameOnly (after b1 midS) from by unfold FrameOnly; decide +kernel)
  have hb3 : BodyAt m0 0 m2.data := hb2.frameBlock h.stack hwf1 hm2 (by decide +kernel) hw1
  have ht2 : reg m2.data .rdi = tA m0 :=
    (hm2.regs .rdi (.reg .r15) (by decide +kernel)).trans hy15
  have hbits : grindBits m2.data = 0 := by
    let b : Sym := .ite (.cmp .ult .W32 (.reg .rax) (.lit 3)) (.lit 0)
      (.bin .sub .W32 (.reg .rax) (.lit 3))
    have hv := hm2.regs .rsi (.un .trunc .W32 b) (by decide +kernel)
    unfold grindBits
    rw [show reg m2.data .rsi = _ from hv]
    simp only [b, Sym.eval, SBool.eval, Env.ofMachine_regs,
      show s1.data.regs.get64 .rax = reg s1.data .rax from rfl, hlen]
    decide
  have hts3 : TStateAt m2.data.dmem (tA m0) a s := by
    refine h.ts.frame hb3.fr.kept (fun _ hq ↦ (context h).stack_not_t hq) (R := Stk m0) fun q hq ↦ ?_
    exact (stack_block h.stack hwf1 hw1 hm2 q hq).trans
      ((hpost1.2.1 q (fun hh ↦ hq (stack_call h.stack hb1 hSbit hh))).trans (hso1 q hq))
  have hSgr : F + grindStack ≤ N := by decide
  have hat3 := hb3.at h
  have hpre : GrindPre a s m2.data := by
    unfold GrindPre
    rw [ht2, hbits]
    refine ⟨(context h).stackOk hat3 hSgr, (context h).rcAt hat3 hSgr, hts3,
      (context h).tstateOk hat3 hSgr, by decide, protectedGot h hb3 hSgr ?_⟩
    intro l hl x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (h.got.1 l hl).2.2.2 _ (by simp [openWrites])
    · exact (h.got.1 l hl).2.2.2 _ (by simp [reads])
    · exact (h.got.1 l hl).2.2.2 _ (by simp [reads, rcRegion])
  refine call_then hp2 (hgr a s) hpre fun s2 hpc2 hsp2 hpost2 ↦ ?_
  obtain ⟨hal, hnext, hmem, hsv⟩ := hpost2
  rw [ht2, hbits, NativeRustcVmX64.Bus.Gkr.grind_zero_run] at hnext
  rw [hbits, NativeRustcVmX64.Bus.Gkr.grind_zero_run] at hal
  rw [ht2] at hmem
  have hmem' : NativeRustcVm.SameOutside m2.data.dmem s2.data.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow m2.data grindStack) grindStack q ∨
        NativeRustcVm.InRange (tA m0) tstateBytes q) := fun q hq ↦ hmem q (fun hh ↦ hq (Or.symm hh))
  have hout : ∀ q, NativeRustcVm.InRange (tA m0) tstateBytes q →
      Out m0 q ∧ ¬ NativeRustcVm.InRange (fbA m0) (F + 8) q :=
    fun q hq ↦ external_out h t_mem hq
  have hb4 := call_external h hb3 hSgr hsv hsp2 hmem' hout
  have hfirst3 := frame_block_keep hwf1 hm2 (by decide +kernel) (o := 16) (by decide)
    (by decide +kernel) hfirst2
  have hfirst4 := frame_call_keep h.stack hb3 hSgr hmem' (o := 16) (by decide)
    (fun j hj hj' hq ↦ by
      have hF : F = 272 := rfl
      have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap h.stack (by decide)
      exact (hout _ hq).2 (inRange_off_self (by omega) (by omega))) hfirst3
  have reg4 (r : Reg64) (hr : calleeSaved r = true)
      (hmr : (after b1 midS).reg r = some (.reg r)) : reg s2.data r = reg s1.data r :=
    (hsv.1 r hr).trans (hm2.regs r (.reg r) (after_eq run_b1 ▸ hmr))
  have hpc2' : s2.pc = Host.addrOf (k + b2Offset) := by rwa [Nat.add_assoc, b1_next] at hpc2
  have hwf2 := frame_only_wf h.stack hb4.fr.kept (vs := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf2 nofun hpc2' (mid_match hb4)
    fun u hu hpu ↦ .done _ ?_
  have hbu := hb4.frameBlock h.stack hwf2 hu (o' := 8) (by decide +kernel) (by decide +kernel)
  have hd : u.data.dmem = s2.data.dmem := hu.dmem_eq hwf2 rfl
  have regU (r : Reg64) (hr : calleeSaved r = true)
      (hmr : (after b1 midS).reg r = some (.reg r)) : reg u.data r = reg s1.data r := by
    have hr' : (after b2 midS).reg r = some (.reg r) := by
      cases r <;> first | contradiction | decide +kernel
    exact (hu.regs r (.reg r) (after_eq run_b2 ▸ hr')).trans (reg4 r hr hmr)
  obtain ⟨_, hn⟩ := NativeRustcVmX64.Arrays.pc_cond hpu
  have hpc3 := hn (by
    change ¬ CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg s2.data .rax) (reg s2.data .rax)) 0#64 = true
    rw [testAl (b := true) hal]
    decide)
  refine ⟨by rwa [Nat.add_assoc, b2_next] at hpc3, hbu, ?_,
    (regU .rbx rfl (by decide +kernel)).trans hybx, (regU .rbp rfl (by decide +kernel)).trans hybp,
    (regU .r13 rfl (by decide +kernel)).trans hy13, (regU .r14 rfl (by decide +kernel)).trans hy14,
    (regU .r15 rfl (by decide +kernel)).trans hy15, ?_⟩
  · rw [hd]; exact hnext () s rfl
  · unfold frameWord; rw [hd]; exact hfirst4

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
