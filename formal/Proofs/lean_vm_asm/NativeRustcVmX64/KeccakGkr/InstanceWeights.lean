module

public import NativeRustcVmX64.KeccakGkr.InstanceWeights.Loop
public import Elf.X64.Got
import NativeRustcVm.Arrays.ReadLemmas

/-! `instance_weights` initializes the powers and weight buffers, computes the sixteen weights,
and copies the result out of the frame. The only writes visible to the caller are the result
and the stack below its return address. -/

namespace NativeRustcVmX64.KeccakGkr.InstanceWeights

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.InstanceWeights
open NativeRustcVm.Transcript (off off_add off_off off_zero toNat_off inRange_off_self
  inRange_off_iff not_inRange_of_apart Mapped.keeps bytesAt_congr)
open NativeRustcVm (Region)

public section

abbrev fb (m : MachineData) := stackBelow m 1024
abbrev out (m : MachineData) := reg m .rdi
abbrev point (m : MachineData) := reg m .rsi
abbrev challenge (m : MachineData) := NativeRustcVm.ewOf m.dmem (point m)
abbrev locals (m : MachineData) := NativeRustcVm.InRange (stackBelow m instanceWeightsStack) instanceWeightsStack

private theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 1024 := by native_decide
private theorem slots_ge : ∀ p ∈ slots, 984 ≤ p.1 := by native_decide

private structure Cfg [Labels] (m : MachineData) : Prop where
  stack : StackOk m instanceWeightsStack
  outOk : Region.Ok m.dmem ⟨out m, 392⟩
  xOk : Region.Ok m.dmem ⟨point m, 24⟩
  embedOk : Region.Ok m.dmem embedRegion
  outStack : NativeRustcVm.Apart (out m) 392 (stackBelow m instanceWeightsStack) (instanceWeightsStack + 8)
  xStack : NativeRustcVm.Apart (point m) 24 (stackBelow m instanceWeightsStack) (instanceWeightsStack + 8)
  embedStack : NativeRustcVm.Apart embedRegion.addr 128 (stackBelow m instanceWeightsStack) (instanceWeightsStack + 8)
  embedding : EmbedAt m
  got : GotAt m instanceWeightsStack [(out m, 392), (point m, 24), (embedRegion.addr, 128)] ["memcpy", "memset"]

private theorem cfg [Labels] {m : MachineData} (h : InstanceWeightsPre m) : Cfg m := by
  obtain ⟨hs, he, ha, hg⟩ := h
  exact ⟨hs, Areas.ok ha (by simp [NativeRustcVm.KeccakGkr.muCap]), Areas.ok ha (by simp [ewsRegion]), Areas.ok ha (by simp),
    Areas.apart_stack ha (w := ⟨out m, 392⟩) (by simp [NativeRustcVm.KeccakGkr.muCap]),
    Apart.symm' (Areas.stack_read ha (r := ⟨point m, 24⟩) (by simp [ewsRegion])),
    Apart.symm' (Areas.stack_read ha (r := embedRegion) (by simp)), he, hg⟩

private structure Ctx (m : MachineData) (o : Nat) (d : MachineData) : Prop where
  frame : Frame m 1024 slots o d
  same : NativeRustcVm.SameOutside m.dmem d.dmem (locals m)

variable [Host] {k : Nat} {m d d' : MachineData} {o : Nat}

omit [Host] in
private theorem frame_le : 1024 ≤ instanceWeightsStack := by unfold instanceWeightsStack; omega

private theorem Cfg.fn (h : Cfg m) : NativeRustcVm.NoWrap (fb m) 1032 := frame_noWrap h.stack frame_le

private theorem Cfg.fmap (h : Cfg m) (hk : Kept m.dmem d.dmem) : NativeRustcVm.Mapped d.dmem (fb m) 1032 :=
  Mapped.keeps (frame_mapped h.stack frame_le) hk

private theorem Cfg.fn_off (h : Cfg m) {a n : Nat} (ha : a + n ≤ 1032) (hn : 0 < n) :
    NativeRustcVm.NoWrap (off (fb m) a) n := by
  have hf : (fb m).toNat + 1032 ≤ 2 ^ 64 := h.fn
  unfold NativeRustcVm.NoWrap
  rw [toNat_off (by omega)]
  omega

private theorem Cfg.in_locals (h : Cfg m) {q : BitVec 64} {a n : Nat} (ha : a + n ≤ 1024)
    (hr : NativeRustcVm.InRange (off (fb m) a) n q) : locals m q := by
  have hn : (fb m).toNat + 1032 ≤ 2 ^ 64 := h.fn
  exact inRange_frame_stack h.stack.2.1 h.stack.1 frame_le (off_in (h.fn.mono (by native_decide)) ha hr)

private theorem Ctx.wf (h : Cfg m) (c : Ctx m o d) {ret : BitVec 64} :
    (frameEnv m d 1024 [] (fun _ ↦ 0) ret).WF :=
  frame_wf ⟨h.fmap c.frame.kept, h.fn⟩ (by simp) (List.pairwise_singleton _ _)

private theorem Cfg.wf_got (h : Cfg m) (hk : Kept m.dmem d.dmem) {l : Label} (hl : l ∈ ["memcpy", "memset"])
    {ret : BitVec 64} : (frameEnv m d 1024 [(gotAddr l, 8)] (fun _ ↦ 0) ret).WF :=
  frame_wf ⟨h.fmap hk, h.fn⟩
    (fun p hp ↦ by rw [List.mem_singleton] at hp; subst p; exact ⟨Mapped.keeps (h.got.mapped hl) hk, (h.got.1 l hl).2.1⟩)
    (List.pairwise_pair.mpr (Apart.symm' (apart_frame (h.got.1 l hl).2.2.1 h.stack.1 frame_le)))

private theorem Cfg.got_byte (h : Cfg m) (hs : NativeRustcVm.SameOutside m.dmem d.dmem (locals m))
    {l : Label} (hl : l ∈ ["memcpy", "memset"]) {i : Nat} (hi : i < 8) :
    d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Labels.label l).toBitVec i) := by
  rw [hs _ (fun hq ↦ not_inRange_of_apart (h.got.1 l hl).2.2.1 (h.got.1 l hl).2.1
    (frame_noWrap h.stack (Nat.le_refl _)) (inRange_off_self hi (by native_decide)) (inRange_mono hq (by omega)))]
  exact h.got.byte hl hi

private theorem Ctx.block (h : Cfg m) (c : Ctx m o d) {env : Env} {S : SState} {o' W : Nat}
    {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (henv : env = frameEnv m d 1024 rest (fun _ ↦ 0) ret) (hwf : env.WF) (hm : Match env S d')
    (hmid : MidOk 1024 o' slots S = true) (hle : W ≤ 1024)
    (hws : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ W) : Ctx m o' d' := by
  subst env
  have hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (fb m) W) :=
    sameOutside_low hwf hm (r := 0) rfl (by omega) hws
  exact ⟨Frame.of_block c.frame hwf hm hmid slots_le, fun q hq ↦
    (hs q (fun hq' ↦ hq (h.in_locals (a := 0) (n := W) (by rwa [Nat.zero_add])
      (by simpa only [off_zero] using hq')))).trans (c.same q hq)⟩

omit [Host] in
private theorem Ctx.sp (c : Ctx m 0 d) : rspOf d = fb m := by rw [c.frame.sp, off_zero]

private theorem Ctx.local_call (h : Cfg m) (c : Ctx m 0 d) {a len n : Nat}
    (hbuf : a + len ≤ 984) (hn : 1024 + n ≤ instanceWeightsStack)
    (hrsp : rspOf d' = rspOf d + 8#64) (hsaved : Saved d d')
    (hsame : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange (off (fb m) a) len q ∨ NativeRustcVm.InRange (stackBelow d n) n q)) : Ctx m 8 d' := by
  have hfn : (fb m).toNat + 1032 ≤ 2 ^ 64 := h.fn
  have hd q (hq : NativeRustcVm.InRange (stackBelow d n) n q) :=
    inRange_callee c.sp h.stack.2.1 h.stack.1 hn hq
  have hex (j : Nat) (hj : 984 ≤ j) (hlt : j < 1032) :
      ¬ (NativeRustcVm.InRange (off (fb m) a) len (off (fb m) j) ∨
        NativeRustcVm.InRange (stackBelow d n) n (off (fb m) j)) := by
    rintro (hb | ht)
    · rw [inRange_off_iff (by omega) (by omega)] at hb; omega
    · exact (hd _ ht).2 (inRange_off_self hlt (by native_decide))
  exact ⟨Frame.call_slots c.frame hsaved hrsp hsame
      (fun p hp i hi ↦ hex _ (by have := slots_ge p hp; omega) (by have := slots_le p hp; omega))
      (fun j hj ↦ hex _ (by omega) (by omega)),
    fun q hq ↦ (hsame q (by
      rintro (hb | ht)
      · exact hq (h.in_locals (by omega) hb)
      · exact hq (hd _ ht).1)).trans (c.same q hq)⟩

private theorem memset_local_pre (h : Cfg m) (c : Ctx m 0 d) {a len : Nat}
    (ha : 8 ≤ a) (hle : a + len ≤ 984) (hp : 0 < len)
    (hdi : reg d .rdi = off (fb m) a) (hdx : reg d .rdx = BitVec.ofNat 64 len) : MemsetPre d := by
  have hfn : (fb m).toNat + 1032 ≤ 2 ^ 64 := h.fn
  have hn : len < 2 ^ 64 := by omega
  unfold MemsetPre
  rw [hdi, hdx, toNat_ofNat_lt hn]
  refine ⟨stackOk_callee h.stack c.frame.kept c.sp (by simpa using frame_le), mapped_off (h.fmap c.frame.kept) (by omega),
    h.fn_off (by omega) hp, Or.inr ?_⟩
  rw [c.sp, toNat_off (by omega)]; omega

private theorem Ctx.loop (h : Cfg m) (c : Ctx m 8 d) (hl : LoopHead d (fb m) (challenge m) 16 d') :
    Ctx m 8 d' := by
  have hf : (fb m).toNat + 1032 ≤ 2 ^ 64 := h.fn
  have hx (j : Nat) (hj : 984 ≤ j) (hlt : j < 1032) :
      ¬ NativeRustcVm.InRange (off (fb m) weightsOff) weightsN (off (fb m) j) := by
    rw [inRange_off_iff (by omega) (by decide : weightsOff + weightsN ≤ 2 ^ 64)]
    change ¬ (24 ≤ j ∧ j < 24 + 384)
    omega
  refine ⟨⟨(hl.stable .rsp (by simp [outerRegs])).trans c.frame.sp, ?_, ?_, kept_trans c.frame.kept hl.kept, ?_⟩,
    fun q hq ↦ (hl.same q (fun hq' ↦ hq (h.in_locals (by native_decide) hq'))).trans (c.same q hq)⟩
  · intro p hp
    refine bytesAt_congr (c.frame.slot p hp) fun i hi ↦ hl.same _ fun hq ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    rw [off_add] at hq
    exact hx _ (by have := slots_ge p hp; omega) (by have := slots_le p hp; omega) hq
  · intro j hj
    rw [hl.same _ (hx _ (by omega) (by omega))]
    exact c.frame.ret j hj
  · intro r hr hn
    have hb : r = .rbp := by
      cases r <;> first | rfl | exact absurd hr (by native_decide) | exact absurd hn (by native_decide)
    subst r
    exact (hl.stable .rbp (by simp [outerRegs])).trans (c.frame.regs .rbp hr hn)

private def bufBytes (s : EW) : List UInt8 :=
  NativeRustcVm.wordBytes 16 ++ (keccakInstanceWeights s).toList.flatMap NativeRustcVm.ewBytes

omit [Host] in
private theorem buf_length (s : EW) : (bufBytes s).length = 392 := by
  rw [bufBytes, List.length_append, NativeRustcVm.length_wordBytes, NativeRustcVm.length_ewsBytes,
    Array.length_toList, iw_size]

/-- `instance_weights` reads a cubic field element and returns the sixteen RMFE weights. -/
theorem instanceWeights_spec (hp : Placed code k)
    (hpow : Spec (Labels.label NativeRustcVmX64.Vm.Powers.entryLabel) PowersPre PowersPost)
    (hcopy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hzero : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.InstanceWeights.entryLabel) InstanceWeightsPre InstanceWeightsPost := by
  intro m hpre
  have h := cfg hpre
  have hfn : (fb m).toNat + 1032 ≤ 2 ^ 64 := h.fn
  have hstack : instanceWeightsStack ≤ (rspOf m).toNat := h.stack.1
  have hprelim : 1024 + powersStack ≤ instanceWeightsStack := le_rfl
  have hpowN : NativeRustcVm.NoWrap (off (fb m) powOff) 576 := h.fn_off (by native_decide) (by native_decide)
  let ret (i : Nat) (b : List Directive) := (Host.addrOf (k + i + b.length)).toBitVec
  let E (d : MachineData) (ls : List (BitVec 64 × Nat)) (r : BitVec 64) :=
    frameEnv m d 1024 ls (fun _ ↦ 0) r
  let h0wf := h.wf_got (d := m) (fun _ hx ↦ hx) (l := "memset") (by simp) (ret := ret b0Offset b0)
  have hm0 : Match (E m [(gotAddr "memset", 8)] (ret b0Offset b0)) proS m := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      change m.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Labels.label "memset").toBitVec i)
      rw [Nat.zero_add]
      exact h.got_byte (l := "memset") (d := m) (fun _ _ ↦ rfl) (by simp) hi
  unfold NativeRustcVmX64.Vm.InstanceWeights.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.InstanceWeights.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 h0wf (fun _ _ ↦ rfl) hm0
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, hw1, hb1, h141, h151, h121, h131, hdi1, _, hdx1⟩ := ok_b0
  have c1 : Ctx m 0 st1.data := ⟨Frame.of_prologue Frame.entry h0wf hm1 hpro slots_le (by native_decide),
    (sameOutside_low h0wf hm1 (r := 0) rfl (by native_decide) hw1).mono fun q hq ↦
      h.in_locals (a := 0) (n := 1024) (by native_decide) (by simpa only [off_zero] using hq)⟩
  have hRdi1 : reg st1.data .rdi = off (fb m) powOff := (hm1.regs _ _ hdi1).trans (eval_ptr0 _)
  have hRdx1 : reg st1.data .rdx = 576#64 := hm1.regs _ _ hdx1
  refine call_then hpc1 hzero (memset_local_pre h c1 (by native_decide) (by native_decide) (by native_decide) hRdi1 hRdx1)
    fun st2 hpc2 rsp2 ⟨_, _, hs2, hsv2⟩ ↦ ?_
  rw [hRdi1, hRdx1] at hs2
  have c2 := c1.local_call h (a := powOff) (len := 576) (n := 0) (by native_decide) (by simpa using frame_le)
    rsp2 hsv2 (fun q hq ↦ hs2 q (fun hx ↦ hq (Or.inl hx)))
  have hRbx2 : reg st2.data .rbx = out m := (hsv2.1 _ rfl).trans (hm1.regs _ _ hb1)
  have hR122 : reg st2.data .r12 = 0#64 := (hsv2.1 _ rfl).trans (hm1.regs _ _ h121)
  have hR132 : reg st2.data .r13 = (Labels.label "memset").toBitVec := (hsv2.1 _ rfl).trans (hm1.regs _ _ h131)
  have hR142 : reg st2.data .r14 = point m := (hsv2.1 _ rfl).trans (hm1.regs _ _ h141)
  have hR152 : reg st2.data .r15 = off (fb m) powOff :=
    (hsv2.1 _ rfl).trans ((hm1.regs _ _ h151).trans (eval_ptr0 _))
  have wf2 := c2.wf h (ret := ret b1Offset b1)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 wf2 (fun _ _ ↦ rfl)
    (hpc2.trans (by change Host.addrOf (k + b0Offset + b0.length) = _; rw [Nat.add_assoc, b0_next]))
    (match_ofMachine ⟨rfl, trivial⟩ ⟨c2.frame.rsp_eval, hR152, trivial⟩ trivial trivial trivial)
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hw3, ha3, hdi3, hsi3, hdx3⟩ := ok_b1
  have c3 := c2.block h rfl wf2 hm3 hmid3 (by native_decide) hw3
  have hRdi3 : reg st3.data .rdi = point m := (hm3.regs _ _ hdi3).trans hR142
  have hRsi3 : reg st3.data .rsi = off (fb m) powOff := (hm3.regs _ _ hsi3).trans (eval_ptr0 _)
  have hRdx3 : reg st3.data .rdx = 24#64 := hm3.regs _ _ hdx3
  have hxS := apart_callee h.xStack c3.sp hstack hprelim
  have hxp : NativeRustcVm.Apart (point m) 24 (off (fb m) powOff) 576 := by
    have hxF := apart_frame h.xStack hstack frame_le
    change (point m).toNat + 24 ≤ (fb m).toNat ∨ (fb m).toNat + 1032 ≤ (point m).toNat at hxF
    unfold NativeRustcVm.Apart
    rw [toNat_off (show (fb m).toNat + 408 < 2 ^ 64 by omega)]
    change (point m).toNat + 24 ≤ (fb m).toNat + 408 ∨ (fb m).toNat + 408 + 576 ≤ (point m).toNat
    omega
  have hP3 : PowersPre st3.data := by
    unfold PowersPre SliceOk EWResultOk EWResultApart Readable OffStack
    rw [hRdi3, hRsi3, hRdx3, show 24 * (24#64).toNat = 576 from rfl]
    refine ⟨stackOk_callee h.stack c3.frame.kept c3.sp hprelim,
      ⟨⟨mapped_off (h.fmap c3.frame.kept) (by native_decide), hpowN⟩, Or.inr ?_⟩,
      ⟨⟨Mapped.keeps h.xOk.1 c3.frame.kept, h.xOk.2⟩, hxS⟩, hxp⟩
    rw [stackBelow_callee c3.sp hstack]
    change (stackBelow m instanceWeightsStack).toNat + (powersStack + 8) ≤ (off (fb m) powOff).toNat
    rw [stackBelow_toNat hstack, toNat_off (show (fb m).toNat + 408 < 2 ^ 64 by omega),
      stackBelow_toNat (by omega)]
    unfold instanceWeightsStack at hstack ⊢
    omega
  have hval3 : NativeRustcVm.ewOf st3.data.dmem (point m) = challenge m := by
    apply NativeRustcVm.ewOf_congr
    intro i hi
    exact c3.same _ fun hq ↦ not_inRange_of_apart h.xStack h.xOk.2
      (frame_noWrap h.stack (Nat.le_refl _)) (inRange_off_self hi (by native_decide)) (inRange_mono hq (by omega))
  refine call_then hpc3 hpow hP3 fun st4 hpc4 rsp4 ⟨hp4, hs4, hsv4⟩ ↦ ?_
  rw [hRdi3, hRsi3, hRdx3, hval3] at hp4
  rw [hRsi3, hRdx3] at hs4
  have c4 := c3.local_call h (a := powOff) (len := 576) (n := powersStack) (by native_decide) hprelim rsp4 hsv4 hs4
  have hRbx4 : reg st4.data .rbx = out m := (hsv4.1 _ rfl).trans ((atoms_eq hm3 ha3 (by simp)).trans hRbx2)
  have hR124 : reg st4.data .r12 = 0#64 := (hsv4.1 _ rfl).trans ((atoms_eq hm3 ha3 (by simp)).trans hR122)
  have hR134 : reg st4.data .r13 = (Labels.label "memset").toBitVec :=
    (hsv4.1 _ rfl).trans ((atoms_eq hm3 ha3 (by simp)).trans hR132)
  have wf4 := c4.wf h (ret := ret b2Offset b2)
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 wf4 (fun _ _ ↦ rfl)
    (hpc4.trans (by rw [Nat.add_assoc, b1_next]))
    (match_ofMachine ⟨rfl, trivial⟩ ⟨c4.frame.rsp_eval, hR134, trivial⟩ trivial trivial trivial)
    fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hmid5, hw5, ha5, h145, hdi5, _, hdx5, hlen5⟩ := ok_b2
  have c5 := c4.block h rfl wf4 hm5 hmid5 (by native_decide) hw5
  have hs5 : NativeRustcVm.SameOutside st4.data.dmem st5.data.dmem (NativeRustcVm.InRange (fb m) 24) :=
    sameOutside_low wf4 hm5 (r := 0) rfl (by native_decide) hw5
  have hlen5' : NativeRustcVm.WordAt st5.data.dmem (off (fb m) bufOff) 16 :=
    wordAt_write hm5 (r := 0) (v := .lit 16) rfl (by native_decide) hlen5
  have hRdi5 : reg st5.data .rdi = off (fb m) weightsOff := (hm5.regs _ _ hdi5).trans (eval_ptr0 _)
  have hRdx5 : reg st5.data .rdx = 384#64 := hm5.regs _ _ hdx5
  refine call_then hpc5 hzero (memset_local_pre h c5 (by native_decide) (by native_decide) (by native_decide) hRdi5 hRdx5)
    fun st6 hpc6 rsp6 ⟨_, _, hs6, hsv6⟩ ↦ ?_
  rw [hRdi5, hRdx5] at hs6
  have c6 := c5.local_call h (a := weightsOff) (len := 384) (n := 0) (by native_decide) (by simpa using frame_le)
    rsp6 hsv6 (fun q hq ↦ hs6 q (fun hx ↦ hq (Or.inl hx)))
  have hRbx6 : reg st6.data .rbx = out m := (hsv6.1 _ rfl).trans ((atoms_eq hm5 ha5 (by simp)).trans hRbx4)
  have hR126 : reg st6.data .r12 = 0#64 := (hsv6.1 _ rfl).trans ((atoms_eq hm5 ha5 (by simp)).trans hR124)
  have hR146 : reg st6.data .r14 = off (fb m) weightsOff :=
    (hsv6.1 _ rfl).trans ((hm5.regs _ _ h145).trans (eval_ptr0 _))
  have hlen6 : NativeRustcVm.WordAt st6.data.dmem (off (fb m) bufOff) 16 := by
    refine bytesAt_congr hlen5' fun i hi ↦ hs6 _ fun hq ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    change NativeRustcVm.InRange (off (fb m) 24) 384 (off (fb m) bufOff + BitVec.ofNat 64 i) at hq
    rw [off_add, inRange_off_iff (by change 16 + i < 2 ^ 64; omega) (by native_decide)] at hq
    change 24 ≤ 16 + i ∧ 16 + i < 24 + 384 at hq
    omega
  have hpow6 : NativeRustcVm.EWsAt st6.data.dmem (off (fb m) powOff) (powers (challenge m) 24).toList := by
    refine bytesAt_congr hp4 fun i hi ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, powers_size] at hi
    have hq6 : ¬ NativeRustcVm.InRange (off (fb m) 24) 384 (off (fb m) (408 + i)) := by
      rw [inRange_off_iff (by omega) (by native_decide)]; omega
    have hq5 : ¬ NativeRustcVm.InRange (fb m) 24 (off (fb m) (408 + i)) := by
      intro hq
      have hh : NativeRustcVm.InRange (off (fb m) 0) 24 (off (fb m) (408 + i)) := by rwa [off_zero]
      rw [inRange_off_iff (by omega) (by native_decide)] at hh; omega
    rw [off_add, hs6 _ hq6, hs5 _ hq5]
  have wf6 := c6.wf h (ret := 0)
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 wf6 nofun
    (hpc6.trans (by rw [Nat.add_assoc, b2_next]))
    (match_ofMachine ⟨rfl, trivial⟩ ⟨c6.frame.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st7 hm7 hpc7 ↦ ?_
  obtain ⟨hmid7, hmem7, ha7, hax7, hcx7⟩ := ok_b3
  have c7 := c6.block h rfl wf6 hm7 hmid7 (W := 0) (by native_decide) (by simp [hmem7])
  have hd7 := hm7.dmem_eq wf6 hmem7
  have heF := apart_frame h.embedStack hstack frame_le
  have heAt : EmbedAt st7.data := by
    refine bytesAt_congr h.embedding fun i hi ↦ c7.same _ fun hq ↦ ?_
    rw [NativeRustcVm.length_wordsBytes, Array.length_toList, show rmfeEmbedW.size = 16 by
      simp [rmfeEmbedW, NativeVm.Equiv.rmfeEmbed_length]] at hi
    exact not_inRange_of_apart h.embedStack h.embedOk.2 (frame_noWrap h.stack (Nat.le_refl _))
      (inRange_off_self hi (by native_decide)) (inRange_mono hq (by omega))
  have inp : LoopInput st7.data (fb m) (challenge m) := ⟨h.fmap c7.frame.kept, h.fn,
    Mapped.keeps h.embedOk.1 c7.frame.kept, h.embedOk.2, Apart.symm' heF, heAt, hd7.symm ▸ hpow6,
    (hm7.regs _ _ hax7).trans (eval_ptr0 _), hm7.regs _ _ hcx7,
    (atoms_eq hm7 ha7 (by simp)).trans hR146⟩
  have hz7 : reg st7.data .r12 = 0#64 := (atoms_eq hm7 ha7 (by simp)).trans hR126
  refine (items_loop hp inp rfl (hpc7.trans (label_of_infix hp b6_in_code rfl)) hz7).bind fun st8 ⟨hpc8, hl8⟩ ↦ ?_
  have c8 := c7.loop h hl8
  have hb8 : reg st8.data .rbx = out m := (hl8.stable .rbx (by simp [outerRegs])).trans
    ((atoms_eq hm7 ha7 (by simp)).trans hRbx6)
  have hlen8 : NativeRustcVm.WordAt st8.data.dmem (off (fb m) bufOff) 16 := by
    refine bytesAt_congr (hd7.symm ▸ hlen6) fun i hi ↦ hl8.same _ fun hq ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    rw [off_add, inRange_off_iff (by change 16 + i < 2 ^ 64; omega) (by native_decide)] at hq
    change 24 ≤ 16 + i ∧ 16 + i < 24 + 384 at hq
    omega
  have hbuf8 : NativeRustcVm.BytesAt st8.data.dmem (off (fb m) bufOff) (bufBytes (challenge m)) := by
    rw [bufBytes, NativeRustcVm.bytesAt_append_iff, NativeRustcVm.length_wordBytes, off_add]
    refine ⟨hlen8, ElemsAt.ewsAt ?_⟩
    rw [Array.length_toList, iw_size]
    intro i hi
    simpa only [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?] using hl8.rows i hi
  have wf8 := h.wf_got c8.frame.kept (l := "memcpy") (by simp) (ret := ret b12Offset b12)
  have hm8 : Match (E st8.data [(gotAddr "memcpy", 8)] (ret b12Offset b12)) tailS st8.data := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨c8.frame.rsp_eval, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      change st8.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Labels.label "memcpy").toBitVec i)
      rw [Nat.zero_add]
      exact h.got_byte (l := "memcpy") c8.same (by simp) hi
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) exit_b12 wf8 (fun _ _ ↦ rfl) hpc8 hm8
    fun st9 hm9 hpc9 ↦ ?_
  obtain ⟨hm9', hws9, hdi9, hsi9, hdx9⟩ := ok_b12
  have c9 := c8.block h rfl wf8 hm9 hm9' (by native_decide) hws9
  have hRdi9 : reg st9.data .rdi = out m := (hm9.regs _ _ hdi9).trans hb8
  have hRsi9 : reg st9.data .rsi = off (fb m) bufOff := (hm9.regs _ _ hsi9).trans (eval_ptr0 _)
  have hRdx9 : reg st9.data .rdx = 392#64 := hm9.regs _ _ hdx9
  have hoF := apart_frame h.outStack hstack frame_le
  have hoF' : (out m).toNat + 392 ≤ (fb m).toNat ∨ (fb m).toNat + 1032 ≤ (out m).toNat := hoF
  have hC9 : MemcpyPre st9.data := by
    unfold MemcpyPre
    rw [hRdi9, hRsi9, hRdx9]
    refine ⟨stackOk_callee h.stack c9.frame.kept c9.sp (by simpa using frame_le),
      Mapped.keeps h.outOk.1 c9.frame.kept, mapped_off (h.fmap c9.frame.kept) (by native_decide), h.outOk.2,
      h.fn_off (by native_decide) (by native_decide), ?_, ?_⟩
    · change (out m).toNat + 392 ≤ (off (fb m) bufOff).toNat ∨
        (off (fb m) bufOff).toNat + 392 ≤ (out m).toNat
      rw [toNat_off (show (fb m).toNat + 16 < 2 ^ 64 by omega)]
      omega
    · rw [c9.sp]
      change (out m).toNat + 392 ≤ (fb m).toNat ∨ (fb m).toNat + 8 ≤ (out m).toNat
      omega
  have hso9 : NativeRustcVm.SameOutside st8.data.dmem st9.data.dmem (NativeRustcVm.InRange (fb m) 8) :=
    sameOutside_low wf8 hm9 (r := 0) rfl (by native_decide) hws9
  have hbuf9 : NativeRustcVm.BytesAt st9.data.dmem (off (fb m) bufOff) (bufBytes (challenge m)) := by
    refine bytesAt_congr hbuf8 fun i hi ↦ hso9 _ fun hq ↦ ?_
    rw [buf_length] at hi
    rw [off_add] at hq
    have hh : NativeRustcVm.InRange (off (fb m) 0) 8 (off (fb m) (16 + i)) := by rwa [off_zero]
    rw [inRange_off_iff (by omega) (by native_decide)] at hh
    omega
  refine call_then hpc9 hcopy hC9 fun st10 hpc10 rsp10 ⟨_, hcopied, hs10, hsv10⟩ ↦ ?_
  rw [hRdi9, hRsi9, hRdx9, show (392#64).toNat = 392 from rfl, ← buf_length, bytesOf_eq hbuf9] at hcopied
  rw [hRdi9, hRdx9] at hs10
  have hf10 := Frame.call c9.frame hsv10 rsp10 hs10
    (fun q hq hq' ↦ not_inRange_of_apart hoF h.outOk.2 h.fn hq hq') h.fn slots_le
  have wf10 := frame_wf (m0 := m) (d := st10.data) (F := 1024) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨h.fmap hf10.kept, h.fn⟩ (by simp) (List.pairwise_singleton _ _)
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) exit_b13 wf10 nofun
    (hpc10.trans (by rw [Nat.add_assoc, b12_next]))
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf10.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st11 hm11 hpc11 ↦ ?_
  obtain ⟨hepi, hmem11⟩ := ok_b13
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf10 wf10 hm11 hepi
  have hd11 : st11.data.dmem = st10.data.dmem := hm11.dmem_eq wf10 hmem11
  simp only [PcOk] at hpc11
  refine .done _ ⟨hpc11.trans (hf10.load_ret h.stack frame_le), hrsp, ?_, ?_, hsv⟩
  · change NativeRustcVm.BytesAt st10.data.dmem (out m) (bufBytes (challenge m)) at hcopied
    rw [bufBytes, NativeRustcVm.bytesAt_append_iff, NativeRustcVm.length_wordBytes] at hcopied
    refine ⟨by rw [Array.length_toList, iw_size]; native_decide, ?_, ?_⟩
    · rw [hd11, Array.length_toList, iw_size]; exact hcopied.1
    · rw [hd11]; exact hcopied.2
  · intro q hq
    rw [hd11, hs10 q (fun hh ↦ hq ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hh⟩),
      c9.same q (fun hh ↦ hq ⟨_, List.mem_cons_self, hh⟩)]

end

end NativeRustcVmX64.KeccakGkr.InstanceWeights
