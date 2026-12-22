module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Head
public import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimExec
public import NativeRustcVmX64.Bus.BusLayout.Model
public import NativeRustcVmX64.Bus.GkrModel
public import NativeRustcVm.Arrays.EqKernel

/-! # Challenges and the GKR walk in `verify_bus_balance`

The weights are sampled directly, without a bus-specific grind. The GKR call returns an
`Option<EW>`; its `Some` tag and the three limbs of its count root determine whether the
scalar-reading phase is entered.
-/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

private theorem depth_fits (h : VerifyBusBalancePre a s0 L m0) : (pushL L).depth ≤ busPointCap := by
  obtain ⟨rows, -, -, -, hr⟩ := (pre_lay h).rows
  have hside := sideOf_eq hr 0
  change ((sideBlocks 0).map (blockW L.tableLogHeights rows)).toArray = L.push at hside
  change (busLayout (fwRows L) L.push).depth ≤ busPointCap
  rw [← hside, NativeRustcVmX64.Bus.BusLayout.busLayout_depth]
  let sizes := NativeRustcVmX64.Bus.BusLayout.szs (fwRows L) L.tableLogHeights (sideBlocks 0)
  change (stackOffsets sizes.toArray).2 ≤ busPointCap
  have hall : ∀ s ∈ sizes, s ≤ 30 := NativeRustcVmX64.Bus.BusLayout.szs_le (by
    intro s hs
    simp [fwRows] at hs
    rcases hs with rfl | rfl | rfl
    · native_decide
    · exact (pre_lay h).log_memory_le
    · exact (pre_lay h).log_bytecode_le) (pre_lay h).heights_le
  have hlen : sizes.length = 59 := by
    rw [NativeRustcVmX64.Bus.BusLayout.length_szs, side0_len]
    rfl
  rw [(NativeVm.Math.Layout.stackOffsets_spec _).1, NativeRustcVmX64.Bus.BusLayout.sum_range_pow]
  have hs := NativeRustcVmX64.Bus.BusLayout.sum_pow_le hall
  rw [hlen] at hs
  exact NativeVm.Math.Layout.bitLength_le (by change _ < 2 ^ 63; omega)

private def layoutIv : List (Nat × Nat) := [(96, 120), (4136, 7040)]
private def slotIv : List (Nat × Nat) := [(1920, 2016)]
private def weightIv : List (Nat × Nat) := [(3752, 4136)]
private def betaIv : List (Nat × Nat) := [(2064, 2088)]

omit [Host] in
private theorem live_cs : ∀ r ∈ [.rbp, .r14, .r15], r ∈ cs := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [cs]

private theorem not_transcript (h : VerifyBusBalancePre a s0 L m0) {ivs : List (Nat × Nat)}
    (hlt : ivs.all (fun p ↦ decide (p.2 ≤ 7040)) = true) (j : Nat) (hj : InIv ivs j) :
    ¬ NativeRustcVm.InRange (reg m0 .rdi) tstateBytes (loc m0 j) := by
  have := inIv_lt hlt hj
  intro ht
  exact not_loc (pre_stack h) (pre_tok h).1 (pre_ts h).footprint.1.2
    (j := j) (l := 1) (by omega) ht (loc_inR (pre_stack h) (by omega) (by omega) (by omega))

private theorem loc_subrange (h : VerifyBusBalancePre a s0 L m0) {lo j n len : Nat}
    (hlo : lo ≤ j) (hhi : j + n ≤ lo + len) (hl : lo + len ≤ 7088) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (loc m0 j) n q) : NativeRustcVm.InRange (loc m0 lo) len q := by
  have he : loc m0 j = off (loc m0 lo) (j - lo) := by rw [off_off, Nat.add_sub_of_le hlo]
  rw [he] at hq
  apply NativeRustcVm.InRange.of_sub hq _ (by omega)
  unfold NativeRustcVm.NoWrap
  rw [loc_toNat (pre_stack h) (by omega)]
  have := rsp_top (pre_stack h)
  omega

private theorem next_addr {i n j : Nat} (h : i + n = j) :
    Host.addrOf (k + i + n) = Host.addrOf (k + j) := by rw [Nat.add_assoc, h]

omit [Host] in
private theorem saved_regs {d d' : MachineData}
    (h : ∀ r, calleeSaved r = true → reg d' r = reg d r) :
    ∀ r ∈ cs, reg d' r = reg d r := fun r hr ↦ h r (cs_saved r hr).1

private theorem tag_none {d : MachineData} (hw : NativeRustcVm.WordAt d.dmem (loc m0 408) 0) :
    (tag8 408).eval (frameEnv m0 d 7088 [] (fun _ ↦ 0) 0) = true := by
  show CmpOp.apply .eq .W8 ((frameEnv m0 d 7088 [] (fun _ ↦ 0) 0).load 0 408 1) _ = true
  rw [load1_of_tag (w := 0) (.inl rfl) hw]
  rfl

private theorem limb_zero {d : MachineData} {o : Nat} {x : UInt64}
    (h : NativeRustcVm.WordAt d.dmem (loc m0 o) x) :
    (wordZ o).eval (frameEnv m0 d 7088 [] (fun _ ↦ 0) 0) = (x == 0) := by
  show CmpOp.apply .eq .W64 ((frameEnv m0 d 7088 [] (fun _ ↦ 0) 0).load 0 o 8) _ = _
  rw [load_loc h]
  apply Bool.eq_iff_iff.mpr
  simp only [CmpOp.apply, low_W64, Sym.eval, beq_iff_eq]
  change x.toBitVec = (0 : UInt64).toBitVec ↔ x = 0
  exact UInt64.toBitVec_inj

/-- `testb $1, %al` after `eq_kernel`'s success. -/
private theorem al1Z_one {d : MachineData} (hax : reg d .rax = 1#64) :
    al1Z.eval (frameEnv m0 d 7088 [] (fun _ ↦ 0) 0) = false := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg d .rax) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = false
  rw [hax]
  rfl

private theorem root_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0) {d : MachineData}
    (fr : St m0 88 d) {cr : EW}
    (hc : NativeRustcVm.EWAt d.dmem (loc m0 416) cr)
    (onZero : cr = 0 → (verifyBusBalance L).run s0 = none)
    (cont : ∀ d', St m0 88 d' → d'.dmem = d.dmem → (∀ r ∈ cs, reg d' r = reg d r) → cr ≠ 0 →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d', Host.addrOf (k + b20Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b17Offset)⟩ := by
  have hl8 : Labels.label label_8 = Host.addrOf (k + b20Offset) :=
    hp.label (label_of_infix b20_in_code rfl)
  refine branch_spec h (infix_of b17_in_code (by simp [b17]) hp) exit_b17 ok_b17 fr
    fun d1 fr1 hd1 hr1 ↦ ?_
  rw [show (SBool.not (wordZ 416)).eval _ = !(cr.c0 == 0) from congrArg (! ·) (limb_zero hc.limb0)]
  by_cases h0 : cr.c0 = 0
  · simp only [h0, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [next_addr b17_next]
    refine branch_spec h (infix_of b18_in_code (by simp [b18]) hp) exit_b18 ok_b18 fr1
      fun d2 fr2 hd2 hr2 ↦ ?_
    have w1 : NativeRustcVm.WordAt d1.dmem (loc m0 424) cr.c1 := by
      rw [hd1]; simpa only [off_add] using hc.limb1
    rw [show (SBool.not (wordZ 424)).eval _ = !(cr.c1 == 0) from congrArg (! ·) (limb_zero w1)]
    by_cases h1 : cr.c1 = 0
    · simp only [h1, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [next_addr b18_next]
      refine test_spec hp h (infix_of b19_in_code (by simp [b19]) hp) rfl exit_b19 ok_b19 fr2
        (fun hc' ↦ ?_) fun d3 fr3 hd3 hr3 hc' ↦ ?_
      · have w2 : NativeRustcVm.WordAt d2.dmem (loc m0 432) cr.c2 := by
          rw [hd2, hd1]; simpa only [off_add] using hc.limb2
        rw [limb_zero w2, beq_iff_eq] at hc'
        apply onZero
        obtain ⟨x, y, z⟩ := cr
        change x = 0 at h0
        change y = 0 at h1
        change z = 0 at hc'
        rw [h0, h1, hc']
        rfl
      · rw [next_addr b19_next]
        refine cont d3 fr3 (hd3.trans (hd2.trans hd1)) (fun r hr ↦
          have hnsp := (cs_saved r hr).2
          (hr3 r hnsp).trans ((hr2 r hnsp).trans (hr1 r hnsp))) ?_
        intro hz
        have w2 : NativeRustcVm.WordAt d2.dmem (loc m0 432) cr.c2 := by
          rw [hd2, hd1]; simpa only [off_add] using hc.limb2
        rw [limb_zero w2, hz] at hc'
        cases hc'
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.not_false, ↓reduceIte, hl8]
      exact cont d2 fr2 (hd2.trans hd1) (fun r hr ↦
        have hnsp := (cs_saved r hr).2
        (hr2 r hnsp).trans (hr1 r hnsp))
        (fun hz ↦ h1 (by rw [hz]; rfl))
  · simp only [beq_eq_false_iff_ne.mpr h0, Bool.not_false, ↓reduceIte, hl8]
    exact cont d1 fr1 hd1 (fun r hr ↦ hr1 r (cs_saved r hr).2) (fun hz ↦ h0 (by rw [hz]; rfl))

private theorem m0_stack_mapped (h : VerifyBusBalancePre a s0 L m0) {p : BitVec 64}
    (hp : NativeRustcVm.InRange (stackBelow m0 NN) NN p) : (m0.dmem.get? p).isSome := by
  have hm := (pre_stack h).2.2
  have hlt : (p - stackBelow m0 NN).toNat < NN + 8 := by
    unfold NativeRustcVm.InRange at hp
    omega
  have e : stackBelow m0 NN + BitVec.ofNat 64 (p - stackBelow m0 NN).toNat = p := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have := hm _ hlt
  rwa [show rspOf m0 - BitVec.ofNat 64 NN = stackBelow m0 NN from rfl, e] at this

/-- A call that changes only its stack and `X` in the stack keeps the mapped bytes. -/
private theorem kept_call (h : VerifyBusBalancePre a s0 L m0) {c Nc : Nat} {st m2 : MachineData}
    (hsp : rspOf st = loc m0 c) (hc : c ≤ 7088) (hle : 7088 - c + Nc ≤ NN) {o : Nat}
    (fr2 : St m0 o m2) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → NativeRustcVm.InRange (stackBelow m0 NN) NN q)
    (hs : NativeRustcVm.SameOutside st.dmem m2.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow st Nc) Nc q ∨ X q)) :
    Kept st.dmem m2.dmem := by
  intro p hp
  by_cases hR : NativeRustcVm.InRange (stackBelow st Nc) Nc p ∨ X p
  · exact fr2.frame.kept p (m0_stack_mapped h
      (hR.elim (callee_stack (pre_stack h) hsp hc hle) (hX p)))
  · rw [hs p hR]
    exact hp

omit [Host] in
private theorem sub3 {l : List Reg64} (hl : Reg64.rbp ∈ l ∧ Reg64.r14 ∈ l ∧ Reg64.r15 ∈ l) :
    ∀ r ∈ [Reg64.rbp, .r14, .r15], r ∈ l := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hl.1
  · exact hl.2.1
  · exact hl.2.2

public section

/-- **Challenge sampling and GKR** (`b9`–`b19`) before the scalar reads at `b20`: the slot
point's four coordinates, its kernel as the weights, `beta`, then the GKR walk. -/
theorem challenges_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hmc : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hms : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hek : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hsc : ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hgkr : ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.VerifyGkrGrandProducts.entryLabel) (VerifyGkrPre a s) (VerifyGkrPost a s))
    (cont : ∀ w sp pt tv beta s d, AtScal a s0 L m0 w sp pt tv beta s d →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b20Offset)⟩)
    {d : MachineData} (A : AtChallenges a s0 L m0 d) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b9Offset)⟩ := by
  have hS := pre_stack h
  have hdep := depth_fits h
  have wp := vbb_run L s0
  let ret (i : Nat) (b : List Directive) := (Host.addrOf (k + i + b.length)).toBitVec
  let U (q : BitVec 64) := NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q
  have termKeep : ∀ (ivs : List (Nat × Nat)), ivs.all (fun p ↦ decide (p.2 ≤ 7040)) = true →
      ∀ j, InIv ivs j → ¬ U (loc m0 j) := fun _ hi j hj ↦ not_transcript h hi j hj
  have kt : ∀ {d₁ d₂ : MachineData} {S : SState} {l o hi},
      ∀ {e : Env}, e = frameEnv m0 d₁ 7088 l (fun _ ↦ 0) o → e.WF → Match e S d₂ →
        W0 80 hi S → hi ≤ 7088 → ∀ {s}, TStateAt d₁.dmem (reg m0 .rdi) a s →
          TStateAt d₂.dmem (reg m0 .rdi) a s := by
    intro d₁ d₂ S l o hi e he hwf hm hw hhi s ht
    subst e
    exact ts_keep h (hm.kept hwf) (blk_same hS hwf hm hw hhi)
      (fun q hq ↦ .inl (frame_stack hS hq)) ht
  -- `b9`: the slot point zeroed; `sample_challenges` fills its four coordinates.
  have wf1 := wf0 h A.fr.frame.kept (vars := fun _ ↦ 0) (ret := ret b9Offset b9)
  refine exec_then (infix_of b9_in_code (by simp [b9]) hp) exit_b9 wf1 (fun _ _ ↦ rfl)
    (match_fS A.fr) fun st1 hm1 pc1 ↦ ?_
  obtain ⟨mid1, hw1, -, di1, si1, dx1, r121, regs1⟩ := ok_b9
  have F1 : St m0 80 st1.data := A.fr.blk hS wf1 hm1 mid1 (fun _ hq ↦ wr0 hS hw1 (by omega) hq)
  have K1 : KeepIv layoutIv m0 d.dmem st1.data.dmem :=
    keepIv_block' wf1 hm1 (writesIn_of_mid mid1) (by native_decide) keep_b9
  have T1 := kt rfl wf1 hm1 hw1 (by omega) A.ts
  have D1 : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ di1).trans A.x13
  have S1 : reg st1.data .rsi = loc m0 1920 := (hm1.regs .rsi _ si1).trans (eval_ptr0 1920)
  have N1 : (reg st1.data .rdx).toNat = 4 := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ dx1]; rfl
  have P1 : reg st1.data .r12 = loc m0 1920 := (hm1.regs .r12 _ r121).trans (eval_ptr0 1920)
  simp only [PcOk] at pc1
  refine callF h (c := 80) (Nc := sampleChallengesStack) (lo := 1920) (len := 96)
    (X := fun q ↦ NativeRustcVm.InRange (loc m0 1920) 96 q ∨ U q) (by omega) le_samp (by omega)
    (fun _ hq ↦ hq.elim .inr (fun ht ↦ .inl (.inl ht))) (hsc s0) F1 pc1 ?_
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq' ↦ by
      rw [D1, S1, N1] at hq'; exact hq'.elim (fun h' ↦ .inr (.inl h'))
        (fun h' ↦ h'.elim (fun ht ↦ .inr (.inr ht)) .inl), hq.2.2⟩)
    fun m2 F2 Q2 H2 C2 ↦ ?_
  · unfold SampleChallengesPre
    rw [D1, S1, N1]
    refine ⟨cal_stack h F1 (by omega) le_samp, cal_rc h F1 (by omega) le_samp, T1,
      cal_tok h F1 (by omega) le_samp, cal_local h F1 (by omega) le_samp (by omega) (by omega),
      cal_got h F1 (by omega) le_samp (by native_decide) ?_⟩
    intro l hl b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
    · exact got_apart_frame (pre_got h) hS hl N_ge (by omega)
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
  obtain ⟨⟨sp, s1, Hrun, Hsp2, T2⟩, -, -⟩ := Q2
  rw [D1] at T2
  rw [S1] at Hsp2
  rw [N1] at Hrun
  have spn : sp.size = 4 := NativeRustcVmX64.Bus.Gkr.sampleChallenges_size Hrun
  rw [show LeanVM.Protocol.Verifier.busBits = 4 from rfl, Hrun, Option.bind_some] at wp
  rw [show sampleChallenge.run s1 = some (s1.sponge.squeeze.1,
    {s1 with sponge := s1.sponge.squeeze.2}) from rfl, Option.bind_some] at wp
  have K2 : KeepIv layoutIv m0 d.dmem m2.dmem := K1.trans
    (keepIv_call hS F1.frame.sp (by omega) le_samp H2 (by native_decide) (by native_decide) fun j hj hq ↦
      hq.elim (notLocalIv h (by omega) (by native_decide) (by native_decide) j hj) (termKeep _ (by native_decide) j hj))
  have R2 : ∀ r ∈ [.rbp, .r14, .r15], reg m2 r = reg d r := fun r hr ↦
    (C2 r (cs_saved r (live_cs r hr)).1).trans (regs1.reg hm1 (sub3 (by simp) r hr))
  have X2 : reg m2 .r13 = reg m0 .rdi := (C2 .r13 rfl).trans ((regs1.reg hm1 (by simp)).trans A.x13)
  have P2 : reg m2 .r12 = loc m0 1920 := (C2 .r12 rfl).trans P1
  rw [next_addr b9_next]
  -- `b10`: the weights' buffer zeroed.
  have wf3 := wf_got h "memset" (by simp) F2.frame.kept (vars := fun _ ↦ 0) (ret := ret b10Offset b10)
  refine exec_then (infix_of b10_in_code (by simp [b10]) hp) exit_b10 wf3 (fun _ _ ↦ rfl)
    (match_got h "memset" (by simp) F2) fun st3 hm3 pc3 ↦ ?_
  obtain ⟨mid3, hw3, di3, -, dx3, r133, bx3, regs3⟩ := ok_b10
  have F3 : St m0 80 st3.data := F2.blk hS wf3 hm3 mid3 (fun _ hq ↦ wr0 hS hw3 (by omega) hq)
  have K3 := K2.trans (keepIv_block wf3 hm3 (writesIn_of_mid mid3) hw3.reg0 (by native_decide) (by native_decide))
  have SL3 : KeepIv slotIv m0 m2.dmem st3.data.dmem :=
    keepIv_block wf3 hm3 (writesIn_of_mid mid3) hw3.reg0 (by native_decide) (by native_decide)
  have T3 := kt rfl wf3 hm3 hw3 (by omega) T2
  have D3 : reg st3.data .rdi = loc m0 3752 := (hm3.regs .rdi _ di3).trans (eval_ptr0 3752)
  have N3 : (reg st3.data .rdx).toNat = 384 := by
    rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ dx3]; rfl
  have P3 : reg st3.data .r13 = loc m0 3752 := (hm3.regs .r13 _ r133).trans (eval_ptr0 3752)
  have B3 : reg st3.data .rbx = reg m0 .rdi := (hm3.regs .rbx _ bx3).trans X2
  have Q3 : reg st3.data .r12 = loc m0 1920 := (regs3.reg hm3 (by simp)).trans P2
  have R3 : ∀ r ∈ [.rbp, .r14, .r15], reg st3.data r = reg d r := fun r hr ↦
    (regs3.reg hm3 (sub3 (by simp) r hr)).trans (R2 r hr)
  simp only [PcOk] at pc3
  refine callF h (c := 80) (Nc := 0) (lo := 3752) (len := 384)
    (X := NativeRustcVm.InRange (loc m0 3752) 384) (by omega) le_mem (by omega)
    (fun _ hq ↦ .inr hq) hms F3 pc3 ?_ (fun _ hq ↦ ⟨?_, hq.2.2.2⟩)
    fun m4 F4 Q4 H4 C4 ↦ ?_
  · unfold MemsetPre
    rw [D3, N3, F3.frame.sp]
    have hh := cal_local h F3 (by omega) le_mem (j := 3752) (n := 384) (by omega) (by omega)
    exact ⟨cal_stack h F3 (by omega) le_mem, hh.1, hh.2.1, loc_apart hS (by omega) (by omega) (by omega)⟩
  · exact NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by rw [D3, N3] at hq'; exact .inr hq'
  have K4 := K3.trans (keepIv_call hS F3.frame.sp (by omega) le_mem H4 (by native_decide) (by native_decide)
    (notLocalIv h (by omega) (by native_decide) (by native_decide)))
  have SL4 := SL3.trans (keepIv_call hS F3.frame.sp (by omega) le_mem H4 (by native_decide) (by native_decide)
    (notLocalIv h (by omega) (by native_decide) (by native_decide)))
  have T4 := call_keep_ts h F3 le_mem (by omega) Q4.2.2.2.2 H4 T3
  rw [next_addr b10_next]
  -- `b11`: `eq_kernel` of the slot point into the weights.
  have wf5 := wf0 h F4.frame.kept (vars := fun _ ↦ 0) (ret := ret b11Offset b11)
  refine exec_then (infix_of b11_in_code (by simp [b11]) hp) exit_b11 wf5 (fun _ _ ↦ rfl)
    (match_fS F4) fun st5 hm5 pc5 ↦ ?_
  obtain ⟨mid5, hw5, di5, si5, dx5, cx5, regs5⟩ := ok_b11
  have F5 : St m0 80 st5.data := F4.blk hS wf5 hm5 mid5 (fun _ hq ↦ wr0 hS hw5 (by omega) hq)
  have K5 := K4.trans (keepIv_block wf5 hm5 (writesIn_of_mid mid5) hw5.reg0 (by native_decide) (by native_decide))
  have SL5 := SL4.trans (keepIv_block wf5 hm5 (writesIn_of_mid mid5) hw5.reg0 (by native_decide) (by native_decide))
  have T5 := kt rfl wf5 hm5 hw5 (by omega) T4
  have D5 : reg st5.data .rdi = loc m0 1920 := (hm5.regs .rdi _ di5).trans ((C4 .r12 rfl).trans Q3)
  have S5 : (reg st5.data .rsi).toNat = 4 := by
    rw [show reg st5.data .rsi = _ from hm5.regs .rsi _ si5]; rfl
  have X5 : reg st5.data .rdx = loc m0 3752 := (hm5.regs .rdx _ dx5).trans ((C4 .r13 rfl).trans P3)
  have N5 : (reg st5.data .rcx).toNat = 16 := by
    rw [show reg st5.data .rcx = _ from hm5.regs .rcx _ cx5]; rfl
  have B5 : reg st5.data .rbx = reg m0 .rdi := (regs5.reg hm5 (by simp [cs])).trans ((C4 .rbx rfl).trans B3)
  have R5 : ∀ r ∈ [.rbp, .r14, .r15], reg st5.data r = reg d r := fun r hr ↦
    (regs5.reg hm5 (live_cs r hr)).trans ((C4 r (cs_saved r (live_cs r hr)).1).trans (R3 r hr))
  have sp5 : NativeRustcVm.EWsAt st5.data.dmem (loc m0 1920) sp.toList :=
    NativeRustcVm.Tables.EWsAt.of_same Hsp2
      (SL5.sameIn (lo := 1920) (hi := 2016) (n := 96) (by native_decide) (by omega) (by omega)) (by simp [spn])
  have sl5 : slice st5.data (loc m0 1920) (reg st5.data .rsi) = sp := by
    unfold slice
    rw [S5, ← spn, ← Array.length_toList (xs := sp), NativeRustcVm.ewsOf_of_ewsAt sp5,
      Array.toArray_toList]
  have hle5 : 7088 - 80 + eqKernelStack ≤ NN := le_ek
  simp only [PcOk] at pc5
  refine callF h (c := 80) (Nc := eqKernelStack) (lo := 3752) (len := 384)
    (X := NativeRustcVm.InRange (loc m0 3752) 384) (by omega) hle5 (by omega)
    (fun _ hq ↦ .inr hq) hek F5 pc5 ?_
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq' ↦ by
      rw [X5, N5] at hq'; exact hq'.elim .inr .inl, hq.2.2⟩)
    fun m6 F6 Q6 H6 C6 ↦ ?_
  · unfold EqKernelPre SliceOk
    rw [D5, S5, X5, N5]
    exact ⟨cal_stack h F5 (by omega) hle5, by native_decide,
      cal_localIn h F5 (by omega) hle5 (by omega) (by omega),
      cal_localIn h F5 (by omega) hle5 (by omega) (by omega),
      loc_apart hS (by omega) (by omega) (by omega)⟩
  obtain ⟨hk6, -, -⟩ := Q6
  rw [S5, N5] at hk6
  simp only [show (2 : Nat) ^ 4 ≤ 16 from by native_decide, ↓reduceIte] at hk6
  rw [D5, sl5, X5] at hk6
  obtain ⟨ax6, -, W6⟩ := hk6
  have wn : (eqKernel sp).size = 16 := by rw [NativeRustcVm.size_eqKernel, spn]; rfl
  have Kp6 : Kept st5.data.dmem m6.dmem :=
    kept_call h F5.frame.sp (by omega) hle5 F6 (fun _ hq ↦ loc_stack hS (by omega) hq) H6
  have T6 : TStateAt m6.dmem (reg m0 .rdi) a s1 :=
    call_keep_ts h F5 hle5 (by omega) Kp6 H6 T5
  have K6 := K5.trans (keepIv_call hS F5.frame.sp (by omega) hle5 H6 (by native_decide) (by native_decide)
    (notLocalIv h (by omega) (by native_decide) (by native_decide)))
  have SL6 := SL5.trans (keepIv_call hS F5.frame.sp (by omega) hle5 H6 (by native_decide) (by native_decide)
    (notLocalIv h (by omega) (by native_decide) (by native_decide)))
  have B6 : reg m6 .rbx = reg m0 .rdi := (C6 .rbx rfl).trans B5
  have R6 : ∀ r ∈ [.rbp, .r14, .r15], reg m6 r = reg d r := fun r hr ↦
    (C6 r (cs_saved r (live_cs r hr)).1).trans (R5 r hr)
  rw [next_addr b11_next]
  -- `b12`: the kernel's success.
  refine test_spec hp h (infix_of b12_in_code (by simp [b12]) hp) rfl exit_b12 ok_b12 F6
    (fun hc ↦ by rw [al1Z_one ax6] at hc; cases hc) fun d7 F7 E7 R7 _ ↦ ?_
  rw [next_addr b12_next]
  -- `b13`: `squeeze` writes `beta`.
  have wf8 := wf0 h F7.frame.kept (vars := fun _ ↦ 0) (ret := ret b13Offset b13)
  refine exec_then (infix_of b13_in_code (by simp [b13]) hp) exit_b13 wf8 (fun _ _ ↦ rfl)
    (match_fS F7) fun st8 hm8 pc8 ↦ ?_
  obtain ⟨mid8, hw8, di8, si8, regs8⟩ := ok_b13
  have F8 : St m0 80 st8.data := F7.blk hS wf8 hm8 mid8 (fun _ hq ↦ wr0 hS hw8 (by omega) hq)
  have E7' : KeepIv slotIv m0 m6.dmem d7.dmem := KeepIv.rfl' E7
  have K8 := (K6.trans (KeepIv.rfl' E7)).trans
    (keepIv_block wf8 hm8 (writesIn_of_mid mid8) hw8.reg0 (by native_decide) (by native_decide))
  have SL8 := (SL6.trans E7').trans
    (keepIv_block wf8 hm8 (writesIn_of_mid mid8) hw8.reg0 (by native_decide) (by native_decide))
  have WT8 : KeepIv weightIv m0 m6.dmem st8.data.dmem := (KeepIv.rfl' E7).trans
    (keepIv_block wf8 hm8 (writesIn_of_mid mid8) hw8.reg0 (by native_decide) (by native_decide))
  have T8 := kt rfl wf8 hm8 hw8 (by omega) (E7 ▸ T6)
  have D8 : reg st8.data .rdi = loc m0 2064 := (hm8.regs .rdi _ di8).trans (eval_ptr0 2064)
  have S8 : reg st8.data .rsi = reg m0 .rdi :=
    (hm8.regs .rsi _ si8).trans ((R7 .rbx (by simp [nsp])).trans B6)
  have R8 : ∀ r ∈ [.rbp, .r14, .r15], reg st8.data r = reg d r := fun r hr ↦
    (regs8.reg hm8 (live_cs r hr)).trans ((R7 r (cs_saved r (live_cs r hr)).2).trans (R6 r hr))
  have B8 : reg st8.data .rbx = reg m0 .rdi :=
    (regs8.reg hm8 (by simp [cs])).trans ((R7 .rbx (by simp [nsp])).trans B6)
  have small : spongeBytes ≤ tstateBytes := by native_decide
  have Rs : ∀ q, NativeRustcVm.InRange (reg m0 .rdi) spongeBytes q → U q :=
    fun _ hq ↦ inRange_mono hq small
  simp only [PcOk] at pc8
  refine callF h (c := 80) (Nc := squeezeStack) (lo := 2064) (len := 24)
    (X := fun q ↦ NativeRustcVm.InRange (loc m0 2064) 24 q ∨ NativeRustcVm.InRange (reg m0 .rdi) spongeBytes q)
    (by omega) le_sq (by omega) (fun q hq ↦ hq.elim .inr (fun hs ↦ .inl (.inl (Rs q hs))))
    (hsq s1.sponge) F8 pc8 ?_ (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by
      rw [D8, S8] at hq'; exact hq'.elim (fun h' ↦ .inr (.inl h'))
        (fun h' ↦ h'.elim (fun hs ↦ .inr (.inr hs)) .inl), hq.2.2.2⟩)
    fun m9 F9 Q9 H9 C9 ↦ ?_
  · unfold SqueezePre
    rw [D8, S8]
    have ht := cal_tok h F8 (by omega) le_sq
    have hl := cal_local h F8 (by omega) le_sq (j := 2064) (n := 24) (by omega) (by omega)
    refine ⟨cal_stack h F8 (by omega) le_sq, cal_rc h F8 (by omega) le_sq,
      ⟨fun i hi ↦ T8.footprint.1.1 i (lt_of_lt_of_le hi small), NativeRustcVm.NoWrap.mono T8.footprint.1.2 small,
        (NativeRustcVm.Apart.mono_right ht.1.symm le_rfl (by omega)).symm,
        (NativeRustcVm.Apart.mono_right ht.2.2.symm le_rfl (by omega)).symm⟩, T8.sponge,
      hl.1, hl.2.1, NativeRustcVm.Apart.mono_right hl.2.2.1 le_rfl (by omega), hl.2.2.2.2.2,
      hl.2.2.2.2.1, cal_got h F8 (by omega) le_sq (by native_decide) ?_⟩
    intro l hl' b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact NativeRustcVm.Apart.mono_right (((pre_got h).1 l hl').2.2.2
        (reg m0 .rdi, tstateBytes) (by simp)) le_rfl (by dsimp only [Prod.fst, Prod.snd]; omega)
    · exact got_apart_frame (pre_got h) hS hl' N_ge (by omega)
    · exact ((pre_got h).1 l hl').2.2.2 _ (by simp)
  let s2 := {s1 with sponge := s1.sponge.squeeze.2}
  have T9 : TStateAt m9.dmem (reg m0 .rdi) a s2 := by
    refine T8.with_sponge Q9.2.2.2.2
      (R := fun q ↦ NativeRustcVm.InRange (stackBelow st8.data squeezeStack) squeezeStack q ∨
        NativeRustcVm.InRange (loc m0 2064) 24 q)
      (fun q hq ↦ (ctx h).stack_not_t (hq.elim (callee_stack hS F8.frame.sp (by omega) le_sq)
        (loc_stack hS (by omega)))) (fun q hn ↦ H9 q ?_) (by simpa only [S8] using Q9.2.1)
    rintro (hc | hc | hc)
    · exact hn (.inr (.inl hc))
    · exact hn (.inr (.inr hc))
    · obtain ⟨i, hi, hlt, he⟩ := touch_of_inRange (o := 0) (n := spongeBytes) T8.footprint.1.2
        (by simpa using small) (by rwa [off_zero])
      exact hn (.inl ⟨i, hi, hlt.2, he⟩)
  have Be9 : NativeRustcVm.EWAt m9.dmem (loc m0 2064) s1.sponge.squeeze.1 := by
    simpa only [D8] using Q9.1
  have keepSq : ∀ (ivs : List (Nat × Nat)), ivs.all (fun p ↦ decide (p.2 ≤ 7040)) = true →
      ivs.all (fun p ↦ decide (p.2 ≤ 2064) || decide (2088 ≤ p.1)) = true →
      ivs.all (fun p ↦ decide (80 ≤ p.1)) = true → KeepIv ivs m0 st8.data.dmem m9.dmem := by
    intro ivs hlt hap hge
    refine keepIv_call hS F8.frame.sp (by omega) le_sq H9 ?_ hge fun j hj hq ↦ ?_
    · exact List.all_eq_true.mpr fun p hp ↦ by
        have := List.all_eq_true.mp hlt p hp
        simp only [decide_eq_true_eq] at this ⊢
        omega
    · exact hq.elim (notLocalIv h (by omega) hlt hap j hj) (fun hs ↦ termKeep _ hlt j hj (Rs _ hs))
  have K9 := K8.trans (keepSq layoutIv (by native_decide) (by native_decide) (by native_decide))
  have SL9 := SL8.trans (keepSq slotIv (by native_decide) (by native_decide) (by native_decide))
  have WT9 := WT8.trans (keepSq weightIv (by native_decide) (by native_decide) (by native_decide))
  have B9 : reg m9 .rbx = reg m0 .rdi := (C9 .rbx rfl).trans B8
  have R9 : ∀ r ∈ [.rbp, .r14, .r15], reg m9 r = reg d r := fun r hr ↦
    (C9 r (cs_saved r (live_cs r hr)).1).trans (R8 r hr)
  rw [next_addr b13_next]
  -- `b14`: the point's backing array zeroed and copied into the GKR state.
  have wf10 := wf_copy h F9.frame.kept (vars := fun _ ↦ 0) (ret := ret b14Offset b14)
  refine exec_then (infix_of b14_in_code (by simp [b14]) hp) exit_b14 wf10 (fun _ _ ↦ rfl)
    (match_copy h F9) fun st10 hm10 pc10 ↦ ?_
  obtain ⟨mid10, hw10, di10, si10, dx10, r1310, regs10⟩ := ok_b14
  have F10 : St m0 80 st10.data := F9.blk hS wf10 hm10 mid10 (fun _ hq ↦ wr0 hS hw10 (by omega) hq)
  have K10 := K9.trans (keepIv_block' wf10 hm10 (writesIn_of_mid mid10) (by native_decide) keep_b14)
  have SL10 := SL9.trans (keepIv_block wf10 hm10 (writesIn_of_mid mid10) hw10.reg0 (by native_decide) (by native_decide))
  have WT10 := WT9.trans (keepIv_block wf10 hm10 (writesIn_of_mid mid10) hw10.reg0 (by native_decide) (by native_decide))
  have BT10 : KeepIv betaIv m0 m9.dmem st10.data.dmem :=
    keepIv_block wf10 hm10 (writesIn_of_mid mid10) hw10.reg0 (by native_decide) (by native_decide)
  have T10 := kt rfl wf10 hm10 hw10 (by omega) T9
  have D10 : reg st10.data .rdi = loc m0 2168 := (hm10.regs .rdi _ di10).trans (eval_ptr0 2168)
  have S10 : reg st10.data .rsi = loc m0 408 := (hm10.regs .rsi _ si10).trans (eval_ptr0 408)
  have N10 : (reg st10.data .rdx).toNat = 1512 := by
    rw [show reg st10.data .rdx = _ from hm10.regs .rdx _ dx10]; rfl
  have P10 := (hm10.regs .r13 _ r1310).trans (eval_ptr0 2168)
  have B10 : reg st10.data .rbx = reg m0 .rdi := (regs10.reg hm10 (by simp)).trans B9
  have R10 : ∀ r ∈ [.rbp, .r14, .r15], reg st10.data r = reg d r := fun r hr ↦
    (regs10.reg hm10 (sub3 (by simp) r hr)).trans (R9 r hr)
  simp only [PcOk] at pc10
  refine mc_call h hmc F10 pc10 (by omega) (by omega) (by omega) (by omega) (by omega)
    D10 S10 N10 fun m11 F11 _ J11 C11 H11 ↦ ?_
  have mcKeep : ∀ (ivs : List (Nat × Nat)), ivs.all (fun p ↦ decide (p.2 ≤ 7040)) = true →
      ivs.all (fun p ↦ decide (p.2 ≤ 2168) || decide (3680 ≤ p.1)) = true →
      ivs.all (fun p ↦ decide (80 ≤ p.1)) = true → KeepIv ivs m0 st10.data.dmem m11.dmem :=
    fun ivs hlt hap hge ↦ keepIv_call hS F10.frame.sp (by omega) le_mem H11
      (List.all_eq_true.mpr fun p hp ↦ by
        have := List.all_eq_true.mp hlt p hp
        simp only [decide_eq_true_eq] at this ⊢
        omega) hge (notLocalIv h (by omega) hlt hap)
  have K11 := K10.trans (mcKeep layoutIv (by native_decide) (by native_decide) (by native_decide))
  have SL11 := SL10.trans (mcKeep slotIv (by native_decide) (by native_decide) (by native_decide))
  have WT11 := WT10.trans (mcKeep weightIv (by native_decide) (by native_decide) (by native_decide))
  have BT11 := BT10.trans (mcKeep betaIv (by native_decide) (by native_decide) (by native_decide))
  have T11 := call_keep_ts h F10 le_mem (by omega) J11 H11 T10
  have B11 : reg m11 .rbx = reg m0 .rdi := (C11 .rbx rfl).trans B10
  have P11 : reg m11 .r13 = loc m0 2168 := (C11 .r13 rfl).trans P10
  have R11 : ∀ r ∈ [.rbp, .r14, .r15], reg m11 r = reg d r := fun r hr ↦
    (C11 r (cs_saved r (live_cs r hr)).1).trans (R10 r hr)
  rw [next_addr b14_next]
  -- `b15`: the GKR state's values zeroed, `t` spilled; the GKR walk.
  have wf12 := wf0 h F11.frame.kept (vars := fun _ ↦ 0) (ret := ret b15Offset b15)
  refine exec_then (infix_of b15_in_code (by simp [b15]) hp) exit_b15 wf12 (fun _ _ ↦ rfl)
    (match_fS F11) fun st12 hm12 pc12 ↦ ?_
  obtain ⟨mid12, hw12, -, di12, si12, dx12, cx12, regs12⟩ := ok_b15
  have F12 : St m0 80 st12.data := F11.blk hS wf12 hm12 mid12 (fun _ hq ↦ wr0 hS hw12 (by omega) hq)
  have K12 := K11.trans (keepIv_block' wf12 hm12 (writesIn_of_mid mid12) (by native_decide) (by native_decide))
  have SL12 := SL11.trans (keepIv_block' wf12 hm12 (writesIn_of_mid mid12) (by native_decide) (by native_decide))
  have WT12 := WT11.trans (keepIv_block' wf12 hm12 (writesIn_of_mid mid12) (by native_decide) (by native_decide))
  have BT12 := BT11.trans (keepIv_block' wf12 hm12 (writesIn_of_mid mid12) (by native_decide) (by native_decide))
  have T12 := kt rfl wf12 hm12 hw12 (by omega) T11
  have hT12 : NativeRustcVm.WordAt st12.data.dmem (loc m0 128) (UInt64.ofBitVec (reg m0 .rdi)) := by
    have hv := wordAt_write hm12 (r := 0) (o := 128) (v := .reg .rbx) rfl (by native_decide) (by native_decide)
    change NativeRustcVm.WordAt st12.data.dmem (loc m0 128) (UInt64.ofBitVec (reg m11 .rbx)) at hv
    rwa [B11] at hv
  have D12 : reg st12.data .rdi = loc m0 408 := (hm12.regs .rdi _ di12).trans (eval_ptr0 408)
  have S12 : reg st12.data .rsi = reg m0 .rdi := (hm12.regs .rsi _ si12).trans B11
  have X12 : reg st12.data .rcx = loc m0 2088 := (hm12.regs .rcx _ cx12).trans (eval_ptr0 2088)
  have dep11 : NativeRustcVm.WordAt m11.dmem (loc m0 112) (pushL L).depth.toUInt64 :=
    NativeRustcVm.Layout.WordAt.of_same A.wordDepth
      (K11.sameIn (lo := 96) (hi := 120) (n := 8) (by native_decide) (by omega) (by omega)) le_rfl
  have N12 : (reg st12.data .rdx).toNat = (pushL L).depth := by
    rw [show reg st12.data .rdx = _ from (hm12.regs .rdx _ dx12).trans (load_loc dep11),
      UInt64.toNat_toBitVec, UInt64.toNat_ofNat_of_lt']
    exact A.push.depth_lt
  have gb : gkrStateBytes = 1592 := rfl
  simp only [PcOk] at pc12
  refine callF h (c := 80) (Nc := verifyGkrStack) (lo := 408) (len := 3272)
    (X := fun q ↦ NativeRustcVm.InRange (loc m0 408) 32 q ∨ U q ∨
      NativeRustcVm.InRange (loc m0 2088) gkrStateBytes q) (by omega) le_gkr (by omega)
    (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (loc_subrange h (by omega) (by omega) (by omega) hq)
      · exact .inl (.inl hq)
      · rw [gb] at hq
        exact .inr (loc_subrange h (by omega) (by omega) (by omega) hq))
    (hgkr s2) F12 pc12 ?_ (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by
      rw [D12, S12, X12] at hq'
      rcases hq' with hq' | hq' | hq' | hq'
      · exact .inr (.inl hq')
      · exact .inr (.inr (.inl hq'))
      · exact .inr (.inr (.inr hq'))
      · exact .inl hq', hq.2.2.2⟩)
    fun m13 F13 Q13 H13 C13 ↦ ?_
  · unfold VerifyGkrPre GkrOk
    rw [D12, S12, X12, N12, gb]
    refine ⟨cal_stack h F12 (by omega) le_gkr, cal_rc h F12 (by omega) le_gkr, T12,
      cal_tok h F12 (by omega) le_gkr, hdep,
      cal_local h F12 (by omega) le_gkr (by omega) (by omega),
      cal_local h F12 (by omega) le_gkr (by omega) (by omega), loc_apart hS (by omega) (by omega) (by omega),
      cal_got h F12 (by omega) le_gkr (by native_decide) ?_⟩
    intro l hl b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
    · exact got_apart_frame (pre_got h) hS hl N_ge (by omega)
    · exact got_apart_frame (pre_got h) hS hl N_ge (by omega)
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
  have keepGkr : ∀ (ivs : List (Nat × Nat)), ivs.all (fun p ↦ decide (p.2 ≤ 7040)) = true →
      ivs.all (fun p ↦ decide (p.2 ≤ 408) || decide (440 ≤ p.1)) = true →
      ivs.all (fun p ↦ decide (p.2 ≤ 2088) || decide (3680 ≤ p.1)) = true →
      ivs.all (fun p ↦ decide (80 ≤ p.1)) = true → KeepIv ivs m0 st12.data.dmem m13.dmem := by
    intro ivs hlt ha hb hge
    refine keepIv_call hS F12.frame.sp (by omega) le_gkr H13 ?_ hge fun j hj hq ↦ ?_
    · exact List.all_eq_true.mpr fun p hp ↦ by
        have := List.all_eq_true.mp hlt p hp
        simp only [decide_eq_true_eq] at this ⊢
        omega
    · rcases hq with hq | hq | hq
      · exact notLocalIv h (by omega) hlt ha j hj hq
      · exact termKeep _ hlt j hj hq
      · rw [gb] at hq
        exact notLocalIv h (by omega) hlt hb j hj hq
  have K13 := K12.trans (keepGkr layoutIv (by native_decide) (by native_decide) (by native_decide) (by native_decide))
  have SL13 := SL12.trans (keepGkr slotIv (by native_decide) (by native_decide) (by native_decide) (by native_decide))
  have WT13 := WT12.trans (keepGkr weightIv (by native_decide) (by native_decide) (by native_decide) (by native_decide))
  have BT13 := BT12.trans (keepGkr betaIv (by native_decide) (by native_decide) (by native_decide) (by native_decide))
  have TK13 := keepGkr [(128, 136)] (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have R13 : ∀ r ∈ [.rbp, .r14, .r15], reg m13 r = reg d r := fun r hr ↦
    (C13 r (cs_saved r (live_cs r hr)).1).trans
      ((regs12.reg hm12 (live_cs r hr)).trans (R11 r hr))
  have P13 : reg m13 .r13 = loc m0 2168 :=
    (C13 .r13 rfl).trans ((regs12.reg hm12 (by simp [cs])).trans P11)
  obtain ⟨hopt, hsome, -, -⟩ := Q13
  rw [D12, N12] at hopt
  rw [S12, X12, N12] at hsome
  rw [next_addr b15_next]
  cases hr : (verifyGkrGrandProducts (pushL L).depth).run s2 with
  | none =>
    rw [hr] at hopt
    refine test_spec hp h (infix_of b16_in_code (by simp [b16]) hp) rfl exit_b16 ok_b16 F13
      (fun _ ↦ by rw [wp, hr]; rfl) fun _ _ _ _ hc ↦ ?_
    rw [tag_none hopt] at hc
    cases hc
  | some y =>
    obtain ⟨⟨cr, pt, tv⟩, s3⟩ := y
    rw [hr, Option.bind_some] at wp
    rw [hr] at hopt
    obtain ⟨htag, hv⟩ := hopt
    obtain ⟨hT, hG⟩ := hsome cr pt tv s3 hr
    refine test_spec hp h (infix_of b16_in_code (by simp [b16]) hp) rfl exit_b16 ok_b16 F13
      (fun hc ↦ by rw [tag8_false htag] at hc; cases hc) fun d14 F14 E14 R14 _ ↦ ?_
    rw [next_addr b16_next]
    have root : NativeRustcVm.EWAt d14.dmem (loc m0 416) cr := by
      rw [E14]; simpa only [off_off] using hv
    refine root_spec hp h F14 root (fun h0 ↦ by rw [wp, h0]; rfl) fun d15 F15 E15 R15 hn ↦ ?_
    have E := E15.trans E14
    have kr := K13.trans (KeepIv.rfl' E)
    have ks := SL13.trans (KeepIv.rfl' E)
    have kw := WT13.trans (KeepIv.rfl' E)
    have kb := BT13.trans (KeepIv.rfl' E)
    have kt' := TK13.trans (KeepIv.rfl' E)
    have hrun : (verifyBusBalance L).run s0 =
        tailRun L (eqKernel sp) sp s1.sponge.squeeze.1 pt tv s3 := by
      rw [wp, show (require (cr != 0)).run s3 = some ((), s3) by
        unfold require
        rw [bne_iff_ne.mpr hn]
        rfl]
      rfl
    have Rfin : ∀ r ∈ [.rbp, .r14, .r15], reg d15 r = reg d r := fun r hr ↦
      let hc : r ∈ cs := live_cs r hr
      ((R15 r hc).trans (R14 r (cs_saved r hc).2)).trans (R13 r hr)
    exact cont (eqKernel sp) sp pt tv s1.sponge.squeeze.1 s3 d15 {
      fr := F15
      run := hrun
      sm := {
        wordCl := NativeRustcVm.Layout.WordAt.of_same A.wordCl
          (kr.sameIn (lo := 96) (hi := 120) (n := 8) (by native_decide) (by omega) (by omega)) le_rfl
        wordBus := NativeRustcVm.Layout.WordAt.of_same A.wordBus
          (kr.sameIn (lo := 96) (hi := 120) (n := 8) (by native_decide) (by omega) (by omega)) le_rfl
        wordT := NativeRustcVm.Layout.WordAt.of_same hT12
          (kt'.sameIn (lo := 128) (hi := 136) (n := 8) (by native_decide) (by omega) (by omega)) le_rfl
        push := BusLayoutWAt.of_same A.push
          (kr.sameIn (lo := 4136) (hi := 7040) (by native_decide) (by omega) (by rw [busLayoutBytes_eq]; omega))
        pull := BusLayoutWAt.of_same A.pull
          (kr.sameIn (lo := 4136) (hi := 7040) (by native_decide) (by omega) (by rw [busLayoutBytes_eq]; omega))
        count := BusLayoutWAt.of_same A.count
          (kr.sameIn (lo := 4136) (hi := 7040) (by native_decide) (by omega) (by rw [busLayoutBytes_eq]))
        weights := NativeRustcVm.Tables.EWsAt.of_same W6
          (kw.sameIn (lo := 3752) (hi := 4136) (n := 384) (by native_decide) (by omega) (by omega))
          (by simp [wn])
        wsz := wn
        slot := NativeRustcVm.Tables.EWsAt.of_same Hsp2
          (ks.sameIn (lo := 1920) (hi := 2016) (n := 96) (by native_decide) (by omega) (by omega))
          (by simp [spn])
        ssz := spn
        betaAt := NativeRustcVm.Layout.EWAt.of_same Be9
          (kb.sameIn (lo := 2064) (hi := 2088) (n := 24) (by native_decide) (by omega) (by omega)) le_rfl
        gkr := E ▸ hG }
      x13 := ((R15 .r13 (by simp [cs])).trans (R14 .r13 (by simp [nsp]))).trans P13
      x14 := (Rfin .r14 (by simp)).trans A.x14
      x15 := (Rfin .r15 (by simp)).trans A.x15
      xbp := (Rfin .rbp (by simp)).trans A.xbp
      ts := E ▸ hT }

end

end NativeRustcVmX64.Bus.VerifyBusBalance
