module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Head
public import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimExec
public import NativeRustcVmX64.Bus.BusLayout.Model
public import NativeRustcVmX64.Bus.GkrModel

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
    · decide
    · exact (pre_lay h).log_memory_le
    · exact (pre_lay h).log_bytecode_le) (pre_lay h).heights_le
  have hlen : sizes.length = 59 := by
    rw [NativeRustcVmX64.Bus.BusLayout.length_szs, side0_len]
    rfl
  rw [(NativeVm.Math.Layout.stackOffsets_spec _).1, NativeRustcVmX64.Bus.BusLayout.sum_range_pow]
  have hs := NativeRustcVmX64.Bus.BusLayout.sum_pow_le hall
  rw [hlen] at hs
  exact NativeVm.Math.Layout.bitLength_le (by change _ < 2 ^ 63; omega)

private def layoutIv : List (Nat × Nat) := [(88, 104), (4216, 7120)]
private def weightIv : List (Nat × Nat) := [(3832, 4216)]

omit [Host] in
private theorem live_cs : ∀ r ∈ [.rbx, .rbp, .r13, .r14, .r15], r ∈ cs := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [cs]
private def sampledIv : List (Nat × Nat) := [(2144, 2168), (3832, 4216)]

private theorem not_transcript (h : VerifyBusBalancePre a s0 L m0) {ivs : List (Nat × Nat)}
    (hlt : ivs.all (fun p ↦ decide (p.2 ≤ 7120)) = true) (j : Nat) (hj : InIv ivs j) :
    ¬ NativeRustcVm.InRange (reg m0 .rdi) tstateBytes (loc m0 j) := by
  have := inIv_lt hlt hj
  intro ht
  exact not_loc (pre_stack h) (pre_tok h).1 (pre_ts h).footprint.1.2
    (j := j) (l := 1) (by omega) ht (loc_inR (pre_stack h) (by omega) (by omega) (by omega))

private theorem loc_subrange (h : VerifyBusBalancePre a s0 L m0) {lo j n len : Nat}
    (hlo : lo ≤ j) (hhi : j + n ≤ lo + len) (hl : lo + len ≤ 7168) {q : BitVec 64}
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

private theorem tag_none {d : MachineData} (hw : NativeRustcVm.WordAt d.dmem (loc m0 272) 0) :
    (tag8 272).eval (frameEnv m0 d 7168 [] (fun _ ↦ 0) 0) = true := by
  show CmpOp.apply .eq .W8 ((frameEnv m0 d 7168 [] (fun _ ↦ 0) 0).load 0 272 1) _ = true
  rw [load1_of_tag (w := 0) (.inl rfl) hw]
  rfl

private theorem limb_zero {d : MachineData} {o : Nat} {x : UInt64}
    (h : NativeRustcVm.WordAt d.dmem (loc m0 o) x) :
    (wordZ o).eval (frameEnv m0 d 7168 [] (fun _ ↦ 0) 0) = (x == 0) := by
  show CmpOp.apply .eq .W64 ((frameEnv m0 d 7168 [] (fun _ ↦ 0) 0).load 0 o 8) _ = _
  rw [load_loc h]
  apply Bool.eq_iff_iff.mpr
  simp only [CmpOp.apply, low_W64, Sym.eval, beq_iff_eq]
  change x.toBitVec = (0 : UInt64).toBitVec ↔ x = 0
  exact UInt64.toBitVec_inj

private theorem root_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0) {d : MachineData}
    (fr : St m0 88 d) {cr : EW}
    (hc : NativeRustcVm.EWAt d.dmem (loc m0 280) cr)
    (onZero : cr = 0 → (verifyBusBalance L).run s0 = none)
    (cont : ∀ d', St m0 88 d' → d'.dmem = d.dmem → (∀ r ∈ cs, reg d' r = reg d r) → cr ≠ 0 →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d', Host.addrOf (k + b18Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b15Offset)⟩ := by
  have hl7 : Kraken.Labels.label! label_7 = Host.addrOf (k + b18Offset) :=
    hp.label (label_of_infix b18_in_code rfl)
  refine branch_spec h (infix_of b15_in_code (by simp [b15]) hp) exit_b15 ok_b15 fr
    fun d1 fr1 hd1 hr1 ↦ ?_
  rw [show (SBool.not (wordZ 280)).eval _ = !(cr.c0 == 0) from congrArg (! ·) (limb_zero hc.limb0)]
  by_cases h0 : cr.c0 = 0
  · simp only [h0, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [next_addr b15_next]
    refine branch_spec h (infix_of b16_in_code (by simp [b16]) hp) exit_b16 ok_b16 fr1
      fun d2 fr2 hd2 hr2 ↦ ?_
    have w1 : NativeRustcVm.WordAt d1.dmem (loc m0 288) cr.c1 := by
      rw [hd1]; simpa only [off_add] using hc.limb1
    rw [show (SBool.not (wordZ 288)).eval _ = !(cr.c1 == 0) from congrArg (! ·) (limb_zero w1)]
    by_cases h1 : cr.c1 = 0
    · simp only [h1, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [next_addr b16_next]
      refine test_spec hp h (infix_of b17_in_code (by simp [b17]) hp) rfl exit_b17 ok_b17 fr2
        (fun hc' ↦ ?_) fun d3 fr3 hd3 hr3 hc' ↦ ?_
      · have w2 : NativeRustcVm.WordAt d2.dmem (loc m0 296) cr.c2 := by
          rw [hd2, hd1]; simpa only [off_add] using hc.limb2
        rw [limb_zero w2, beq_iff_eq] at hc'
        apply onZero
        obtain ⟨x, y, z⟩ := cr
        change x = 0 at h0
        change y = 0 at h1
        change z = 0 at hc'
        rw [h0, h1, hc']
        rfl
      · rw [next_addr b17_next]
        refine cont d3 fr3 (hd3.trans (hd2.trans hd1)) (fun r hr ↦
          have hnsp := (cs_saved r hr).2
          (hr3 r hnsp).trans ((hr2 r hnsp).trans (hr1 r hnsp))) ?_
        intro hz
        have w2 : NativeRustcVm.WordAt d2.dmem (loc m0 296) cr.c2 := by
          rw [hd2, hd1]; simpa only [off_add] using hc.limb2
        rw [limb_zero w2, hz] at hc'
        cases hc'
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.not_false, ↓reduceIte, hl7]
      exact cont d2 fr2 (hd2.trans hd1) (fun r hr ↦
        have hnsp := (cs_saved r hr).2
        (hr2 r hnsp).trans (hr1 r hnsp))
        (fun hz ↦ h1 (by rw [hz]; rfl))
  · simp only [beq_eq_false_iff_ne.mpr h0, Bool.not_false, ↓reduceIte, hl7]
    exact cont d1 fr1 hd1 (fun r hr ↦ hr1 r (cs_saved r hr).2) (fun hz ↦ h0 (by rw [hz]; rfl))

public section

/-- **Challenge sampling and GKR** (`b9`–`b17`) before the scalar reads at `b18`. -/
theorem challenges_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hmc : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hms : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hsc : ∀ s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hgkr : ∀ s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.VerifyGkrGrandProducts.entryLabel) (VerifyGkrPre a s) (VerifyGkrPost a s))
    (cont : ∀ w pt tv beta s d, AtScal a s0 L m0 w pt tv beta s d →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b18Offset)⟩)
    {d : MachineData} (A : AtChallenges a s0 L m0 d) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b9Offset)⟩ := by
  have hS := pre_stack h
  have hdep := depth_fits h
  have wp := vbb_run L s0
  let ret (i : Nat) (b : List Directive) := (Host.addrOf (k + i + b.length)).toBitVec
  let U (q : BitVec 64) := NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q
  have termKeep : ∀ (ivs : List (Nat × Nat)), ivs.all (fun p ↦ decide (p.2 ≤ 7120)) = true →
      ∀ j, InIv ivs j → ¬ U (loc m0 j) := fun _ hi j hj ↦ not_transcript h hi j hj
  have kt : ∀ {d₁ d₂ : MachineData} {S : SState} {l o hi},
      ∀ {e : Env}, e = frameEnv m0 d₁ 7168 l (fun _ ↦ 0) o → e.WF → Match e S d₂ →
        W0 80 hi S → hi ≤ 7168 → ∀ {s}, TStateAt d₁.dmem (reg m0 .rdi) a s →
          TStateAt d₂.dmem (reg m0 .rdi) a s := by
    intro d₁ d₂ S l o hi e he hwf hm hw hhi s ht
    subst e
    exact ts_keep h (hm.kept hwf) (blk_same hS hwf hm hw hhi)
      (fun q hq ↦ .inl (frame_stack hS hq)) ht
  -- The weights' buffer is initialized even though sampling overwrites it.
  have wf1 := wf_got h "memset" (by simp) A.fr.frame.kept (vars := fun _ ↦ 0) (ret := ret b9Offset b9)
  refine exec_then (infix_of b9_in_code (by simp [b9]) hp) exit_b9 wf1 (fun _ _ ↦ rfl)
    (match_got h "memset" (by simp) A.fr) fun st1 hm1 pc1 ↦ ?_
  obtain ⟨mid1, hw1, di1, _, dx1, r121, regs1⟩ := ok_b9
  have F1 : St m0 80 st1.data := A.fr.blk hS wf1 hm1 mid1 (fun _ hq ↦ wr0 hS hw1 (by omega) hq)
  have K1 : KeepIv layoutIv m0 d.dmem st1.data.dmem :=
    keepIv_block wf1 hm1 (writesIn_of_mid mid1) hw1.reg0 (by decide) (by decide)
  have T1 := kt rfl wf1 hm1 hw1 (by omega) A.ts
  have D1 : reg st1.data .rdi = loc m0 3832 := (hm1.regs .rdi _ di1).trans (eval_ptr0 3832)
  have N1 : (reg st1.data .rdx).toNat = 384 := by rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ dx1]; rfl
  have P1 : reg st1.data .r12 = loc m0 3832 := (hm1.regs .r12 _ r121).trans (eval_ptr0 3832)
  simp only [PcOk] at pc1
  refine callF h (c := 80) (Nc := 0) (lo := 3832) (len := 384)
    (X := NativeRustcVm.InRange (loc m0 3832) 384) (by omega) le_mem (by omega)
    (fun _ hq ↦ .inr hq) hms F1 pc1 ?_ (fun _ hq ↦ ⟨?_, hq.2.2.2⟩)
    fun m2 F2 Q2 H2 C2 ↦ ?_
  · unfold MemsetPre
    rw [D1, N1, F1.frame.sp]
    have hh := cal_local h F1 (by omega) le_mem (j := 3832) (n := 384) (by omega) (by omega)
    exact ⟨cal_stack h F1 (by omega) le_mem, hh.1, hh.2.1, loc_apart hS (by omega) (by omega) (by omega)⟩
  · exact NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by rw [D1, N1] at hq'; exact .inr hq'
  have K2 : KeepIv layoutIv m0 d.dmem m2.dmem := K1.trans
    (keepIv_call hS F1.frame.sp (by omega) le_mem H2 (by decide) (by decide)
      (notLocalIv h (by omega) (by decide) (by decide)))
  have T2 := call_keep_ts h F1 le_mem (by omega) Q2.2.2.2.2 H2 T1
  have P2 : reg m2 .r12 = loc m0 3832 := (C2 .r12 rfl).trans P1
  have R2 : ∀ r ∈ [.rbx, .rbp, .r13, .r14, .r15], reg m2 r = reg d r := fun r hr ↦
    (C2 r (cs_saved r (live_cs r hr)).1).trans (regs1.reg hm1 hr)
  rw [next_addr b9_next]
  -- `sample_challenges` fills the sixteen field elements.
  have wf3 := wf0 h F2.frame.kept (vars := fun _ ↦ 0) (ret := ret b10Offset b10)
  refine exec_then (infix_of b10_in_code (by simp [b10]) hp) exit_b10 wf3 (fun _ _ ↦ rfl)
    (match_fS F2) fun st3 hm3 pc3 ↦ ?_
  obtain ⟨mid3, hw3, di3, si3, dx3, regs3⟩ := ok_b10
  have F3 : St m0 80 st3.data := F2.blk hS wf3 hm3 mid3 (fun _ hq ↦ wr0 hS hw3 (by omega) hq)
  have K3 : KeepIv layoutIv m0 d.dmem st3.data.dmem := K2.trans
    (keepIv_block wf3 hm3 (writesIn_of_mid mid3) hw3.reg0 (by decide) (by decide))
  have T3 := kt rfl wf3 hm3 hw3 (by omega) T2
  have D3 : reg st3.data .rdi = reg m0 .rdi := (hm3.regs .rdi _ di3).trans ((R2 .r13 (by simp)).trans A.x13)
  have S3 : reg st3.data .rsi = loc m0 3832 := (hm3.regs .rsi _ si3).trans P2
  have N3 : (reg st3.data .rdx).toNat = 16 := by rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ dx3]; rfl
  simp only [PcOk] at pc3
  refine callF h (c := 80) (Nc := sampleChallengesStack) (lo := 3832) (len := 384)
    (X := fun q ↦ NativeRustcVm.InRange (loc m0 3832) 384 q ∨ U q) (by omega) le_samp (by omega)
    (fun _ hq ↦ hq.elim .inr (fun ht ↦ .inl (.inl ht))) (hsc s0) F3 pc3 ?_
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq' ↦ by
      rw [D3, S3, N3] at hq'; exact hq'.elim (fun h' ↦ .inr (.inl h'))
        (fun h' ↦ h'.elim (fun ht ↦ .inr (.inr ht)) .inl), hq.2.2⟩)
    fun m4 F4 Q4 H4 C4 ↦ ?_
  · unfold SampleChallengesPre
    rw [D3, S3, N3]
    refine ⟨cal_stack h F3 (by omega) le_samp, cal_rc h F3 (by omega) le_samp, T3,
      cal_tok h F3 (by omega) le_samp, cal_local h F3 (by omega) le_samp (by omega) (by omega),
      cal_got h F3 (by omega) le_samp (by decide) ?_⟩
    intro l hl b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
    · exact got_apart_frame (pre_got h) hS hl N_ge (by omega)
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
  obtain ⟨⟨w, s1, Hrun, Hw4, T4⟩, -, -⟩ := Q4
  rw [D3] at T4
  rw [S3] at Hw4
  rw [N3] at Hrun
  have wn : w.size = 16 := NativeRustcVmX64.Bus.Gkr.sampleChallenges_size Hrun
  rw [Hrun, Option.bind_some] at wp
  rw [show sampleChallenge.run s1 = some (s1.sponge.squeeze.1,
    {s1 with sponge := s1.sponge.squeeze.2}) from rfl, Option.bind_some] at wp
  have K4 : KeepIv layoutIv m0 d.dmem m4.dmem := K3.trans
    (keepIv_call hS F3.frame.sp (by omega) le_samp H4 (by decide) (by decide) fun j hj hq ↦
      hq.elim (notLocalIv h (by omega) (by decide) (by decide) j hj) (termKeep _ (by decide) j hj))
  have R4 : ∀ r ∈ [.rbx, .rbp, .r13, .r14, .r15], reg m4 r = reg d r := fun r hr ↦
    let hc : r ∈ cs := live_cs r hr
    ((saved_regs C4 r hc).trans (regs3.reg hm3 hc)).trans (R2 r hr)
  rw [next_addr b10_next]
  -- `squeeze` writes the cubic challenge into its 24-byte local.
  have wf5 := wf0 h F4.frame.kept (vars := fun _ ↦ 0) (ret := ret b11Offset b11)
  refine exec_then (infix_of b11_in_code (by simp [b11]) hp) exit_b11 wf5 (fun _ _ ↦ rfl)
    (match_fS F4) fun st5 hm5 pc5 ↦ ?_
  obtain ⟨mid5, hw5, di5, si5, regs5⟩ := ok_b11
  have F5 : St m0 80 st5.data := F4.blk hS wf5 hm5 mid5 (fun _ hq ↦ wr0 hS hw5 (by omega) hq)
  have K5 : KeepIv layoutIv m0 d.dmem st5.data.dmem := K4.trans
    (keepIv_block wf5 hm5 (writesIn_of_mid mid5) hw5.reg0 (by decide) (by decide))
  have W5 : KeepIv weightIv m0 m4.dmem st5.data.dmem :=
    keepIv_block wf5 hm5 (writesIn_of_mid mid5) hw5.reg0 (by decide) (by decide)
  have T5 := kt rfl wf5 hm5 hw5 (by omega) T4
  have D5 : reg st5.data .rdi = loc m0 2144 := (hm5.regs .rdi _ di5).trans (eval_ptr0 2144)
  have S5 : reg st5.data .rsi = reg m0 .rdi := (hm5.regs .rsi _ si5).trans ((R4 .r13 (by simp)).trans A.x13)
  have small : spongeBytes ≤ tstateBytes := by decide
  have Rs : ∀ q, NativeRustcVm.InRange (reg m0 .rdi) spongeBytes q → U q :=
    fun _ hq ↦ inRange_mono hq small
  simp only [PcOk] at pc5
  refine callF h (c := 80) (Nc := squeezeStack) (lo := 2144) (len := 24)
    (X := fun q ↦ NativeRustcVm.InRange (loc m0 2144) 24 q ∨ NativeRustcVm.InRange (reg m0 .rdi) spongeBytes q)
    (by omega) le_sq (by omega) (fun q hq ↦ hq.elim .inr (fun hs ↦ .inl (.inl (Rs q hs))))
    (hsq s1.sponge) F5 pc5 ?_ (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by
      rw [D5, S5] at hq'; exact hq'.elim (fun h' ↦ .inr (.inl h'))
        (fun h' ↦ h'.elim (fun hs ↦ .inr (.inr hs)) .inl), hq.2.2.2⟩)
    fun m6 F6 Q6 H6 C6 ↦ ?_
  · unfold SqueezePre
    rw [D5, S5]
    have ht := cal_tok h F5 (by omega) le_sq
    have hl := cal_local h F5 (by omega) le_sq (j := 2144) (n := 24) (by omega) (by omega)
    refine ⟨cal_stack h F5 (by omega) le_sq, cal_rc h F5 (by omega) le_sq,
      ⟨fun i hi ↦ T5.footprint.1.1 i (lt_of_lt_of_le hi small), NativeRustcVm.NoWrap.mono T5.footprint.1.2 small,
        (NativeRustcVm.Apart.mono_right ht.1.symm le_rfl (by omega)).symm,
        (NativeRustcVm.Apart.mono_right ht.2.2.symm le_rfl (by omega)).symm⟩, T5.sponge,
      hl.1, hl.2.1, NativeRustcVm.Apart.mono_right hl.2.2.1 le_rfl (by omega), hl.2.2.2.2.2,
      hl.2.2.2.2.1, cal_got h F5 (by omega) le_sq (by decide) ?_⟩
    intro l hl' b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact NativeRustcVm.Apart.mono_right (((pre_got h).1 l hl').2.2.2
        (reg m0 .rdi, tstateBytes) (by simp)) le_rfl (by dsimp only [Prod.fst, Prod.snd]; omega)
    · exact got_apart_frame (pre_got h) hS hl' N_ge (by omega)
    · exact ((pre_got h).1 l hl').2.2.2 _ (by simp)
  let s2 := {s1 with sponge := s1.sponge.squeeze.2}
  have T6 : TStateAt m6.dmem (reg m0 .rdi) a s2 := by
    refine T5.with_sponge Q6.2.2.2.2
      (R := fun q ↦ NativeRustcVm.InRange (stackBelow st5.data squeezeStack) squeezeStack q ∨
        NativeRustcVm.InRange (loc m0 2144) 24 q)
      (fun q hq ↦ (ctx h).stack_not_t (hq.elim (callee_stack hS F5.frame.sp (by omega) le_sq)
        (loc_stack hS (by omega)))) (fun q hn ↦ H6 q ?_) (by simpa only [S5] using Q6.2.1)
    rintro (hc | hc | hc)
    · exact hn (.inr (.inl hc))
    · exact hn (.inr (.inr hc))
    · obtain ⟨i, hi, hlt, he⟩ := touch_of_inRange (o := 0) (n := spongeBytes) T5.footprint.1.2
        (by simpa using small) (by rwa [off_zero])
      exact hn (.inl ⟨i, hi, hlt.2, he⟩)
  have B6 : NativeRustcVm.EWAt m6.dmem (loc m0 2144) s1.sponge.squeeze.1 := by simpa only [D5] using Q6.1
  have keepSq : ∀ (ivs : List (Nat × Nat)), ivs.all (fun p ↦ decide (p.2 ≤ 7120)) = true →
      ivs.all (fun p ↦ decide (p.2 ≤ 2144) || decide (2168 ≤ p.1)) = true →
      ivs.all (fun p ↦ decide (80 ≤ p.1)) = true → KeepIv ivs m0 st5.data.dmem m6.dmem := by
    intro ivs hlt hap hge
    refine keepIv_call hS F5.frame.sp (by omega) le_sq H6 ?_ hge fun j hj hq ↦ ?_
    · exact List.all_eq_true.mpr fun p hp ↦ by
        have := List.all_eq_true.mp hlt p hp
        simp only [decide_eq_true_eq] at this ⊢
        omega
    · exact hq.elim (notLocalIv h (by omega) hlt hap j hj) (fun hs ↦ termKeep _ hlt j hj (Rs _ hs))
  have K6 := K5.trans (keepSq layoutIv (by decide) (by decide) (by decide))
  have W6 := W5.trans (keepSq weightIv (by decide) (by decide) (by decide))
  have R6 : ∀ r ∈ [.rbx, .rbp, .r13, .r14, .r15], reg m6 r = reg d r := fun r hr ↦
    let hc : r ∈ cs := live_cs r hr
    ((saved_regs C6 r hc).trans (regs5.reg hm5 hc)).trans (R4 r hr)
  rw [next_addr b11_next]
  -- The point backing array is zeroed and copied beside the GKR state's header.
  have wf7 := wf_copy h F6.frame.kept (vars := fun _ ↦ 0) (ret := ret b12Offset b12)
  refine exec_then (infix_of b12_in_code (by simp [b12]) hp) exit_b12 wf7 (fun _ _ ↦ rfl)
    (match_copy h F6) fun st7 hm7 pc7 ↦ ?_
  obtain ⟨mid7, hw7, di7, si7, dx7, r127, regs7⟩ := ok_b12
  have F7 : St m0 80 st7.data := F6.blk hS wf7 hm7 mid7 (fun _ hq ↦ wr0 hS hw7 (by omega) hq)
  have K7 := K6.trans (keepIv_block' wf7 hm7 (writesIn_of_mid mid7) (by decide) keep_b12)
  have W7 : KeepIv sampledIv m0 m6.dmem st7.data.dmem :=
    keepIv_block wf7 hm7 (writesIn_of_mid mid7) hw7.reg0 (by decide) (by decide)
  have T7 := kt rfl wf7 hm7 hw7 (by omega) T6
  have D7 : reg st7.data .rdi = loc m0 2320 := (hm7.regs .rdi _ di7).trans (eval_ptr0 2320)
  have S7 : reg st7.data .rsi = loc m0 272 := (hm7.regs .rsi _ si7).trans (eval_ptr0 272)
  have N7 : (reg st7.data .rdx).toNat = 1512 := by rw [show reg st7.data .rdx = _ from hm7.regs .rdx _ dx7]; rfl
  have P7 := (hm7.regs .r12 _ r127).trans (eval_ptr0 2320)
  simp only [PcOk] at pc7
  refine mc_call h hmc F7 pc7 (by omega) (by omega) (by omega) (by omega) (by omega)
    D7 S7 N7 fun m8 F8 _ J8 C8 H8 ↦ ?_
  have K8 := K7.trans (keepIv_call hS F7.frame.sp (by omega) le_mem H8 (by decide) (by decide)
    (notLocalIv h (by omega) (by decide) (by decide)))
  have W8 := W7.trans (keepIv_call hS F7.frame.sp (by omega) le_mem H8 (by decide) (by decide)
    (notLocalIv h (by omega) (by decide) (by decide)))
  have T8 := call_keep_ts h F7 le_mem (by omega) J8 H8 T7
  have R8 : ∀ r ∈ [.rbx, .rbp, .r13, .r14, .r15], reg m8 r = reg d r := fun r hr ↦
    ((C8 r (cs_saved r (live_cs r hr)).1).trans (regs7.reg hm7 hr)).trans (R6 r hr)
  have P8 := (C8 .r12 rfl).trans P7
  rw [next_addr b12_next]
  have wf9 := wf0 h F8.frame.kept (vars := fun _ ↦ 0) (ret := ret b13Offset b13)
  refine exec_then (infix_of b13_in_code (by simp [b13]) hp) exit_b13 wf9 (fun _ _ ↦ rfl)
    (match_fS F8) fun st9 hm9 pc9 ↦ ?_
  obtain ⟨mid9, hw9, di9, si9, dx9, cx9, regs9⟩ := ok_b13
  have F9 : St m0 80 st9.data := F8.blk hS wf9 hm9 mid9 (fun _ hq ↦ wr0 hS hw9 (by omega) hq)
  have K9 := K8.trans (keepIv_block' wf9 hm9 (writesIn_of_mid mid9) (by decide) (by decide +kernel))
  have W9 := W8.trans (keepIv_block' wf9 hm9 (writesIn_of_mid mid9) (by decide) (by decide +kernel))
  have T9 := kt rfl wf9 hm9 hw9 (by omega) T8
  have D9 : reg st9.data .rdi = loc m0 272 := (hm9.regs .rdi _ di9).trans (eval_ptr0 272)
  have S9 : reg st9.data .rsi = reg m0 .rdi := (hm9.regs .rsi _ si9).trans ((R8 .r13 (by simp)).trans A.x13)
  have X9 : reg st9.data .rcx = loc m0 2240 := (hm9.regs .rcx _ cx9).trans (eval_ptr0 2240)
  have N9 : (reg st9.data .rdx).toNat = (pushL L).depth := by
    rw [show reg st9.data .rdx = reg m8 .rbx from hm9.regs .rdx _ dx9, R8 .rbx (by simp), A.xbx,
      UInt64.toNat_toBitVec, UInt64.toNat_ofNat_of_lt']
    have := A.push.depth_lt
    exact this
  have gb : gkrStateBytes = 1592 := rfl
  simp only [PcOk] at pc9
  refine callF h (c := 80) (Nc := verifyGkrStack) (lo := 272) (len := 3560)
    (X := fun q ↦ NativeRustcVm.InRange (loc m0 272) 32 q ∨ U q ∨
      NativeRustcVm.InRange (loc m0 2240) gkrStateBytes q) (by omega) le_gkr (by omega)
    (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (loc_subrange h (by omega) (by omega) (by omega) hq)
      · exact .inl (.inl hq)
      · rw [gb] at hq
        exact .inr (loc_subrange h (by omega) (by omega) (by omega) hq))
    (hgkr s2) F9 pc9 ?_ (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by
      rw [D9, S9, X9] at hq'
      rcases hq' with hq' | hq' | hq' | hq'
      · exact .inr (.inl hq')
      · exact .inr (.inr (.inl hq'))
      · exact .inr (.inr (.inr hq'))
      · exact .inl hq', hq.2.2.2⟩)
    fun m10 F10 Q10 H10 C10 ↦ ?_
  · unfold VerifyGkrPre GkrOk
    rw [D9, S9, X9, N9, gb]
    refine ⟨cal_stack h F9 (by omega) le_gkr, cal_rc h F9 (by omega) le_gkr, T9,
      cal_tok h F9 (by omega) le_gkr, hdep,
      cal_local h F9 (by omega) le_gkr (by omega) (by omega),
      cal_local h F9 (by omega) le_gkr (by omega) (by omega), loc_apart hS (by omega) (by omega) (by omega),
      cal_got h F9 (by omega) le_gkr (by decide) ?_⟩
    intro l hl b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
    · exact got_apart_frame (pre_got h) hS hl N_ge (by omega)
    · exact got_apart_frame (pre_got h) hS hl N_ge (by omega)
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
  have keepGkr : ∀ (ivs : List (Nat × Nat)), ivs.all (fun p ↦ decide (p.2 ≤ 7120)) = true →
      ivs.all (fun p ↦ decide (p.2 ≤ 272) || decide (304 ≤ p.1)) = true →
      ivs.all (fun p ↦ decide (p.2 ≤ 2240) || decide (3832 ≤ p.1)) = true →
      ivs.all (fun p ↦ decide (80 ≤ p.1)) = true → KeepIv ivs m0 st9.data.dmem m10.dmem := by
    intro ivs hlt ha hb hge
    refine keepIv_call hS F9.frame.sp (by omega) le_gkr H10 ?_ hge fun j hj hq ↦ ?_
    · exact List.all_eq_true.mpr fun p hp ↦ by
        have := List.all_eq_true.mp hlt p hp
        simp only [decide_eq_true_eq] at this ⊢
        omega
    · rcases hq with hq | hq | hq
      · exact notLocalIv h (by omega) hlt ha j hj hq
      · exact termKeep _ hlt j hj hq
      · rw [gb] at hq
        exact notLocalIv h (by omega) hlt hb j hj hq
  have K10 := K9.trans (keepGkr layoutIv (by decide) (by decide) (by decide) (by decide))
  have W10 := W9.trans (keepGkr sampledIv (by decide) (by decide) (by decide) (by decide))
  have R10 : ∀ r ∈ [.rbx, .rbp, .r13, .r14, .r15], reg m10 r = reg d r := fun r hr ↦
    let hc : r ∈ cs := live_cs r hr
    ((saved_regs C10 r hc).trans (regs9.reg hm9 hc)).trans (R8 r hr)
  have P10 := ((C10 .r12 rfl).trans (regs9.reg hm9 (by simp [cs]))).trans P8
  obtain ⟨hopt, hsome, -, -⟩ := Q10
  rw [D9, N9] at hopt
  rw [S9, X9, N9] at hsome
  rw [next_addr b13_next]
  cases hr : (verifyGkrGrandProducts (pushL L).depth).run s2 with
  | none =>
    rw [hr] at hopt
    refine test_spec hp h (infix_of b14_in_code (by simp [b14]) hp) rfl exit_b14 ok_b14 F10
      (fun _ ↦ by rw [wp, hr]; rfl) fun _ _ _ _ hc ↦ ?_
    rw [tag_none hopt] at hc
    cases hc
  | some y =>
    obtain ⟨⟨cr, pt, tv⟩, s3⟩ := y
    rw [hr, Option.bind_some] at wp
    rw [hr] at hopt
    obtain ⟨htag, hv⟩ := hopt
    obtain ⟨hT, hG⟩ := hsome cr pt tv s3 hr
    refine test_spec hp h (infix_of b14_in_code (by simp [b14]) hp) rfl exit_b14 ok_b14 F10
      (fun hc ↦ by rw [tag8_false htag] at hc; cases hc) fun d11 F11 E11 R11 _ ↦ ?_
    rw [next_addr b14_next]
    have root : NativeRustcVm.EWAt d11.dmem (loc m0 280) cr := by
      rw [E11]; simpa only [off_off] using hv
    refine root_spec hp h F11 root (fun h0 ↦ by rw [wp, h0]; rfl) fun d12 F12 E12 R12 hn ↦ ?_
    have E := E12.trans E11
    have kr := K10.trans (KeepIv.rfl' E)
    have kw := W10.trans (KeepIv.rfl' E)
    have hrun : (verifyBusBalance L).run s0 = tailRun L w s1.sponge.squeeze.1 pt tv s3 := by
      rw [wp, show (require (cr != 0)).run s3 = some ((), s3) by
        unfold require
        rw [bne_iff_ne.mpr hn]
        rfl]
      rfl
    have Rfin : ∀ r ∈ [.rbx, .rbp, .r13, .r14, .r15], reg d12 r = reg d r := fun r hr ↦
      let hc : r ∈ cs := live_cs r hr
      ((R12 r hc).trans (R11 r (cs_saved r hc).2)).trans (R10 r hr)
    have Wfin : NativeRustcVm.EWsAt d12.dmem (loc m0 3832) w.toList :=
      NativeRustcVm.Tables.EWsAt.of_same Hw4
        ((W6.sameIn (lo := 3832) (hi := 4216) (n := 384) (by decide) (by omega) (by omega)).trans
          (kw.sameIn (lo := 3832) (hi := 4216) (by decide) (by omega) (by omega))) (by simp [wn])
    exact cont w pt tv s1.sponge.squeeze.1 s3 d12 {
      fr := F12
      run := hrun
      sm := {
        wordCl := NativeRustcVm.Layout.WordAt.of_same A.wordCl
          (kr.sameIn (lo := 88) (hi := 104) (n := 8) (by decide) (by omega) (by omega)) le_rfl
        wordBus := NativeRustcVm.Layout.WordAt.of_same A.wordBus
          (kr.sameIn (lo := 88) (hi := 104) (n := 8) (by decide) (by omega) (by omega)) le_rfl
        push := BusLayoutWAt.of_same A.push
          (kr.sameIn (lo := 4216) (hi := 7120) (by decide) (by omega) (by rw [busLayoutBytes_eq]; omega))
        pull := BusLayoutWAt.of_same A.pull
          (kr.sameIn (lo := 4216) (hi := 7120) (by decide) (by omega) (by rw [busLayoutBytes_eq]; omega))
        count := BusLayoutWAt.of_same A.count
          (kr.sameIn (lo := 4216) (hi := 7120) (by decide) (by omega) (by rw [busLayoutBytes_eq]))
        weights := Wfin
        wsz := wn
        betaAt := NativeRustcVm.Layout.EWAt.of_same B6
          (kw.sameIn (lo := 2144) (hi := 2168) (n := 24) (by decide) (by omega) (by omega)) le_rfl
        gkr := E ▸ hG }
      x12 := ((R12 .r12 (by simp [cs])).trans (R11 .r12 (by simp [nsp]))).trans P10
      x13 := (Rfin .r13 (by simp)).trans A.x13
      x14 := (Rfin .r14 (by simp)).trans A.x14
      x15 := (Rfin .r15 (by simp)).trans A.x15
      xbp := (Rfin .rbp (by simp)).trans A.xbp
      ts := E ▸ hT }

end

end NativeRustcVmX64.Bus.VerifyBusBalance
