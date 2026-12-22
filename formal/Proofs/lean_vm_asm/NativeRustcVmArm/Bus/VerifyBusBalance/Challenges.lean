module

public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyGkrGrandProducts.Names
public import NativeRustcVmArm.Bus.VerifyBusBalance.Head
public import NativeRustcVmArm.Tables.Frame

/-! Sample the bus weights and β, then prove the cubic nonzero-root guard after the GKR walk. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

/-- The state before reading the three memory scalars and the two final values. -/
structure AtClaims (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (w pt tv : Array EW) (beta : EW) (s : TState) (m : MachineData) : Prop where
  fr : Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) m
  run : (verifyBusBalance L).run s0 = tailRun L w beta pt tv s
  push : BusLayoutWAt m.dmem (loc m0 96) (pushL L)
  pull : BusLayoutWAt m.dmem (loc m0 1064) (pullL L)
  count : BusLayoutWAt m.dmem (loc m0 2032) (countL L)
  weights : NativeRustcVm.EWsAt m.dmem (loc m0 3000) w.toList
  w_size : w.size = 16
  betaAt : NativeRustcVm.EWAt m.dmem (loc m0 7048) beta
  gkr : GkrStateWAt m.dmem (loc m0 3384) ⟨tv, pt⟩
  x19 : m.regs.getXReg .X19 = m0.regs.X2
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x21 : (m.regs.getXReg .X21).toNat = (pushL L).depth
  x22 : (m.regs.getXReg .X22).toBitVec = loc m0 3464
  x23 : m.regs.getXReg .X23 = m0.regs.X0
  x24 : m.regs.getXReg .X24 = m0.regs.X3
  x25 : (m.regs.getXReg .X25).toNat = L.logMemory
  x27 : (m.regs.getXReg .X27).toNat = L.logBytecode
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

/-- Preserve caller-frame intervals disjoint from a callee's local output and the transcript. -/
theorem keepIv_callT (h : VerifyBusBalancePre a s0 L m0) {m d : MachineData}
    (hsp : m.regs.SP.toBitVec = base m0 7168) {N' : Nat} (hle : 7168 + N' ≤ verifyBusBalanceStack)
    {o n : Nat} (hon : o + n ≤ 7168)
    (hs : SameOutside m.dmem d.dmem (fun q ↦ InRange (stackBelow m N') N' q ∨
      InRange (loc m0 o) n q ∨ InRange m0.regs.X0.toBitVec tstateBytes q))
    {ivs : List (Nat × Nat)} (hlt : ivs.all (fun p ↦ decide (p.2 ≤ 7168)) = true)
    (hd : ivs.all (fun p ↦ decide (p.2 ≤ o) || decide (o + n ≤ p.1)) = true) :
    KeepIv ivs m0 m.dmem d.dmem :=
  keepIv_call (pre_stack h) hsp hle hs hlt fun j hj hh ↦
    hh.elim (not_iv (pre_stack h) hon hlt hd j hj) (loc_not_ts h (inIv_lt hlt hj))

private theorem reg_nat {m st : MachineData} {S : SState} {x : XReg} {j : Nat}
    (hm : Match (Env.ofMachine m [(base m0 7168, 7168)]) S st)
    (hx : S.reg x = some (.lit j)) (hj : j < 2 ^ 64) : (st.regs.getXReg x).toNat = j := by
  rw [← UInt64.toNat_toBitVec, reg_lit hm hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

private theorem sponge_writes (h : VerifyBusBalancePre a s0 L m0) {q : BitVec 64}
    (hq : InRange m0.regs.X0.toBitVec spongeBytes q) :
    InRange m0.regs.X0.toBitVec tstateBytes q := by
  have hn := (pre_ts h).footprint.1.2
  exact NativeRustcVm.InRange.mono hq (NativeRustcVm.NoWrap.mono hn Tables.sponge_le) hn
    (Nat.le_refl _) (Nat.add_le_add_left Tables.sponge_le _)

/-- The challenge and GKR blocks, from the first zeroing call to the scalar-reading phase. -/
theorem challenges_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hms : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hmc : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hsc : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hgkr : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.VerifyGkrGrandProducts.entryLabel) (VerifyGkrPre a s) (VerifyGkrPost a s))
    (hcl : ∀ w pt tv beta s m, AtClaims a s0 L m0 w pt tv beta s m →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k + b19Offset)⟩)
    {mG : MachineData} (A : AtSamples a s0 L m0 mG) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨mG, Host.addrOf (k + b9Offset)⟩ := by
  have hS := pre_stack h
  have c := ctx h
  refine Fr.runBlock hS N_ge rfl A.fr (b9_in_code.trans hp.1 (by simp [b9])) run_b9 rfl rfl
    (by decide) (by decide) fun st9 hf9 hd9 hm9 pc9 ↦ ?_
  have R9 : RegsEq csK mG st9.data := regsEq_block hm9 (by decide)
  simp only [PcOk] at pc9
  rw [Nat.add_assoc, b9_next] at pc9
  refine ms_call h hms hf9 pc9 (o := 3000) (n := 384) (by decide)
    (reg_ptr (x := .X0) 3000 hm9 rfl) (reg_nat (x := .X2) (j := 384) hm9 rfl (by decide))
    fun m10 hf10 hk10 hc10 hs10 ↦ ?_
  have R10 : RegsEq csK mG m10 := R9.trans (regsEq_call hc10 (by decide))
  have hL10 : KeepIv [(96, 3000)] m0 mG.dmem m10.dmem := (KeepIv.rfl' hd9).trans
    (keepIv_callL hS hf9.sp le_mem (by decide) hs10 (by decide) (by decide))
  have ts10 := ts_call h hf9 le_mem (by decide) hk10 hs10 (hd9 ▸ A.ts)
  refine Fr.runBlock hS N_ge rfl hf10 (b10_in_code.trans hp.1 (by simp [b10])) run_b10 rfl rfl
    (by decide) (by decide) fun st10 hf10' hd10 hm10 pc10 ↦ ?_
  have R10' : RegsEq csK mG st10.data := R10.trans (regsEq_block hm10 (by decide))
  have y0 : st10.data.regs.X0 = m0.regs.X0 :=
    (reg_of hm10 (r := .X0) (r' := .X23) rfl).trans ((R10 .X23 (by simp)).trans A.x23)
  have y1 : st10.data.regs.X1.toBitVec = loc m0 3000 := reg_ptr (x := .X1) 3000 hm10 rfl
  have y2 : st10.data.regs.X2.toNat = 16 := reg_nat (x := .X2) (j := 16) hm10 rfl (by decide)
  have at10 := Fr.at_ c hf10' (outs_not_rc h)
  simp only [PcOk] at pc10
  rw [Nat.add_assoc, b10_next] at pc10
  refine Fr.callLocal (o := 3000) (n := 384)
    (X := fun q ↦ InRange (loc m0 3000) 384 q ∨ InRange m0.regs.X0.toBitVec tstateBytes q)
    hf10' hS.2.1 le_samp keep_callee (slots_lo (by decide)) (by decide) (outs_not_frame h)
    (fun q hq ↦ hq.elim .inr fun ht ↦ .inl (.inl ht)) (hsc a s0) pc10 ?_ ?_
    fun m11 hf11 hq11 hc11 hs11 ↦ ?_
  · unfold SampleChallengesPre
    rw [y0, y1, y2]
    exact ⟨hf10'.stackOk hS rfl le_samp, c.rcAt at10 le_samp, hd10 ▸ ts10, c.tstateOk at10 le_samp,
      c.outOk at10 le_samp (by decide)⟩
  · rintro _ ⟨-, hs, hsv⟩
    rw [y0, y1, y2] at hs
    exact ⟨NativeRustcVm.SameOutside.mono hs (fun _ hq ↦ hq.elim (.inr ∘ .inl) fun hq ↦ hq.elim (.inr ∘ .inr) .inl), hsv⟩
  obtain ⟨⟨w, sW, hrW, hw11, ts11⟩, -, -⟩ := hq11
  rw [y1] at hw11
  rw [y0] at ts11
  rw [y2] at hrW
  have hwSize := sampleChallenges_size hrW
  have R11 : RegsEq csK mG m11 := R10'.trans (regsEq_call hc11 (by decide))
  have hL11 : KeepIv [(96, 3000)] m0 mG.dmem m11.dmem := (hL10.trans (KeepIv.rfl' hd10)).trans
    (keepIv_callT h hf10'.sp le_samp (by decide) hs11 (by decide) (by decide))
  refine Fr.runBlock hS N_ge rfl hf11 (b11_in_code.trans hp.1 (by simp [b11])) run_b11 rfl rfl
    (by decide) (by decide) fun st11 hf11' hd11 hm11 pc11 ↦ ?_
  have R11' : RegsEq csK mG st11.data := R11.trans (regsEq_block hm11 (by decide))
  simp only [PcOk] at pc11
  rw [Nat.add_assoc, b11_next] at pc11
  refine Tables.squeeze_call c hsq hf11' (outs_not_rc h) le_sq keep_callee (slots_lo (by decide))
    (by decide) (outs_not_frame h) (fun _ ht ↦ .inl ht) pc11 (reg_ptr (x := .X0) 7048 hm11 rfl)
    (congrArg UInt64.toBitVec ((reg_of hm11 (r := .X1) (r' := .X23) rfl).trans
      ((R11 .X23 (by simp)).trans A.x23))) (hd11 ▸ ts11) fun m12 hf12 ts12 beta12 hc12 hs12 ↦ ?_
  let beta := sW.sponge.squeeze.1
  let sB := { sW with sponge := sW.sponge.squeeze.2 }
  have R12 : RegsEq csK mG m12 := R11'.trans (regsEq_call hc12 (by decide))
  have kSqueeze : KeepIv [(96, 3384)] m0 m11.dmem m12.dmem := (KeepIv.rfl' hd11).trans
    (keepIv_callT h hf11'.sp le_sq (o := 7048) (n := 24) (by decide)
      (NativeRustcVm.SameOutside.mono hs12 (fun _ hq ↦
        hq.elim .inl (fun hq ↦ hq.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ sponge_writes h))))
      (by decide) (by decide))
  have hL12 := hL11.trans (kSqueeze.mono (ivSub (by decide)))
  have hW12 : KeepIv [(3000, 3384)] m0 m11.dmem m12.dmem :=
    kSqueeze.mono (ivSub (by decide))
  -- The memcpy and memset initialize the local GKR output, not the transcript.
  have hwf12 := Bus.wf_frame hS N_ge hf12.kept
  refine exec_then (b12_in_code.trans hp.1 (by simp [b12])) run_b12 hwf12
    (Bus.match_frame hS N_ge rfl hf12.sp) fun st12 hm12 pc12 ↦ ?_
  have hf12' : Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) st12.data :=
    Bus.Fr.block hf12 hS.2.1 N_ge hm12 hwf12 rfl (by decide +kernel) (by decide) slots_le
  have R12' : RegsEq csK mG st12.data := R12.trans (regsEq_block hm12 (by decide +kernel))
  have k12 : KeepIv [(96, 3384), (7048, 7072)] m0 m12.dmem st12.data.dmem :=
    keepIv_block hm12 hwf12 (sizes := [7168]) rfl (by decide) (by decide +kernel)
  have xp12 : (st12.data.regs.getXReg .X22).toBitVec = loc m0 3464 := reg_ptr 3464 hm12 rfl
  have ts12' := ts_block h hm12 hwf12 (by decide +kernel) ts12
  simp only [PcOk] at pc12
  rw [Nat.add_assoc, b12_next] at pc12
  refine mc_call h hmc hf12' pc12 (dst := 3464) (src := 5048) (n := 1512)
    (by decide) (by decide) (by decide) (reg_ptr (x := .X0) 3464 hm12 rfl)
    (reg_ptr (x := .X1) 5048 hm12 rfl) (reg_nat (x := .X2) (j := 1512) hm12 rfl (by decide))
    fun m13 hf13 _ hk13 hc13 hs13 ↦ ?_
  have R13 : RegsEq csK mG m13 := R12'.trans (regsEq_call hc13 (by decide))
  have xp13 : (m13.regs.getXReg .X22).toBitVec = loc m0 3464 := by rw [hc13 .X22 rfl]; exact xp12
  have k13 := k12.trans (keepIv_callL hS hf12'.sp le_mem (by decide) hs13 (by decide) (by decide))
  have ts13 := ts_call h hf12' le_mem (by decide) hk13 hs13 ts12'
  refine Fr.runBlock hS N_ge rfl hf13 (b13_in_code.trans hp.1 (by simp [b13])) run_b13 rfl rfl
    (by decide) (by decide) fun st13 hf13' hd13 hm13 pc13 ↦ ?_
  have R13' : RegsEq csK mG st13.data := R13.trans (regsEq_block hm13 (by decide))
  have xp13' := ((regsEq_block hm13 (L := [.X22]) (by decide)) .X22 (by simp))
  simp only [PcOk] at pc13
  rw [Nat.add_assoc, b13_next] at pc13
  refine ms_call h hms hf13' pc13 (o := 3384) (n := 80) (by decide)
    (reg_ptr (x := .X0) 3384 hm13 rfl) (reg_nat (x := .X2) (j := 80) hm13 rfl (by decide))
    fun m14 hf14 hk14 hc14 hs14 ↦ ?_
  have R14 : RegsEq csK mG m14 := R13'.trans (regsEq_call hc14 (by decide))
  have k14 := (k13.trans (KeepIv.rfl' hd13)).trans
    (keepIv_callL hS hf13'.sp le_mem (by decide) hs14 (by decide) (by decide))
  have ts14 := ts_call h hf13' le_mem (by decide) hk14 hs14 (hd13 ▸ ts13)
  refine Fr.runBlock hS N_ge rfl hf14 (b14_in_code.trans hp.1 (by simp [b14])) run_b14 rfl rfl
    (by decide) (by decide) fun st14 hf14' hd14 hm14 pc14 ↦ ?_
  have R14' : RegsEq csK mG st14.data := R14.trans (regsEq_block hm14 (by decide))
  have z0 : st14.data.regs.X0.toBitVec = loc m0 5048 := reg_ptr (x := .X0) 5048 hm14 rfl
  have z1 : st14.data.regs.X1 = m0.regs.X0 :=
    (reg_of hm14 (r := .X1) (r' := .X23) rfl).trans ((R14 .X23 (by simp)).trans A.x23)
  have z2 : st14.data.regs.X2.toNat = (pushL L).depth :=
    (congrArg UInt64.toNat ((reg_of hm14 (r := .X2) (r' := .X21) rfl).trans (R14 .X21 (by simp)))).trans A.x21
  have z3 : st14.data.regs.X3.toBitVec = loc m0 3384 := reg_ptr (x := .X3) 3384 hm14 rfl
  have k14' := k14.trans (KeepIv.rfl' hd14)
  have at14 := Fr.at_ c hf14' (outs_not_rc h)
  simp only [PcOk] at pc14
  rw [Nat.add_assoc, b14_next] at pc14
  refine Fr.callLocal (o := 3384) (n := 1696)
    (X := fun q ↦ InRange (loc m0 3384) 1696 q ∨ InRange m0.regs.X0.toBitVec tstateBytes q)
    hf14' hS.2.1 le_gkr keep_callee (slots_lo (by decide)) (by decide) (outs_not_frame h)
    (fun _ hq ↦ hq.elim .inr fun ht ↦ .inl (.inl ht)) (hgkr a sB) pc14 ?_ ?_
    fun m15 hf15 hq15 hc15 hs15 ↦ ?_
  · unfold VerifyGkrPre GkrOk
    rw [z0, z1, z3]
    refine ⟨hf14'.stackOk hS rfl le_gkr, c.rcAt at14 le_gkr, hd14 ▸ ts14, c.tstateOk at14 le_gkr,
      by rw [z2]; have := A.dep; unfold busPointCap; omega,
      c.outOk at14 le_gkr (by decide), c.outOk at14 le_gkr (by decide), ?_⟩
    exact loc_apart' hS (by decide) (by decide) (by decide)
  · rintro _ ⟨-, -, hs, hsv⟩
    rw [z0, z1, z3] at hs
    refine ⟨NativeRustcVm.SameOutside.mono hs (fun _ hq ↦ ?_), hsv⟩
    rcases hq with hq | hq | hq | hq
    · exact .inr (.inl (loc_mono hS (by decide) (by decide) (by decide) hq))
    · exact .inr (.inr hq)
    · exact .inr (.inl (loc_mono hS (by decide) (by decide) (by decide) hq))
    · exact .inl hq
  dsimp only [VerifyGkrPost] at hq15
  rw [z0, z1, z2, z3] at hq15
  obtain ⟨hroot, hg, -, -⟩ := hq15
  have R15 : RegsEq csK mG m15 := R14'.trans (regsEq_call hc15 (by decide))
  have xp15 : (m15.regs.getXReg .X22).toBitVec = loc m0 3464 := by
    rw [hc15 .X22 rfl, reg_of hm14 (r := .X22) (r' := .X22) rfl, hc14 .X22 rfl, xp13', xp13]
  have kp := k14'.trans (keepIv_callT h hf14'.sp le_gkr (by decide) hs15 (by decide) (by decide))
  have hrun := vbb_run L s0
  rw [hrW, Option.bind_some, show sampleChallenge.run sW = some (beta, sB) from rfl, Option.bind_some] at hrun
  refine Fr.runBlock hS N_ge rfl hf15 (b15_in_code.trans hp.1 (by simp [b15])) run_b15 rfl rfl
    (by decide) (by decide) fun st15 hf15' hd15 hm15 pc15 ↦ ?_
  have R15' : RegsEq csK m15 st15.data := regsEq_block hm15 (by decide)
  have xp15' : st15.data.regs.getXReg .X22 = m15.regs.getXReg .X22 := reg_of hm15 rfl
  cases hr : (verifyGkrGrandProducts (pushL L).depth).run sB with
  | none =>
    rw [hr] at hroot
    refine fail_cond hp h pc15 ?_ hf15' (by rw [hrun, hr]; rfl)
    show (!(low .W32 ((Env.ofMachine m15 [(base m0 7168, 7168)]).load 0 5048 4)).getLsbD 0) = true
    have htag : NativeRustcVm.WordAt m15.dmem (loc m0 5048) 0 := hroot
    rw [Transcript.load4_of_tag (w := 0) (.inl rfl) htag]
    rfl
  | some p =>
    obtain ⟨⟨cr, pt, tv⟩, sG⟩ := p
    obtain ⟨tsG, hG⟩ := hg cr pt tv sG hr
    rw [hr] at hroot
    obtain ⟨htag, hew⟩ := hroot
    rw [ewAt_iff, off_off, off_off, off_off] at hew
    have Htag : SBool.eval (Env.ofMachine m15 [(base m0 7168, 7168)])
        (.not (.bit .W32 (.load 0 5048 4) 0)) = false := by
      show (!(low .W32 ((Env.ofMachine m15 [(base m0 7168, 7168)]).load 0 5048 4)).getLsbD 0) = false
      rw [Transcript.load4_of_tag (w := 1) (.inr rfl) htag]
      rfl
    rw [hr, Option.bind_some] at hrun
    have finish : ∀ m, Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) m →
        m.dmem = m15.dmem → RegsEq csK m15 m →
        m.regs.getXReg .X22 = m15.regs.getXReg .X22 → cr ≠ 0 →
        Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k + b19Offset)⟩ := by
      intro m hf hm R h22 hn
      have RR := R15.trans R
      have kl := hL12.trans (kp.mono (ivSub (by decide)))
      have kw := hW12.trans (kp.mono (ivSub (by decide)))
      have hB := NativeRustcVm.Layout.EWAt.of_same beta12
        (kp.sameIn (lo := 7048) (hi := 7072) (n := 24) (by simp) (by decide) (by decide)) (by decide)
      have hW := NativeRustcVm.Tables.EWsAt.of_same hw11
        (kw.sameIn (lo := 3000) (hi := 3384) (n := 384) (by simp) (by decide) (by decide))
        (by rw [Array.length_toList, hwSize])
      refine hcl w pt tv beta sG m ⟨hf, ?_, ?_, ?_, ?_, ?_, hwSize, hm ▸ hB, hm ▸ hG,
        (RR .X19 (by simp)).trans A.x19, (RR .X20 (by simp)).trans A.x20, ?_,
        by rw [h22]; exact xp15, (RR .X23 (by simp)).trans A.x23, (RR .X24 (by simp)).trans A.x24,
        by rw [RR .X25 (by simp)]; exact A.x25, by rw [RR .X27 (by simp)]; exact A.x27, hm ▸ tsG⟩
      · simpa only [ite_eq_right hn] using hrun
      · rw [hm]; exact kl.blw (lo := 96) (hi := 3000) (by simp) (by decide) (by decide) A.push
      · rw [hm]; exact kl.blw (lo := 96) (hi := 3000) (by simp) (by decide) (by decide) A.pull
      · rw [hm]; exact kl.blw (lo := 96) (hi := 3000) (by simp) (by decide) (by decide) A.count
      · rw [hm]; exact hW
      · rw [RR .X21 (by simp)]; exact A.x21
    refine at_pc (pass_cond pc15 Htag) (Fr.runBlock hS N_ge rfl hf15'
      (b16_in_code.trans hp.1 (by simp [b16])) run_b16 rfl rfl (by decide) (by decide)
      fun st16 hf16 hd16 hm16 pc16 ↦ ?_)
    have R16 := R15'.trans (regsEq_block hm16 (by decide))
    have xp16 : st16.data.regs.getXReg .X22 = m15.regs.getXReg .X22 :=
      (reg_of hm16 (r := .X22) (r' := .X22) rfl).trans xp15'
    have test16 : (SBool.cmp .eq .W64 (.load 0 5056 8) (.lit 0)).not.eval
        (Env.ofMachine st15.data [(base m0 7168, 7168)]) = !(cr.c0 == 0) := by
      simp only [SBool.eval, CmpOp.apply, Sym.low_W64, Sym.eval]
      rw [Transcript.load_ofMachine (o := 5056) rfl (hd15 ▸ hew.1)]
      rw [show (cr.c0.toBitVec == 0#64) = (cr.c0 == 0) from by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt64.toBitVec_inj]; rfl]
    by_cases h0 : cr.c0 = 0
    swap
    · refine at_pc (((pc_of_cond pc16).1 ?_).trans (hp.label label_7_at))
        (finish st16.data hf16 (hd16.trans hd15) R16 xp16 (fun h' ↦ h0 (congrArg EW.c0 h')))
      rw [test16]; simp [h0]
    refine at_pc (pass_cond pc16 (by rw [test16]; simp [h0])) (Fr.runBlock hS N_ge rfl hf16
      (b17_in_code.trans hp.1 (by simp [b17])) run_b17 rfl rfl (by decide) (by decide)
      fun st17 hf17 hd17 hm17 pc17 ↦ ?_)
    have R17 := R16.trans (regsEq_block hm17 (by decide))
    have xp17 : st17.data.regs.getXReg .X22 = m15.regs.getXReg .X22 :=
      (reg_of hm17 (r := .X22) (r' := .X22) rfl).trans xp16
    have hd17' := hd17.trans (hd16.trans hd15)
    have test17 : (SBool.cmp .eq .W64 (.load 0 5064 8) (.lit 0)).not.eval
        (Env.ofMachine st16.data [(base m0 7168, 7168)]) = !(cr.c1 == 0) := by
      simp only [SBool.eval, CmpOp.apply, Sym.low_W64, Sym.eval]
      rw [Transcript.load_ofMachine (o := 5064) rfl ((hd16.trans hd15) ▸ hew.2.1)]
      rw [show (cr.c1.toBitVec == 0#64) = (cr.c1 == 0) from by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt64.toBitVec_inj]; rfl]
    by_cases h1 : cr.c1 = 0
    swap
    · refine at_pc (((pc_of_cond pc17).1 ?_).trans (hp.label label_7_at))
        (finish st17.data hf17 hd17' R17 xp17 (fun h' ↦ h1 (congrArg EW.c1 h')))
      rw [test17]; simp [h1]
    refine at_pc (pass_cond pc17 (by rw [test17]; simp [h1])) (Fr.runBlock hS N_ge rfl hf17
      (b18_in_code.trans hp.1 (by simp [b18])) run_b18 rfl rfl (by decide) (by decide)
      fun st18 hf18 hd18 hm18 pc18 ↦ ?_)
    have R18 := R17.trans (regsEq_block hm18 (by decide))
    have xp18 : st18.data.regs.getXReg .X22 = m15.regs.getXReg .X22 :=
      (reg_of hm18 (r := .X22) (r' := .X22) rfl).trans xp17
    have test18 : (SBool.cmp .eq .W64 (.load 0 5072 8) (.lit 0)).eval
        (Env.ofMachine st17.data [(base m0 7168, 7168)]) = (cr.c2 == 0) := by
      simp only [SBool.eval, CmpOp.apply, Sym.low_W64, Sym.eval]
      rw [Transcript.load_ofMachine (o := 5072) rfl (hd17' ▸ hew.2.2)]
      rw [show (cr.c2.toBitVec == 0#64) = (cr.c2 == 0) from by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt64.toBitVec_inj]; rfl]
    by_cases h2 : cr.c2 = 0
    · have hzero : cr = 0 := by
        cases cr
        simp_all
        rfl
      exact fail_cond hp h pc18 (by rw [test18]; simp [h2]) hf18 (by rw [hrun, ite_eq_left hzero])
    · exact at_pc (pass_cond pc18 (by rw [test18]; simp [h2]))
        (finish st18.data hf18 (hd18.trans hd17') R18 xp18 (fun h' ↦ h2 (congrArg EW.c2 h')))

end

end NativeRustcVmArm.Bus.VerifyBusBalance
