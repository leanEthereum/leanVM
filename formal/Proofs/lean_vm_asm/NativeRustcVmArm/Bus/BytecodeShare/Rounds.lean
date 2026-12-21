module

public import NativeRustcVmArm.Bus.BytecodeShare.Read

namespace NativeRustcVmArm.Bus.BytecodeShare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.BytecodeShare
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVmArm.Bus.Gkr
open NativeRustcVm (EWAt EWsAt WordAt)

public section

abbrev ReadSpec [Host] (a : NativeRustcVm.Region) :=
  ∀ s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
    (ReadScalarPre a s) (ReadScalarPost a s)
abbrev ClearSpec [Host] :=
  Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost
abbrev PlainSpec [Host] (a : NativeRustcVm.Region) :=
  ∀ s c, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
    (SumcheckPlainPre a s c) (SumcheckPlainPost a s c)

variable [Host] {a : NativeRustcVm.Region} {m0 : MachineData} {s0 : TState} {k : Nat}

abbrev context (h : BytecodeSharePre a s0 m0) :
    NativeRustcVmArm.Sumcheck.Ctx m0 m0.regs.X1.toBitVec a bytecodeShareStack 672 :=
  ctx_of (pre_parts h).1 (pre_parts h).2.1 (pre_parts h).2.2.1 (pre_parts h).2.2.2.1 N_ge rfl

/-- The two zeroing calls only touch local slots. -/
theorem clearLoc (h : BytecodeSharePre a s0 m0) (hc : ClearSpec) {st : MachineState}
    {o n : Nat} {next : Int64} {R : MachineState → Prop}
    (hf : FrameT m0 st.data) (hon : o + n ≤ 576)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel ∧ retOf st.data = next)
    (e0 : st.data.regs.X0.toBitVec = loc m0 o) (e2 : st.data.regs.X2.toNat = n)
    (cont : ∀ m, FrameT m0 m →
      (∀ r, calleeSaved r = true → m.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem m.dmem →
      SameOutside st.data.dmem m.dmem (InRange (loc m0 o) n) →
      Eventually (step1 Host.exe) R ⟨m, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := (pre_parts h).1
  refine Fr.callLocal (N' := 0) (o := o) (n := n) (X := InRange (loc m0 o) n)
    hf hS.2.1 N_ge keep_callee ?_ (by omega) (fun _ hq ↦ tstate_not_frame (context h) hq)
    (fun _ hq ↦ .inr hq) hc hpc ?_ ?_ ?_
  · intro p hp
    have hl : ∀ p ∈ slots, 576 ≤ p.1 := by decide
    exact ⟨Nat.le_trans hon (hl p hp), slots_le p hp⟩
  · unfold MemsetPre
    rw [e0, e2]
    exact (Bus.local_ok hS (N' := 0) (by simpa using N_ge) (by omega) hf.kept hf.sp).1
  · intro m hm
    refine ⟨NativeRustcVm.SameOutside.mono hm.2.2.1 fun _ hq ↦ .inr ?_, hm.2.2.2⟩
    rwa [e0, e2] at hq
  · intro m hm hq hs hso
    exact cont m hm hs hq.2.2.2.2.2 (NativeRustcVm.SameOutside.mono hso fun _ hq ↦
      hq.elim (fun hq ↦ False.elim (Bus.not_inRange_zero _ _ hq)) id)

/-- Three local limbs stored by one block, at known offsets. -/
theorem storeLoc {m m' : MachineData} {S : SState} {o : Nat} {v : EW}
    (hm : Match (Env.ofMachine m [(base m0 672, 672)]) S m') (ho : o + 24 ≤ 672)
    {s₀ s₁ s₂ : Sym}
    (w₀ : ∀ i < 8, findWrite 0 (o + i) S.mem = some (s₀, i))
    (w₁ : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (s₁, i))
    (w₂ : ∀ i < 8, findWrite 0 (o + 16 + i) S.mem = some (s₂, i))
    (h₀ : s₀.eval (Env.ofMachine m [(base m0 672, 672)]) = v.c0.toBitVec)
    (h₁ : s₁.eval (Env.ofMachine m [(base m0 672, 672)]) = v.c1.toBitVec)
    (h₂ : s₂.eval (Env.ofMachine m [(base m0 672, 672)]) = v.c2.toBitVec) :
    EWAt m'.dmem (loc m0 o) v := by
  rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
  have w0 := Bus.wordAt_write hm rfl (by omega : o + 8 ≤ 672) w₀
  have w1 := Bus.wordAt_write hm rfl (by omega : o + 8 + 8 ≤ 672) w₁
  have w2 := Bus.wordAt_write hm rfl (by omega : o + 16 + 8 ≤ 672) w₂
  simpa only [h₀, h₁, h₂, UInt64.ofBitVec_toBitVec] using And.intro w0 (And.intro w1 w2)

/-- The three limbs of a local value as seen by symbolic loads. -/
theorem loadLoc {m : MachineData} {o : Nat} {v : EW} (hv : EWAt m.dmem (loc m0 o) v) :
    let e := Env.ofMachine m [(base m0 672, 672)]
    (Sym.load 0 o 8).eval e = v.c0.toBitVec ∧
    (Sym.load 0 (o + 8) 8).eval e = v.c1.toBitVec ∧
    (Sym.load 0 (o + 16) 8).eval e = v.c2.toBitVec := by
  rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add] at hv
  exact ⟨Transcript.load_ofMachine rfl hv.1, Transcript.load_ofMachine rfl hv.2.1,
    Transcript.load_ofMachine rfl hv.2.2⟩

/-- Proof of a local value surviving a call on another range of the frame. -/
theorem keepLocal {m m' : MachineData} {N' o n j : Nat} {bs : List UInt8}
    (h : BytecodeSharePre a s0 m0) (hf : FrameT m0 m) (hN' : 672 + N' ≤ bytecodeShareStack)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N') N' q ∨
        InRange (loc m0 o) n q ∨ outsT m0 q))
    (ho : o + n ≤ 672) (hj : j + bs.length ≤ 672)
    (hap : j + bs.length ≤ o ∨ o + n ≤ j)
    (hb : NativeRustcVm.BytesAt m.dmem (loc m0 j) bs) : NativeRustcVm.BytesAt m'.dmem (loc m0 j) bs := by
  have hN := (pre_parts h).1.2.1
  refine keep_frame hf.sp (by omega) hs hj (fun i hi hq ↦ ?_) hb
  rcases hq with hq | hq
  · exact not_loc (by omega) ho (by omega) (by omega) hq
  · exact tstate_not_frame (context h) hq (NativeRustcVm.inRange_add (by omega)
      (by have := base_noWrap (m0 := m0) (F := 672) (by omega); unfold NoWrap at this; omega))

/-- The local windows used in sumcheck do not overlap. -/
theorem apartLoc (h : BytecodeSharePre a s0 m0) {i j n l : Nat}
    (hi : i + n ≤ 672) (hj : j + l ≤ 672) (hap : i + n ≤ j ∨ j + l ≤ i) :
    Apart (loc m0 i) n (loc m0 j) l := by
  have hN := (pre_parts h).1.2.1
  have hF : 672 ≤ m0.regs.SP.toNat := Nat.le_trans N_ge hN
  have hbase := base_toNat (m0 := m0) (F := 672) hF
  have hsp := m0.regs.SP.toNat_lt
  unfold Apart
  change (loc m0 i).toNat + n ≤ (loc m0 j).toNat ∨ (loc m0 j).toNat + l ≤ (loc m0 i).toNat
  rw [NativeRustcVm.toNat_add_ofNat (by omega), NativeRustcVm.toNat_add_ofNat (by omega)]
  omega


/-- Sumcheck prepares the four slot challenges and the second read obtains the evaluation. -/
theorem rounds (hp : Placed code k) (h : BytecodeSharePre a s0 m0)
    (hrs : ReadSpec a) (hc : ClearSpec) (hsc : PlainSpec a)
    {m : MachineData} {sh : EW} {s1 : TState}
    (hf : FrameT m0 m) (hr : R0 m0 m) (hsh : EWAt m.dmem (loc m0 128) sh)
    (hts : TStateAt m.dmem m0.regs.X1.toBitVec a s1)
    (hread : readScalar.run s0 = some (sh, s1))
    (cont : ∀ {st : MachineData} {sp : Array EW} {claim value : EW} {s3 : TState},
      FrameT m0 st → R0 m0 st →
      (st.regs.getXReg .X25).toBitVec = loc m0 24 →
      st.regs.getXReg .X28 = claim.c0 → st.regs.getXReg .X27 = claim.c1 →
      st.regs.getXReg .X26 = claim.c2 →
      EWAt st.dmem (loc m0 0) sh → EWAt st.dmem (loc m0 128) value →
      EWsAt st.dmem (loc m0 24) sp.toList → sp.size = 4 →
      TStateAt st.dmem m0.regs.X1.toBitVec a s3 →
      res s0 m0 = (if (claim == dot (eqKernel sp)
        (NativeRustcVm.ewsOf m0.dmem m0.regs.X2.toBitVec 16).toArray * value) = true then
          some ((sh, slice m0 m0.regs.X3 m0.regs.X4 ++ sp, value), s3) else none) →
      Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have hS := (pre_parts h).1
  have c := context h
  have hN := hS.2.1
  have hF : 672 ≤ m0.regs.SP.toNat := Nat.le_trans N_ge hN
  have hnw := base_noWrap (m0 := m0) (F := 672) hF
  have hmodel : res s0 m0 = ((sumcheckPlain sh 3 4).run s1).bind fun y ↦
      (readScalar.run y.2).bind fun z ↦
        if (y.1.2 == dot (eqKernel y.1.1)
            (NativeRustcVm.ewsOf m0.dmem m0.regs.X2.toBitVec 16).toArray * z.1) = true then
          some ((sh, slice m0 m0.regs.X3 m0.regs.X4 ++ y.1.1, z.1), z.2) else none := by
    rw [res, bytecodeShare_run, hread]; rfl
  let hwf := Bus.wf_frame hS N_ge hf.kept
  refine exec_then (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf
    (Bus.match_frame hS N_ge rfl hf.sp) fun st2 hm2 pc2 ↦ ?_
  have f2 := Bus.Fr.block hf hN N_ge hm2 hwf rfl (by decide) (by decide) slots_le
  have r2 := hr.block hm2 (by decide)
  have h25 : (st2.data.regs.getXReg .X25).toBitVec = loc m0 24 := hm2.regs .X25 _ rfl
  obtain ⟨h0, h1, h2⟩ := loadLoc hsh
  have sh2 : EWAt st2.data.dmem (loc m0 0) sh :=
    storeLoc hm2 (by decide) (by decide) (by decide) (by decide) h0 h1 h2
  have ts2 := hts.frame (hm2.kept hwf) (fun _ hq ↦ frame_not_tstate c hq)
    (NativeRustcVm.SameOutside.mono (hm2.sameOutside hwf) fun _ hq ↦
      Written.inRange (r := 0) rfl hnw (by decide) hq)
  simp only [PcOk] at pc2
  refine clearLoc h hc f2 (o := 24) (n := 96) (by decide) pc2 (hm2.regs .X0 _ rfl)
    (by rw [← UInt64.toNat_toBitVec, show st2.data.regs.X2.toBitVec = 96#64 from hm2.regs .X2 _ rfl]; rfl)
    fun m3 f3 cs3 hk3 hs3 ↦ ?_
  have r3 := r2.call cs3
  have e25 : (m3.regs.getXReg .X25).toBitVec = loc m0 24 := by rw [cs3 .X25 rfl, h25]
  have sh3 : EWAt m3.dmem (loc m0 0) sh := by
    refine NativeRustcVm.BytesAt.of_sameOutside sh2 hs3 fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hi
    rw [NativeRustcVm.addr_add_add] at hq
    exact not_loc hF (by decide : 24 + 96 ≤ 672) (by omega) (by omega) hq
  have ts3 := ts2.frame hk3 (R := InRange (loc m0 24) 96) (fun _ hq ↦ by
    obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
    rw [NativeRustcVm.addr_add_add]
    exact frame_not_tstate c (NativeRustcVm.inRange_add (by omega) (by unfold NoWrap at hnw; omega))) hs3
  let hwf3 := Bus.wf_frame hS N_ge f3.kept
  refine exec_then (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf3
    (Bus.match_frame hS N_ge rfl f3.sp) fun st3 hm3 pc3 ↦ ?_
  have f4 := Bus.Fr.block f3 hN N_ge hm3 hwf3 rfl (by decide) (by decide) slots_le
  have r4 := r3.block hm3 (by decide)
  have e25' := (mov_reg hm3 (r := .X25) (r' := .X25) rfl)
  have ts4 := ts3.frame (hm3.kept hwf3) (fun _ hq ↦ frame_not_tstate c hq)
    (NativeRustcVm.SameOutside.mono (hm3.sameOutside hwf3) fun _ hq ↦
      Written.inRange (r := 0) rfl hnw (by decide) hq)
  obtain ⟨h0, h1, h2⟩ := loadLoc sh3
  have hclaim : EWAt st3.data.dmem (loc m0 528) sh :=
    storeLoc hm3 (by decide) (by decide) (by decide) (by decide) h0 h1 h2
  have sh4 : EWAt st3.data.dmem (loc m0 0) sh :=
    keep_block hm3 hwf3 (sizes := [672]) rfl (r := 0) rfl (by decide : 0 + 24 ≤ 672)
      (by decide) (by simp [NativeRustcVm.length_ewBytes]) sh3
  have ek0 : st3.data.regs.X0.toBitVec = loc m0 120 := hm3.regs .X0 _ rfl
  have ek1 : st3.data.regs.X1 = m0.regs.X1 := (Bus.mov_reg hm3 (r := .X1) (r' := .X24) rfl).trans r3.x24
  have ek2 : st3.data.regs.X2.toBitVec = loc m0 528 := by
    change (st3.data.regs.getXReg .X2).toBitVec = _
    rw [hm3.regs .X2 (.ptr 0 528) rfl]
    rfl
  have ek3 : st3.data.regs.X3.toNat = 3 := by
    rw [← UInt64.toNat_toBitVec, show st3.data.regs.X3.toBitVec = 3#64 from hm3.regs .X3 (.lit 3) rfl]; rfl
  have ek4 : st3.data.regs.X4.toBitVec = loc m0 24 := by
    change (st3.data.regs.getXReg .X4).toBitVec = _
    rw [hm3.regs .X4 (.ptr 0 24) rfl]
    rfl
  have ek5 : st3.data.regs.X5.toNat = 4 := by
    rw [← UInt64.toNat_toBitVec, show st3.data.regs.X5.toBitVec = 4#64 from hm3.regs .X5 (.lit 4) rfl]; rfl
  have hat := Fr.at_ c f4 (fun _ hq ↦ c.not_rc_tstate hq)
  have scpre : SumcheckPlainPre a s1 sh st3.data := by
    unfold SumcheckPlainPre SumcheckOk
    rw [ek0, ek1, ek2, ek3, ek4, ek5]
    exact ⟨f4.stackOk hS rfl le_sc, c.rcAt hat le_sc, ts4, c.tstateOk hat le_sc,
      by decide, by decide, c.outOk hat le_sc (o := 120) (n := 32) (by decide),
      c.outOk hat le_sc (o := 24) (n := 96) (by decide),
      apartLoc h (by decide) (by decide) (by decide), hclaim,
      c.outOk hat le_sc (o := 528) (n := 24) (by decide),
      apartLoc h (by decide) (by decide) (by decide), apartLoc h (by decide) (by decide) (by decide)⟩
  have widen {o n : Nat} (hlo : 24 ≤ o) (hhi : o + n ≤ 552) {q : BitVec 64}
      (hq : InRange (loc m0 o) n q) : InRange (loc m0 24) 528 q := by
    have b := base_toNat (m0 := m0) (F := 672) hF
    have lt := m0.regs.SP.toNat_lt
    have v (j : Nat) (hj : j ≤ 552) : (loc m0 j).toNat = (base m0 672).toNat + j :=
      NativeRustcVm.toNat_add_ofNat (by omega)
    rw [Sym.inRange_iff (by rw [v o (by omega)]; omega), v o (by omega)] at hq
    rw [Sym.inRange_iff (by rw [v 24 (by decide)]; omega), v 24 (by decide)]
    omega
  simp only [PcOk] at pc3
  refine Fr.callLocal (o := 24) (n := 528) (X := fun q ↦ InRange (loc m0 24) 528 q ∨ outsT m0 q)
    f4 hN le_sc keep_callee (by decide) (by decide) (fun _ hq ↦ tstate_not_frame c hq)
    (fun _ hq ↦ hq.elim .inr .inl) (hsc s1 sh) pc3 scpre ?_ fun m4 f5 hpost cs5 hs5 ↦ ?_
  · intro m' hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q hq ↦ ?_, hq.2.2⟩
    rw [ek0, ek1, ek2, ek4, ek5] at hq
    rcases hq with hq | hq | hq | hq | hq
    · exact .inr (.inl (widen (by decide) (by decide) hq))
    · exact .inr (.inl (widen (by decide) (by decide) hq))
    · exact .inr (.inl (widen (by decide) (by decide) hq))
    · exact .inr (.inr hq)
    · exact .inl hq
  have hout := hpost.1
  rw [ek0, ek1, ek3, ek4, ek5] at hout
  obtain ⟨hopt, hslots, hnext⟩ := hout
  have r5 := r4.call cs5
  have e25'' : (m4.regs.getXReg .X25).toBitVec = loc m0 24 := by rw [cs5 .X25 rfl, e25', e25]
  have sh5 := keepLocal h f4 le_sc hs5 (by decide) (by simp [NativeRustcVm.length_ewBytes])
    (by simp [NativeRustcVm.length_ewBytes]) sh4
  refine Fr.runBlock hS N_ge rfl f5 (b4_in_code.trans hp.1 (by simp [b4])) run_b4 rfl rfl
    (by decide) (by decide) fun st4 f6 hd4 hm4 pc4 ↦ ?_
  have r6 := r5.block hm4 (by decide)
  simp only [PcOk, tag_bit hopt] at pc4
  cases hsc' : (sumcheckPlain sh 3 4).run s1 with
  | none =>
    simp only [hsc', Option.map_none, Option.isNone_none, ↓reduceIte] at pc4
    exact at_pc (pc4.trans (hp.label label_10_at)) (none18 hp h
      (Bus.Fr.mono f6 fun q hq ↦ outsP_all q (outsT_P q hq)) r6.x19 (by rw [hmodel, hsc']; rfl))
  | some z =>
    obtain ⟨⟨sp, cl⟩, s2⟩ := z
    simp only [hsc', Option.map_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at pc4
    rw [hsc'] at hopt hnext
    have hsz : sp.size = 4 := by
      have h' := hsc'
      rw [← NativeRustcVm.Sumcheck.sumcheckFn_none] at h'
      exact sumcheckFn_size _ _ _ 4 h'
    have sh6 : EWAt st4.data.dmem (loc m0 0) sh := by rw [hd4]; exact sh5
    have sp6 : EWsAt st4.data.dmem (loc m0 24) sp.toList := by rw [hd4]; exact hslots sp cl s2 hsc'
    have cl6 : EWAt st4.data.dmem (loc m0 128) cl := by rw [hd4]; exact opt_ew hopt
    have ts6 : TStateAt st4.data.dmem m0.regs.X1.toBitVec a s2 := by rw [hd4]; exact hnext _ _ rfl
    have e25''' : (st4.data.regs.getXReg .X25).toBitVec = loc m0 24 := by
      rw [mov_reg hm4 rfl, e25'']
    refine at_pc pc4 ?_
    refine Fr.runBlock hS N_ge rfl f6 (b5_in_code.trans hp.1 (by simp [b5])) run_b5 rfl rfl
      (by decide) (by decide) fun st5 f7 hd5 hm5 pc5 ↦ ?_
    have r7 := r6.block hm5 (by decide)
    obtain ⟨cc0, cc1, cc2⟩ := loadLoc cl6
    have e28 : st5.data.regs.getXReg .X28 = cl.c0 :=
      UInt64.toBitVec_inj.mp ((hm5.regs .X28 _ rfl).trans cc0)
    have e27 : st5.data.regs.getXReg .X27 = cl.c1 :=
      UInt64.toBitVec_inj.mp ((hm5.regs .X27 _ rfl).trans cc1)
    have e26 : st5.data.regs.getXReg .X26 = cl.c2 :=
      UInt64.toBitVec_inj.mp ((hm5.regs .X26 _ rfl).trans cc2)
    have e25'''' := mov_reg hm5 (r := .X25) (r' := .X25) rfl
    refine rs_call h hrs f7 pc5 (hm5.regs .X0 _ rfl) ((Bus.mov_reg hm5 (r := .X1) (r' := .X24) rfl).trans r6.x24)
      (by rw [hd5]; exact ts6) fun m6 f8 ho6 hn6 cs6 hs6 ↦ ?_
    have r8 := r7.call cs6
    have sh8 := keepLocal h f7 le_rs hs6 (by decide) (by simp [NativeRustcVm.length_ewBytes])
      (by simp [NativeRustcVm.length_ewBytes]) (show EWAt st5.data.dmem (loc m0 0) sh by rw [hd5]; exact sh6)
    have sp8 : EWsAt m6.dmem (loc m0 24) sp.toList := by
      refine keepLocal h f7 le_rs hs6 (by decide) ?_ ?_ (show EWsAt st5.data.dmem (loc m0 24) sp.toList by rw [hd5]; exact sp6)
      · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsz]; decide
      · left
        rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsz]
    refine Fr.runBlock hS N_ge rfl f8 (b6_in_code.trans hp.1 (by simp [b6])) run_b6 rfl rfl
      (by decide) (by decide) fun st6 f9 hd6 hm6 pc6 ↦ ?_
    have r9 := r8.block hm6 (by decide)
    simp only [PcOk, tag_bit ho6] at pc6
    cases hv : readScalar.run s2 with
    | none =>
      simp only [hv, Option.map_none, Option.isNone_none, ↓reduceIte] at pc6
      exact at_pc (pc6.trans (hp.label label_10_at)) (none18 hp h
        (Bus.Fr.mono f9 fun q hq ↦ outsP_all q (outsT_P q hq)) r9.x19
        (by rw [hmodel, hsc']; simp only [Option.bind_some]; rw [hv]; rfl))
    | some z =>
      obtain ⟨v, s3⟩ := z
      simp only [hv, Option.map_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at pc6
      rw [hv] at ho6 hn6
      refine at_pc pc6 (cont (claim := cl) (value := v) (s3 := s3) f9 r9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsz ?_ ?_)
      · rw [mov_reg hm6 rfl, cs6 .X25 rfl, e25'''', e25''']
      · rw [mov_reg hm6 rfl, cs6 .X28 rfl, e28]
      · rw [mov_reg hm6 rfl, cs6 .X27 rfl, e27]
      · rw [mov_reg hm6 rfl, cs6 .X26 rfl, e26]
      · rw [hd6]; exact sh8
      · rw [hd6]; exact opt_ew ho6
      · rw [hd6]; exact sp8
      · rw [hd6]; exact hn6 _ _ rfl
      · rw [hmodel, hsc']; simp only [Option.bind_some]; rw [hv]; rfl
end
end NativeRustcVmArm.Bus.BytecodeShare
