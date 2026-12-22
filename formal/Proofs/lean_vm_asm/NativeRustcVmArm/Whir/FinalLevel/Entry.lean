module

public import NativeVm.Math.Whir.Roots
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import NativeRustcVmArm.Whir.FinalLevel.Keep
public import NativeRustcVm.Sumcheck.RoundPoly

/-! Save the incoming registers, clear the folded lane, and read exactly `2 ^ μ` elements. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVm (WordAt)

public section

theorem lslv_one {x : BitVec 64} (hx : x.toNat < 64) :
    (BinOp.apply .lslv .W64 (BitVec.ofNat 64 1) x).toNat = 2 ^ x.toNat := by
  sym_simp
  rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hx]
  simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by native_decide) hx)


variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {m0 : MachineData} {k : Nat}

abbrev ArgAt (m0 st : MachineData) :=
  NativeRustcVm.wordOf st.dmem m0.regs.SP.toBitVec = whirStackArg m0 0

abbrev Setup (m0 st : MachineData) :=
  st.regs.X25 = m0.regs.X4 ∧ st.regs.X26 = m0.regs.X3 ∧ st.regs.X27 = m0.regs.X2

theorem Ctx.arg_keep (c : Ctx a s0 level ba b w m0) {d d' : Mem 64}
    (hs : SameOutside d d' (fun q ↦ Ctx.Stk m0 q ∨ InRange (tA m0) tstateBytes q))
    (ha : NativeRustcVm.wordOf d m0.regs.SP.toBitVec = whirStackArg m0 0) :
    NativeRustcVm.wordOf d' m0.regs.SP.toBitVec = whirStackArg m0 0 := by
  rw [← ha]
  refine NativeRustcVm.wordOf_congr fun j hj ↦ hs _ ?_
  intro hw
  rcases hw with hw | hw
  · have hsp := base_toNat (m0 := m0) c.hN
    refine NativeRustcVm.Apart.not_inRange_add ?_ c.arg.2 (base_noWrap c.hN) hj hw
    unfold NativeRustcVm.Apart
    right
    change (base m0 finalLevelStack).toNat + finalLevelStack ≤ m0.regs.SP.toNat
    rw [hsp]
    have := c.hN
    omega
  · exact NativeRustcVm.Apart.not_inRange_add c.arg_t c.arg.2 c.tnw hj hw

private theorem guard (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset)) (hf : FFr m0 st.data)
    (h19 : st.data.regs.X19 = m0.regs.X5)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b3Offset) → FFr m0 st'.data →
      st'.data.dmem = st.data.dmem →
      (∀ r, st'.data.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hmu := c.mu5
  refine c.fblock hp b1_in_code (by simp [b1]) run_b1 rfl rfl hpc hf
    fun st1 _ hpc1 hf1 hd1 hk1 ↦ ?_
  simp only [PcOk] at hpc1
  have hcmp1 : ((Sym.reg .X19).eval (fenv m0 st.data [])).toNat ≤ 63 := by
    change st.data.regs.X19.toBitVec.toNat ≤ 63
    rw [h19, UInt64.toNat_toBitVec]
    exact Nat.le_trans hmu (by native_decide)
  rw [above_false (by native_decide) hcmp1] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b1_next] at hpc1
  refine c.fblock hp b2_in_code (by simp [b2]) run_b2 rfl rfl hpc1 hf1
    fun st2 _ hpc2 hf2 hd2 hk2 ↦ ?_
  simp only [PcOk] at hpc2
  have hcmp2 : ((Sym.reg .X19).eval (fenv m0 st1.data [])).toNat ≤ 5 := by
    change (st1.data.regs.getXReg .X19).toBitVec.toNat ≤ 5
    rw [hk1 .X19 rfl, show st.data.regs.getXReg .X19 = st.data.regs.X19 from rfl, h19, UInt64.toNat_toBitVec]
    exact hmu
  rw [above_false (by native_decide) hcmp2] at hpc2
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b2_next] at hpc2
  exact cont st2 hpc2 hf2 (hd2.trans hd1) fun r ↦
    (hk2 r (by cases r <;> rfl)).trans (hk1 r (by cases r <;> rfl))

private theorem readFolded (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hrsc : ∀ a s, Spec (label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset)) (hf : FFr m0 st.data)
    (h19 : st.data.regs.X19 = m0.regs.X5) (h21 : st.data.regs.X21 = m0.regs.X7)
    (h22 : st.data.regs.X22 = m0.regs.X6) (h23 : st.data.regs.X23 = m0.regs.X1)
    (h24 : st.data.regs.X24 = m0.regs.X0) (hsetup : Setup m0 st.data)
    (ha : ArgAt m0 st.data) (hal : Ctx.AlphaAt m0 st.data.dmem w) (hts : TStateAt st.data.dmem (tA m0) a s0)
    (cont : ∀ st' folded s1, st'.pc = Host.addrOf (k + b5Offset) → Live m0 st'.data folded →
      Setup m0 st'.data → ArgAt m0 st'.data → Ctx.AlphaAt m0 st'.data.dmem w →
      TStateAt st'.data.dmem (tA m0) a s1 → s1.roots = s0.roots →
      runF s0 level b w m0 = (C1 m0.regs.X1.toNat level (mu m0) m0.regs.X6.toNat b w
        (rounds m0 w) folded).run s1 → Eventually (step1 Host.exe) (Goal a s0 level b w m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  refine c.fblock hp b3_in_code (by simp [b3]) run_b3 rfl rfl hpc hf
    fun st3 hm3 hpc3 hf3 hd3 hk3 ↦ ?_
  rw [Nat.add_assoc, b3_next] at hpc3
  have x0 : st3.data.regs.X0.toBitVec = tA m0 :=
    (reg_val hm3 (r := .X0) (v := .reg .X24) rfl).trans (congrArg UInt64.toBitVec h24)
  have x1 : st3.data.regs.X1.toBitVec = loc m0 32 := reg_val hm3 (r := .X1) (v := .ptr 0 32) rfl
  have hpow : ((Sym.bin .lslv .W64 (.lit 1) (.reg .X19)).eval (fenv m0 st.data [])).toNat = 2 ^ mu m0 := by
    change (BinOp.apply .lslv .W64 1 st.data.regs.X19.toBitVec).toNat = _
    rw [h19]
    exact lslv_one (x := m0.regs.X5.toBitVec) (by rw [UInt64.toNat_toBitVec]; exact c.mu5.trans_lt (by native_decide))
  have x2 : st3.data.regs.X2.toNat = 2 ^ mu m0 := by
    rw [← UInt64.toNat_toBitVec, show st3.data.regs.X2.toBitVec = _ from reg_val hm3 (r := .X2) rfl]
    exact hpow
  have x20 : st3.data.regs.X20.toNat = 2 ^ mu m0 := by
    rw [← UInt64.toNat_toBitVec, show st3.data.regs.X20.toBitVec = _ from reg_val hm3 (r := .X20) rfl]
    exact hpow
  have hle : frameBytes + readScalarsStack ≤ finalLevelStack := by native_decide
  have hcap := c.foldedCap
  have hn : 32 + 24 * 2 ^ mu m0 ≤ savedOff := by unfold savedOff; omega
  have hread : ReadScalarsPre a s0 st3.data := by
    refine ⟨c.stackOk' hf3 hle, c.rcAt' hf3 hle, ?_, ?_, ?_⟩
    · simpa only [x0, hd3] using hts
    · simpa only [x0] using c.tstateOk' hf3 hle
    · rw [x0, x1, x2]
      exact c.localOk' hf3 hle (Nat.le_trans hn (by native_decide))
  have hso : ∀ m', ReadScalarsPost a s0 st3.data m' → SameOutside st3.data.dmem m'.dmem fun q ↦
      InRange (stackBelow st3.data readScalarsStack) readScalarsStack q ∨
      InRange (loc m0 32) (24 * 2 ^ mu m0) q ∨ InRange (tA m0) tstateBytes q := fun _ hq ↦
    NativeRustcVm.SameOutside.mono hq.2.2.2.1 fun _ h ↦ by
      rw [x0, x1, x2] at h
      rcases h with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl h
  refine c.call hf3 hle hn (hrsc a s0) hpc3 hread (fun m' hq ↦
    ⟨NativeRustcVm.SameOutside.mono (hso m' hq) (fun _ h ↦ h.imp id (Or.imp id Or.inr)), hq.2.2.2.2⟩)
    fun m4 hf4 hq hcs ↦ ?_
  have hs4 : SameOutside st3.data.dmem m4.dmem (fun q ↦ Ctx.Stk m0 q ∨ InRange (tA m0) tstateBytes q) :=
    NativeRustcVm.SameOutside.mono (hso m4 hq) fun _ h ↦ by
      rcases h with h | h | h
      · exact .inl (c.in_stack hf3 hle (lo := 32) (n := 24 * 2 ^ mu m0) (Nat.le_trans hn (by native_decide)) (.inl h))
      · exact .inl (c.in_stack hf3 hle (Nat.le_trans hn (by native_decide)) (.inr h))
      · exact .inr h
  have ha4 : ArgAt m0 m4 := c.arg_keep hs4 (by simpa only [ArgAt, hd3] using ha)
  have hal4 := c.alpha_keep (NativeRustcVm.SameOutside.mono hs4
    fun _ h ↦ h.imp id Or.inr) (by simpa only [hd3] using hal)
  obtain ⟨h0, hxs, hnext, -, -⟩ := hq
  rw [x2] at h0 hxs hnext
  rw [x1] at hxs
  rw [x0] at hnext
  refine c.fblock hp b4_in_code (by simp [b4]) run_b4 rfl rfl rfl hf4
    fun st4 _ hpc4 hf4' hd4 hk4 ↦ ?_
  simp only [PcOk] at hpc4
  rw [cbz_ok (show (fenv m0 m4 []).regs .X0 = _ from congrArg UInt64.toBitVec h0)] at hpc4
  cases hr : (readScalars (2 ^ mu m0)).run s0 with
  | none =>
    simp only [hr, Option.isSome_none, Bool.not_false, ↓reduceIte, hp.label label_26_at] at hpc4
    have he : runF s0 level b w m0 = none := by
      rw [runF, finalLevelM_eq]; exact run_bind_none hr
    exact exit3 hp c hpc4 hf4'
      (by rw [show st4.data.regs.X0 = m4.regs.X0 from hk4 .X0 rfl, h0, hr, he]; rfl)
      (by rw [he]; intro _ _ he; cases he)
  | some p =>
    obtain ⟨folded, s1⟩ := p
    simp only [hr, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.add_assoc, b4_next] at hpc4
    have kc (r : XReg) (h : calleeSaved r = true) : st4.data.regs.getXReg r = st3.data.regs.getXReg r :=
      (hk4 r (by cases r <;> rfl)).trans (hcs r h)
    have kr (r : XReg) (h : calleeSaved r = true) (h' : (after b3 fS).reg r = some (.reg r)) :
        st4.data.regs.getXReg r = st.data.regs.getXReg r := (kc r h).trans (hk3 r h')
    have hl : Live m0 st4.data folded :=
      ⟨⟨hf4', (kr .X19 rfl rfl).trans h19, (congrArg UInt64.toNat (kc .X20 rfl)).trans x20,
        (kr .X21 rfl rfl).trans h21, (kr .X22 rfl rfl).trans h22, (kr .X23 rfl rfl).trans h23,
        (kr .X24 rfl rfl).trans h24⟩, NativeRustcVm.Sumcheck.readScalars_size hr,
        by rw [hd4]; exact hxs folded s1 hr⟩
    exact cont st4 folded s1 hpc4 hl
      ⟨(kr .X25 rfl rfl).trans hsetup.1, (kr .X26 rfl rfl).trans hsetup.2.1,
        (kr .X27 rfl rfl).trans hsetup.2.2⟩ (by simpa only [ArgAt, hd4] using ha4)
      (by simpa only [hd4] using hal4)
      (by rw [hd4]; exact hnext folded s1 hr) ((NativeVm.Math.KeepsRoots.readScalars _).keeps s0 _ s1 hr)
      (by rw [runF, finalLevelM_eq]; exact run_bind_some hr)

theorem entry (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hmemset : Spec (label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrsc : ∀ a s, Spec (label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (cont : ∀ st' folded s1, st'.pc = Host.addrOf (k + b5Offset) → Live m0 st'.data folded →
      Setup m0 st'.data → ArgAt m0 st'.data → Ctx.AlphaAt m0 st'.data.dmem w →
      TStateAt st'.data.dmem (tA m0) a s1 → s1.roots = s0.roots →
      runF s0 level b w m0 = (C1 m0.regs.X1.toNat level (mu m0) m0.regs.X6.toNat b w
        (rounds m0 w) folded).run s1 → Eventually (step1 Host.exe) (Goal a s0 level b w m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hwf : (fenv m0 m0 []).WF :=
    Env.wf_of ⟨⟨frame_mapped c.stack (by native_decide), base_noWrap (Nat.le_trans (by native_decide) c.hN)⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm : Match (fenv m0 m0 []) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ c.aligned, trivial⟩
      (by simp [Sym.eval, base_add_eq]) trivial trivial trivial trivial
  refine exec_then (inf hp b0_in_code (by simp [b0])) run_b0 hwf hm fun st0 hm0 hpc0 ↦ ?_
  rw [Nat.add_assoc, b0_next] at hpc0
  have hmem : ∀ wr ∈ (after b0 entryS).mem, wr.r = 0 ∧ wr.off + wr.n ≤ frameBytes := by native_decide
  have hf0 : FFr m0 st0.data := Fr.ofPrologue c.hN (by native_decide) hm0 hwf rfl (by native_decide) slots_le hmem
    (fun _ h ↦ by cases h)
  have ht0 := c.ts_block hm0 hwf hmem c.ts0
  have harg : ArgAt m0 m0 := by
    unfold ArgAt whirStackArg
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
  have ha0 : ArgAt m0 st0.data := c.arg_keep (NativeRustcVm.SameOutside.mono (c.blk_stk hm0 hwf hmem)
    fun _ h ↦ Or.inl h) harg
  have x0 : st0.data.regs.X0.toBitVec = loc m0 32 := reg_val hm0 (r := .X0) (v := .ptr 0 32) rfl
  have x2 : st0.data.regs.X2.toNat = 768 := congrArg UInt64.toNat (reg_of hm0 (r := .X2) (v := .lit 768) rfl rfl)
  have hms : MemsetPre st0.data := by
    unfold MemsetPre; rw [x0, x2]
    exact (c.locIn hf0 (N' := 0) (o := 32) (n := 768) (by native_decide) (by native_decide)).1
  have hso : ∀ m', MemsetPost st0.data m' → SameOutside st0.data.dmem m'.dmem (InRange (loc m0 32) 768) :=
    fun _ hg ↦ by simpa only [x0, x2] using hg.2.2.1
  refine c.call hf0 (N' := 0) (lo := 32) (n := 768) (by native_decide) (by native_decide) hmemset hpc0 hms
    (fun m hg ↦ ⟨NativeRustcVm.SameOutside.mono (hso m hg) fun _ h ↦ Or.inr (Or.inl h), hg.2.2.2⟩)
    fun m1 hf1 hg hc ↦ ?_
  have hstk := c.call_stk hf0 (N' := 0) (lo := 32) (n := 768) (by native_decide) (by native_decide)
    (NativeRustcVm.SameOutside.mono (hso m1 hg) fun _ h ↦ Or.inr h)
  have harg1 := c.arg_keep (NativeRustcVm.SameOutside.mono hstk fun _ h ↦ Or.inl h) ha0
  have hal0 := c.alpha_keep (NativeRustcVm.SameOutside.mono (c.blk_stk hm0 hwf hmem)
    fun _ h ↦ Or.inl h) c.wa.alphas
  have hal1 := c.alpha_keep (NativeRustcVm.SameOutside.mono hstk fun _ h ↦ Or.inl h) hal0
  have ht1 := c.ts_stk hg.2.2.2.2.2 hstk ht0
  have orig (r r' : XReg) (hr : calleeSaved r = true) (hs : (after b0 entryS).reg r = some (.reg r')) :
      m1.regs.getXReg r = m0.regs.getXReg r' := (hc r hr).trans (reg_of hm0 hs rfl)
  refine guard hp c rfl hf1 (orig .X19 .X5 rfl rfl) fun st3 hpc3 hf3 hd3 keep ↦ ?_
  have old (r r' : XReg) (hr : calleeSaved r = true) (hs : (after b0 entryS).reg r = some (.reg r')) :
      st3.data.regs.getXReg r = m0.regs.getXReg r' := (keep r).trans (orig r r' hr hs)
  exact readFolded hp c hrsc hpc3 hf3 (old .X19 .X5 rfl rfl) (old .X21 .X7 rfl rfl) (old .X22 .X6 rfl rfl)
    (old .X23 .X1 rfl rfl) (old .X24 .X0 rfl rfl) ⟨old .X25 .X4 rfl rfl, old .X26 .X3 rfl rfl,
      old .X27 .X2 rfl rfl⟩ (by simpa only [ArgAt, hd3] using harg1)
      (by simpa only [hd3] using hal1) (by simpa only [hd3] using ht1) cont

end

end NativeRustcVmArm.Whir.FinalLevel
