module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Calls
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWSquare.Names
public import NativeRustcVmArm.Rodata.Items.Small

/-! Squeeze directly from the transcript, with no grind, and lift the first challenge to the cubic field. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVm (Region EWAt WordAt)
open NativeRustcVm.Transcript (TStateAt spongeBytes tstateBytes)

public section

variable [Host] {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

/-- The sponge is the first field of the `TState`, so the native squeeze updates only that field. -/
theorem squeeze_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    {s₁ : TState} (ht : TStateAt st.data.dmem (tA m0) a s₁)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre s₁.sponge) (SqueezePost s₁.sponge))
    {o : Nat} (hon : o + 24 ≤ localBytes) {next : Int64}
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel ∧ retOf st.data = next)
    (hx : st.data.regs.X0.toBitVec = loc m0 o) (hh : st.data.regs.X1.toBitVec = tA m0)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → EWAt m'.dmem (loc m0 o) (sqS s₁).1 →
      TStateAt m'.dmem (tA m0) a (sqS s₁).2 →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data squeezeStack) squeezeStack q ∨
        InRange (loc m0 o) 24 q ∨ InRange (tA m0) spongeBytes q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have cx := ctx h
  have ha := hb.at_ h
  have he : frameBytes + squeezeStack ≤ verifyLayerStack := by native_decide
  have hf : o + 24 ≤ frameBytes := hon.trans (by native_decide)
  have ho := cx.outOk ha he hf
  have hsle : spongeBytes ≤ tstateBytes := by native_decide
  have pre : SqueezePre s₁.sponge st.data := by
    unfold SqueezePre
    rw [hx, hh]
    exact ⟨cx.stackOk ha he, cx.rcAt ha he, cx.spongeOk ha he, ht.sponge, ho.1, ho.2.1,
      NativeRustcVm.Apart.mono_right ho.2.2.1 (Nat.le_refl _) (by omega), ho.2.2.2.2.1, ho.2.2.2.2.2⟩
  refine call_foot h hb he hon
    (X := fun q ↦ InRange (loc m0 o) 24 q ∨ InRange (tA m0) spongeBytes q) ?_ hs hpc pre
    (fun m' hp ↦ ⟨?_, hp.2.2.2⟩) fun m' hb' hp hg hm ↦ ?_
  · intro q hq
    rcases hq with hq | hq
    · exact .inr hq
    · exact .inl (.inl (NativeRustcVm.InRange.mono hq
        (NativeRustcVm.NoWrap.mono ht.footprint.1.2 hsle) ht.footprint.1.2 (Nat.le_refl _) (by omega)))
  · have hm := hp.2.2.1
    rw [hx, hh] at hm
    exact NativeRustcVm.SameOutside.mono hm fun _ hw ↦ hw.elim (fun h' ↦ .inr (.inl h'))
      fun h' ↦ h'.elim (fun h'' ↦ .inr (.inr h'')) Or.inl
  · obtain ⟨hout, hsp, -, hsv⟩ := hp
    rw [hx] at hout
    rw [hh] at hsp
    refine cont m' hb' hout (ht.with_sponge
      (R := fun q ↦ InRange (loc m0 o) 24 q ∨ InRange (stackBelow st.data squeezeStack) squeezeStack q)
      hsv.2.2 ?_ ?_ hsp) hg hm
    · intro q hq
      rcases hq with hq | hq
      · exact Bus.Gkr.frame_not_tstate cx
          (range_sub (cx.noWrap_fr) (show o + 24 ≤ frameBytes from hf) hq)
      · have hk := cx.tstateOk ha he
        have hn := Bus.stack_noWrap (cx.stackOk ha he)
        exact ⟨NativeRustcVm.Apart.not_inRange hk.1.symm hn ht.footprint.1.2 hq,
          NativeRustcVm.Apart.not_inRange hk.2.1.symm hn ht.footprint.2.1.2 hq⟩
    · refine NativeRustcVm.SameOutside.mono hm fun q hq ↦ ?_
      rcases hq with hq | hq | hq
      · exact .inr (.inr hq)
      · exact .inr (.inl hq)
      · obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
        exact .inl ⟨i, hi.trans_le hsle, hi, rfl⟩

/-- Square the cubic challenge in its native return slot. -/
theorem square_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    {o i : Nat} (hon : o + 24 ≤ localBytes) (hin : i + 24 ≤ frameBytes) {next : Int64}
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel ∧ retOf st.data = next)
    (hx : st.data.regs.X0.toBitVec = loc m0 o) (hi : st.data.regs.X1.toBitVec = loc m0 i)
    {x : EW} (h1 : EWAt st.data.dmem (loc m0 i) x) {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → EWAt m'.dmem (loc m0 o) x.square →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem m'.dmem →
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data ewSquareStack) ewSquareStack q ∨
        InRange (loc m0 o) 24 q) → Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have cx := ctx h
  have ha := hb.at_ h
  have he : frameBytes + ewSquareStack ≤ verifyLayerStack := by native_decide
  have ho := cx.outOk ha he (hon.trans (by native_decide))
  have hu := cx.outOk ha he hin
  have pre : EWSquarePre st.data := by
    unfold EWSquarePre
    rw [hx, hi]
    exact ⟨cx.stackOk ha he, ⟨ho.1, ho.2.1⟩, ho.2.2.2.2.1, ⟨hu.1, hu.2.1⟩, hu.2.2.2.2.1⟩
  refine call_foot h hb he hon (fun _ hw ↦ .inr hw) hs hpc pre (fun m' hp ↦ ⟨?_, hp.2.2⟩)
    fun m' hb' hp hg hm ↦ ?_
  · have hm := hp.2.1
    unfold Changes at hm
    rw [hx] at hm
    exact NativeRustcVm.SameOutside.mono hm fun _ hw ↦ hw.symm
  · have hp' : EWAt st.data.dmem st.data.regs.X1.toBitVec x := hi.symm ▸ h1
    have hw := hp.1 x hp'
    rw [hx] at hw
    exact cont m' hb' hw hg hp.2.2.2.2 hm

open NativeRustcVmArm.Vm.VerifyLayer

omit [Host] in
private theorem load_local {m0 m : MachineData} {o : Nat} {x : UInt64}
    (hx : WordAt m.dmem (loc m0 o) x) :
    (Env.ofMachine m [(base m0 frameBytes, frameBytes)]).load 0 o 8 = x.toBitVec :=
  load_word hx

omit [Host] in
private theorem eor64 (x y : BitVec 64) : BinOp.eor.apply .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, Sym.low_W64]
  rfl

omit [Host] in
private theorem lifted_limbs (x y : EW) :
    ((x + y + EW.ofNat (2 ^ 61)).c0 = x.c0 ^^^ y.c0 ^^^ (2305843009213693952 : UInt64)) ∧
    ((x + y + EW.ofNat (2 ^ 61)).c1 = x.c1 ^^^ y.c1) ∧
    ((x + y + EW.ofNat (2 ^ 61)).c2 = x.c2 ^^^ y.c2) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [show (x + y + EW.ofNat (2 ^ 61)).c1 = (x.c1 ^^^ y.c1) ^^^ 0 from rfl,
    show (x + y + EW.ofNat (2 ^ 61)).c2 = (x.c2 ^^^ y.c2) ^^^ 0 from rfl, UInt64.xor_zero]


/-- The first squeeze, square, and multiplication by the fixed inverse generator. -/
theorem challenge_run {k : Nat} (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hs : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp))
    (hsq : Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b30Offset)) (hb : Body m0 st.data)
    {s₁ : TState} (ht : TStateAt st.data.dmem (tA m0) a s₁) (hw : WordAt st.data.dmem (loc m0 56) m0.regs.X0)
    (cont : ∀ m', Body m0 m' → EWAt m'.dmem (loc m0 3712) (layerS s₁) →
      TStateAt m'.dmem (tA m0) a (sqS s₁).2 →
      (m'.regs.getXReg .X20).toBitVec = tA m0 →
      (∀ r ∈ ([.X25, .X27, .X29] : List XReg), m'.regs.getXReg r = st.data.regs.getXReg r) →
      NativeRustcVm.Layout.Same st.data.dmem m'.dmem (loc m0 0) 1232 →
      BeforeLocal m0 st.data.dmem m'.dmem →
      Eventually (step1 Host.exe) (Goal a s c m0) ⟨m', Host.addrOf (k + b33Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  refine block h hb (blk hp b30_in_code (by simp [b30])) e30 hpc rfl (by native_decide)
    fun st1 hb1 hm1 hc1 ↦ ?_
  have ht1 : TStateAt st1.data.dmem (tA m0) a s₁ :=
    (hm1.dmem_eq (wf_fr h hb) rfl).symm ▸ ht
  have t1 : st1.data.regs.X1.toBitVec = tA m0 := (hm1.regs .X1 _ rfl).trans (load_local hw)
  have ho1 : st1.data.regs.X0.toBitVec = loc m0 3688 := hm1.regs .X0 (.ptr 0 3688) rfl
  refine squeeze_call h hb1 ht1 (hs s₁.sponge) (o := 3688) (by native_decide)
    (next := Host.addrOf (k + b31Offset)) (by simpa only [PcOk, Nat.add_assoc, b30_next] using hc1)
    ho1 t1 fun m2 hb2 hch ht2 hs2 hm2mem ↦ ?_
  refine block h hb2 (blk hp b31_in_code (by simp [b31])) e31 rfl rfl (by native_decide)
    fun st2 hb3 hm2 hc2 ↦ ?_
  have hd2 : st2.data.dmem = m2.dmem := hm2.dmem_eq (wf_fr h hb2) rfl
  have ho2 : st2.data.regs.X0.toBitVec = loc m0 2824 := hm2.regs .X0 (.ptr 0 2824) rfl
  have hi2 : st2.data.regs.X1.toBitVec = loc m0 3688 := hm2.regs .X1 (.ptr 0 3688) rfl
  refine square_call h hb3 hsq (o := 2824) (i := 3688) (by native_decide) (by native_decide)
    (next := Host.addrOf (k + b32Offset)) (by simpa only [PcOk, Nat.add_assoc, b31_next] using hc2)
    ho2 hi2 (hd2.symm ▸ hch) fun m3 hb4 hsq' hs3reg hk3 hs3 ↦ ?_
  have ht3 := keep_ts_local h hb3 (N := ewSquareStack) (o := 2824) (n := 24)
    (by native_decide) (by native_decide) hk3 hs3 (hd2.symm ▸ ht2)
  have hch3 : EWAt m3.dmem (loc m0 3688) (sqS s₁).1 :=
    keep_local h hb3 (N := ewSquareStack) (o := 3688) (by native_decide) hs3
      (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (fun i hi ↦ Bus.Gkr.not_loc (m0 := m0) (F := frameBytes)
        (bounds_frame.trans h.1.2.1) (show 2824 + 24 ≤ frameBytes by native_decide)
        (by rw [NativeRustcVm.length_ewBytes] at hi; unfold frameBytes; omega) (by omega))
      (hd2.symm ▸ hch)
  refine block h hb4 (blk hp b32_in_code (by simp [b32])) e32 rfl rfl (by native_decide)
    fun st3 hb5 hm3 hc3 ↦ ?_
  have ld (o : Nat) (w : UInt64) (hw' : WordAt m3.dmem (loc m0 o) w) :
      (Env.ofMachine m3 [(base m0 frameBytes, frameBytes)]).load 0 o 8 = w.toBitVec := load_local hw'
  rw [NativeRustcVm.ewAt_iff] at hch3 hsq'
  have nc0 := ld 3688 _ hch3.1
  have nc1 := ld 3696 _ (by simpa only [loc, NativeRustcVm.addr_add_add] using hch3.2.1)
  have nc2 := ld 3704 _ (by simpa only [loc, NativeRustcVm.addr_add_add] using hch3.2.2)
  have sq0 := ld 2824 _ hsq'.1
  have sq1 := ld 2832 _ (by simpa only [loc, NativeRustcVm.addr_add_add] using hsq'.2.1)
  have sq2 := ld 2840 _ (by simpa only [loc, NativeRustcVm.addr_add_add] using hsq'.2.2)
  have hplus : EWAt st3.data.dmem (loc m0 2824)
      ((sqS s₁).1.square + (sqS s₁).1 + EW.ofNat (2 ^ 61)) := by
    rw [NativeRustcVm.ewAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hw' := Bus.wordAt_write hm3 (r := 0) (o := 2824) (sz := frameBytes) rfl (by native_decide)
        (v := .bin .eor .W64 (.bin .eor .W64 (.load 0 3688 8) (.load 0 2824 8)) (.lit (2 ^ 61)))
        (by native_decide)
      rw [(lifted_limbs (sqS s₁).1.square (sqS s₁).1).1]
      have hLit : UInt64.ofBitVec (BitVec.ofNat 64 (2 ^ 61)) = 2305843009213693952 := rfl
      simpa only [Sym.eval, eor64, sq0, nc0, UInt64.ofBitVec_xor, UInt64.ofBitVec_toBitVec,
        UInt64.xor_comm (sqS s₁).1.c0, hLit] using hw'
    · have hw' := Bus.wordAt_write hm3 (r := 0) (o := 2832) (sz := frameBytes) rfl (by native_decide)
        (v := .bin .eor .W64 (.load 0 2832 8) (.load 0 3696 8)) (by native_decide)
      rw [(lifted_limbs (sqS s₁).1.square (sqS s₁).1).2.1]
      simpa only [loc, NativeRustcVm.addr_add_add, Sym.eval, eor64, sq1, nc1,
        UInt64.ofBitVec_xor, UInt64.ofBitVec_toBitVec] using hw'
    · have hw' := Bus.wordAt_write hm3 (r := 0) (o := 2840) (sz := frameBytes) rfl (by native_decide)
        (v := .bin .eor .W64 (.load 0 2840 8) (.load 0 3704 8)) (by native_decide)
      rw [(lifted_limbs (sqS s₁).1.square (sqS s₁).1).2.2]
      simpa only [loc, NativeRustcVm.addr_add_add, Sym.eval, eor64, sq2, nc2,
        UInt64.ofBitVec_xor, UInt64.ofBitVec_toBitVec] using hw'
  have hy : st3.data.regs.X2.toBitVec = yInvRegion.addr := hm3.regs .X2 _ rfl
  have ho : st3.data.regs.X1.toBitVec = loc m0 2824 := hm3.regs .X1 (.ptr 0 2824) rfl
  have hyAt : EWAt st3.data.dmem yInvRegion.addr ⟨1, 0, 1⟩ :=
    keep_ro h hb5 (r := yInvRegion) (by simp) (Nat.le_refl _) h.2.2.2.2.1.2
  have hyN : NoWrap yInvRegion.addr 24 := (ro_ok h (r := yInvRegion) (by simp)).2
  have he : frameBytes + ewMulStack ≤ verifyLayerStack := by native_decide
  have hloc := (ctx h).outOk (hb5.at_ h) he (show 2824 + 24 ≤ frameBytes by native_decide)
  have hyS : OffStack st3.data yInvRegion.addr 24 ewMulStack :=
    (ctx h).apart (hb5.at_ h) he (ro_stack h (r := yInvRegion) (by simp))
  have ht4 : TStateAt st3.data.dmem (tA m0) a (sqS s₁).2 := by
    exact ht3.frame (hm3.kept (wf_fr h hb4)) (fun _ hw' ↦ Bus.Gkr.frame_not_tstate (ctx h) hw')
      (NativeRustcVm.SameOutside.mono (hm3.sameOutside (wf_fr h hb4)) fun _ hw' ↦
        Bus.Written.inRange (r := 0) rfl (Bus.frame_mapped h.1 bounds_frame).2 (by native_decide) hw')
  have ho3 : st3.data.regs.X0.toBitVec = loc m0 3712 := hm3.regs .X0 (.ptr 0 3712) rfl
  refine mul_call h hb5 hmul (o := 3712) (by native_decide)
    (next := Host.addrOf (k + b33Offset)) (by simpa only [PcOk, Nat.add_assoc, b32_next] using hc3)
    ho3 (ho.symm ▸ hplus) (hy.symm ▸ hyAt)
    (ho.symm ▸ hloc.2.1) (ho.symm ▸ hloc.2.2.2.2.1) (hy.symm ▸ hyN) (hy.symm ▸ hyS)
    fun m4 hb6 hs4 hs4reg hk4 hm4 ↦ ?_
  have hregs (r : XReg) (hca : calleeSaved r = true)
      (h_2 : st2.data.regs.getXReg r = m2.regs.getXReg r)
      (h_3 : st3.data.regs.getXReg r = m3.regs.getXReg r) :
      m4.regs.getXReg r = st1.data.regs.getXReg r :=
    (hs4reg r hca).trans (h_3.trans ((hs3reg r hca).trans (h_2.trans (hs2 r hca))))
  have h20 := hregs .X20 rfl (Bus.Gkr.reg_of hm2 rfl) (Bus.Gkr.reg_of hm3 rfl)
  have he20 : (m4.regs.getXReg .X20).toBitVec = tA m0 :=
    (congrArg UInt64.toBitVec h20).trans ((hm1.regs .X20 _ rfl).trans (load_local hw))
  have hmem2 : SameOutside st1.data.dmem m2.dmem (fun q ↦
      InRange (stackBelow st1.data squeezeStack) squeezeStack q ∨
        InRange (loc m0 3688) 24 q ∨ InRange (tA m0) tstateBytes q) := by
    refine NativeRustcVm.SameOutside.mono hm2mem fun _ hq ↦ ?_
    rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · have hle : spongeBytes ≤ tstateBytes := by native_decide
      have hn := (pre_ts h).footprint.1.2
      exact .inr (.inr (NativeRustcVm.InRange.mono hq (NativeRustcVm.NoWrap.mono hn hle) hn
        (Nat.le_refl _) (by omega)))
  have hmem3 : SameOutside st2.data.dmem m3.dmem (fun q ↦
      InRange (stackBelow st2.data ewSquareStack) ewSquareStack q ∨
        InRange (loc m0 2824) 24 q ∨ InRange (tA m0) tstateBytes q) :=
    NativeRustcVm.SameOutside.mono hs3 fun _ hq ↦ hq.elim Or.inl (fun hq ↦ .inr (.inl hq))
  have hmem4 : SameOutside st3.data.dmem m4.dmem (fun q ↦
      InRange (stackBelow st3.data ewMulStack) ewMulStack q ∨
        InRange (loc m0 3712) 24 q ∨ InRange (tA m0) tstateBytes q) :=
    NativeRustcVm.SameOutside.mono hm4 fun _ hq ↦ hq.elim Or.inl (fun hq ↦ .inr (.inl hq))
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (wf_fr h hb) rfl
  refine cont m4 hb6 hs4 (keep_ts_local h hb5 he (by native_decide) hk4 hm4 ht4) he20 ?_ ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      exact (hregs _ rfl (Bus.Gkr.reg_of hm2 rfl) (Bus.Gkr.reg_of hm3 rfl)).trans (Bus.Gkr.reg_of hm1 rfl)
  · rw [← hd1]
    have h₁ := local_same h hb1 (o := 0) (n := 1232) (by native_decide) (by native_decide) (by native_decide) (.inl (by native_decide)) hmem2
    have h₂ := local_same h hb3 (o := 0) (n := 1232) (by native_decide) (by native_decide) (by native_decide) (.inl (by native_decide)) hmem3
    have h₃ := local_same_block h hb4 hm3 (o := 0) (n := 1232) (p := 2824) (l := 24)
      (by native_decide) (.inl (by native_decide)) (by native_decide)
    have h₄ := local_same h hb5 (o := 0) (n := 1232) he (by native_decide) (by native_decide) (.inl (by native_decide)) hmem4
    rw [hd2] at h₂
    exact (h₁.trans h₂).trans (h₃.trans h₄)
  · rw [← hd1]
    have h₁ := before_call h hb1 (N := squeezeStack) (o := 3688) (n := 24) (by native_decide) (by native_decide) hmem2
    have h₂ := before_call h hb3 (N := ewSquareStack) (o := 2824) (n := 24) (by native_decide) (by native_decide) hmem3
    have h₃ := before_block h hm3 (wf_fr h hb4) (by native_decide)
    have h₄ := before_call h hb5 (N := ewMulStack) (o := 3712) (n := 24) he (by native_decide) hmem4
    rw [hd2] at h₂
    exact (h₁.trans h₂).trans (h₃.trans h₄)

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
