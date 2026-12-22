module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.FrontRun
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWSquare.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.InstanceWeights.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumE.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PolyEval.Names
public import NativeVm.Math.Keccak.Facts

/-! The cubic point is obtained from a direct sponge squeeze, a square, and multiplication
by the pinned `Y_INV`. No transcript message or proof word intervenes. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVmX64.Sumcheck (Ctx At)
open NativeRustcVm.Transcript (TStateAt spongeBytes tstateBytes off off_off)
open NativeRustcVm (EWAt ewOf)

public section

abbrev localAddr (m : MachineData) (o : Nat) : BitVec 64 := off (stackBelow m frameBytes) o

/-- The equality-mode sumcheck's inputs, after both the cubic point and the instance weights
have been derived. The point coordinates continue to live in the original claim. -/
structure BeforeLayer (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (p : Array EW)
    (ch : EW) (s : TState) (d : MachineData) : Prop where
  body : Body m (wFront m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  args : BackArgs m d.dmem
  value : EWAt d.dmem (localAddr m 2088) (polyEval p ch)
  kappa : EWAt d.dmem (localAddr m 288) (sumE (keccakInstanceWeights ch))
  mu : NativeRustcVm.BufEWAt d.dmem (localAddr m 2352) 16 (keccakInstanceWeights ch).toList
  slots : NativeRustcVm.BytesAt d.dmem (localAddr m 1368) (List.replicate 720 0)
  pointPtr : reg d .r13 = off (cA m) 424
  pointLen : reg d .r12 = BitVec.ofNat 64 c.point.size
  pointCount : NativeRustcVm.WordAt d.dmem (localAddr m 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size))
  tapeReg : reg d .rbp = tA m
  valueReg : reg d .r14 = localAddr m 2088
  slotsReg : reg d .r15 = localAddr m 1368

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m : MachineData} {k : Nat}
  {W : BitVec 64 → Prop} {d d' : MachineData}

/-- The arithmetic callees read and write single three-limb words in the frame. -/
theorem localEWArg (h : VerifyLayerPre a s c m) (hW : ∀ q, W q → outs m q)
    (hb : Body m W 0 d) {n o : Nat} (hn : 3920 + n ≤ verifyLayerStack)
    (ho : 8 ≤ o) (hf : o + 24 ≤ 3920) : EWArgOk d (localAddr m o) n := by
  have cx := ctx h (F := 3920) (by native_decide)
  have hOut := cx.outOk_frame (hb.at_ h hW (by native_decide)) hn ho hf
  exact ⟨hOut.1, hOut.2.1, hOut.2.2.2.2.1⟩

omit [Host] in
/-- A local range above the return slot and below the saved registers. -/
theorem localSub (g : Geo m) {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 3872)
    {q : BitVec 64} (h : InRange (localAddr m o) n q) : InRange (localAddr m 8) 3864 q := by
  have hO := g.fa (o := o) (by omega)
  have h8 := g.fa (o := 8) (by native_decide)
  have hN := g.hN; have ht := g.top
  rw [Sym.inRange_iff (by rw [hO]; omega), hO] at h
  rw [Sym.inRange_iff (by rw [h8]; omega), h8]
  omega

omit [Host] in
theorem localStack (g : Geo m) {o n : Nat} (hn : o + n ≤ 3920)
    {q : BitVec 64} (h : InRange (localAddr m o) n q) : InRange (stackBelow m verifyLayerStack) verifyLayerStack q :=
  (g.frame_chg (W := fun _ ↦ False) (inRange_of_off (by
    show (stackBelow m frameBytes).toNat + 3920 ≤ 2 ^ 64
    rw [g.fbN]; have := g.top; omega) hn h)).elim id False.elim

omit [Host] in
private theorem localApart (g : Geo m) {o n l j : Nat} (hn : o + n ≤ 3920) (hj : l + j ≤ 3920)
    (hap : o + n ≤ l ∨ l + j ≤ o) {q : BitVec 64}
    (h : InRange (localAddr m o) n q) : ¬InRange (localAddr m l) j q := by
  have hO := g.fa (o := o) (by omega)
  have hL := g.fa (o := l) (by omega)
  have hN := g.hN; have ht := g.top
  rw [Sym.inRange_iff (by rw [hO]; omega), hO] at h
  rw [Sym.inRange_iff (by rw [hL]; omega), hL]
  omega

private theorem frameTape (h : VerifyLayerPre a s c m) {t : TState} (ht : TStateAt d.dmem (tA m) a t)
    (hk : Kept d.dmem d'.dmem) {P : BitVec 64 → Prop}
    (hw : SameOutside d.dmem d'.dmem P) (hP : ∀ q, P q → InRange (stackBelow m verifyLayerStack) verifyLayerStack q) :
    TStateAt d'.dmem (tA m) a t :=
  ht.frame hk (fun q hq ↦ (ctx h (F := 3920) (by native_decide)).stack_not_t (hP q hq)) hw

theorem pureBodyMatch {ret : BitVec 64} (hb : Body m W 8 d) :
    Match (envB m d [] (fun _ ↦ 0) ret) bodyS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial trivial

theorem startAt {st : MachineState} {pc : Int64} {R : MachineState → Prop}
    (e : st.pc = pc) (h : Eventually (step1 Host.exe) R ⟨st.data, pc⟩) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, p⟩ := st
  cases e
  exact h

/-- The exact cubic-point conversion at `b37`, including the pinned `Y_INV` operand. -/
theorem cubicPoint (hp : Placed code k) (h : VerifyLayerPre a s c m)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hW : ∀ q, W q → outs m q) (hb : Body m W 8 d) (x : EW) (t : TState)
    (ht : TStateAt d.dmem (tA m) a t)
    (hx : EWAt d.dmem (localAddr m 432) x) (hxx : EWAt d.dmem (localAddr m 576) x.square)
    {R : MachineState → Prop}
    (cont : ∀ d', Body m W 8 d' → TStateAt d'.dmem (tA m) a t →
      EWAt d'.dmem (localAddr m 1344) (keccakLayerPoint x) →
      reg d' .rbx = localAddr m 1344 →
      (∀ r ∈ [.rbp, .r12, .r13, .r14, .r15], reg d' r = reg d r) →
      FrSame m d.dmem d'.dmem 8 568 → FrSame m d.dmem d'.dmem 1368 2552 →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b38Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b37Offset)⟩ := by
  let E := envB m d [] (fun _ ↦ 0) (Host.addrOf (k + b37Offset + b37.length)).toBitVec
  have g := geo_of h
  have hwf : E.WF := wf0 h.1 hb
  refine Body.blk (o' := 0) g hb hwf (blk hp b37_in_code (by native_decide)) e37 (fun _ _ ↦ rfl)
    (pureBodyMatch hb) (by native_decide) (hex0 (by native_decide)) fun st hm hpc hf hw ↦ ?_
  have hd : reg st.data .rdi = localAddr m 1344 := (hm.regs .rdi _ rfl).trans (eval_ptr0 1344)
  have hs : reg st.data .rsi = localAddr m 576 := (hm.regs .rsi _ rfl).trans (eval_ptr0 576)
  have hy : reg st.data .rdx = (Labels.label yInvL).toBitVec := hm.regs .rdx _ rfl
  have hcarry : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st.data r = reg d r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hm.regs .rbp (.reg .rbp) rfl
    · exact hm.regs .r12 (.reg .r12) rfl
    · exact hm.regs .r13 (.reg .r13) rfl
    · exact hm.regs .r14 (.reg .r14) rfl
    · exact hm.regs .r15 (.reg .r15) rfl
  have hkeep₁ := frSame_blk hwf hm (by native_decide) (o := 8) (n := 568) (by native_decide) (by native_decide)
  have hkeep₂ := frSame_blk hwf hm (by native_decide) (o := 1368) (n := 2552) (by native_decide) (by native_decide)
  obtain ⟨hx0, hx1, hx2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hx
  obtain ⟨hs0, hs1, hs2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hxx
  rw [off_off] at hx1 hx2 hs1 hs2
  have load {o : Nat} {w : UInt64} (hw : NativeRustcVm.WordAt d.dmem (localAddr m o) w) :
      E.load 0 o 8 = w.toBitVec := load_ofMachine (n := 3928) rfl hw
  have hX : EWAt st.data.dmem (localAddr m 576) (x.square + x + EW.ofNat (2 ^ 61)) := by
    apply NativeRustcVmX64.Sumcheck.ewAt_written (r := 0) (sz := 3928) (o := 576)
      (v0 := .bin .xor .W64 (.lit 2305843009213693952) (.bin .xor .W64 (.load 0 432 8) (.load 0 576 8)))
      (v1 := .bin .xor .W64 (.load 0 584 8) (.load 0 440 8))
      (v2 := .bin .xor .W64 (.load 0 592 8) (.load 0 448 8))
      hm rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    · change 2305843009213693952#64 ^^^ (E.load 0 432 8 ^^^ E.load 0 576 8) =
        (x.square.c0 ^^^ x.c0 ^^^ 2305843009213693952).toBitVec
      rw [load hx0, load hs0]
      simp only [UInt64.toBitVec_xor, show (2305843009213693952 : UInt64).toBitVec = 2305843009213693952#64 from rfl]
      ac_rfl
    · change E.load 0 584 8 ^^^ E.load 0 440 8 = (x.square.c1 ^^^ x.c1 ^^^ 0).toBitVec
      rw [load (o := 584) hs1, load (o := 440) hx1, UInt64.xor_zero, UInt64.toBitVec_xor]
    · change E.load 0 592 8 ^^^ E.load 0 448 8 = (x.square.c2 ^^^ x.c2 ^^^ 0).toBitVec
      rw [load (o := 592) hs2, load (o := 448) hx2, UInt64.xor_zero, UInt64.toBitVec_xor]
  have hY := hf.yInv h hW
  have hT := frameTape h ht (hm.kept hwf) hw (fun q hq ↦
    (written_chg (W := fun _ ↦ False) g (by native_decide) (hex0 (by native_decide)) hq).elim id False.elim)
  have hpre : EWMulPre st.data := by
    have cx := ctx h (F := 3920) (by native_decide)
    have ha := hf.at_ h hW (by native_decide)
    have hn : 3920 + ewMulStack ≤ verifyLayerStack := by native_decide
    have hro := pre_rok h (r := yInvRegion) (by simp)
    have hap := pre_apart h (w := stackRegion m verifyLayerStack) (r := yInvRegion) (by simp) (by simp)
    have hy' : reg st.data .rdx = yInvRegion.addr := hy
    rw [EWMulPre, hd, hs, hy']
    exact ⟨cx.stackOk ha hn, localEWArg h hW hf hn (by native_decide) (by native_decide),
      localEWArg h hW hf hn (by native_decide) (by native_decide),
      NativeRustcVm.Transcript.Mapped.keeps hro.1 hf.fr.kept, hro.2,
      cx.apart ha hn (NativeRustcVm.Apart.symm hap)⟩
  refine call_then hpc hmul hpre fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hout, hso, hsv⟩ := hpost
  simp only [hd, hs, hy] at hout hso
  rw [NativeRustcVm.ewOf_of_ewAt hX, NativeRustcVm.ewOf_of_ewAt hY] at hout
  have hso' : SameOutside st.data.dmem st'.data.dmem (fun q ↦
      InRange (stackBelow st.data ewMulStack) ewMulStack q ∨ InRange (localAddr m 1344) 24 q) :=
    NativeRustcVm.SameOutside.mono hso fun _ hq ↦ hq.symm
  have hf' : Body m W 8 st'.data := Body.call g hW hf (by native_decide) hsv hsp' (by native_decide) hso'
    (fun q hq ↦ .inr (localSub g (by native_decide) (by native_decide) hq))
  have hT' := frameTape h hT hsv.2 hso' (fun q hq ↦ hq.elim
    (fun hq ↦ ((ctx h (F := 3920) (by native_decide)).inRange_callee
      (hf.at_ h hW (by native_decide)) (by native_decide) hq).1) (localStack g (by native_decide)))
  have hs₁ := frSame_call g hf (by native_decide) hso' (o := 8) (n := 568) (by native_decide) (by native_decide)
    (fun q hq ↦ localApart g (by native_decide) (by native_decide) (by native_decide) hq)
  have hs₂ := frSame_call g hf (by native_decide) hso' (o := 1368) (n := 2552) (by native_decide) (by native_decide)
    (fun q hq ↦ localApart g (by native_decide) (by native_decide) (by native_decide) hq)
  refine startAt (hpc'.trans (by rw [Nat.add_assoc]; rfl)) (cont _ hf' hT' hout ?_ ?_ (hkeep₁.trans hs₁) (hkeep₂.trans hs₂))
  · exact (hsv.1 .rbx rfl).trans ((hm.regs .rbx _ rfl).trans (eval_ptr0 1344))
  · intro r hr
    exact (hsv.1 r ((List.all_eq_true.mp (show ([Reg64.rbp, .r12, .r13, .r14, .r15]).all calleeSaved = true by native_decide)) r hr)).trans
      (hcarry r hr)

/-- The squeeze ABI writes the entire cubic word and changes only the sponge and its locals. -/
theorem localSqueezePre (h : VerifyLayerPre a s c m) (hW : ∀ q, W q → outs m q)
    (hb : Body m W 0 d) {t : TState} (ht : TStateAt d.dmem (tA m) a t)
    {o : Nat} (ho : 8 ≤ o) (hf : o + 24 ≤ 3872)
    (hdi : reg d .rdi = localAddr m o) (hsi : reg d .rsi = tA m) : SqueezePre t.sponge d := by
  have g := geo_of h
  have cx := ctx h (F := 3920) (by native_decide)
  have ha := hb.at_ h hW (by native_decide)
  have hn : 3920 + squeezeStack ≤ verifyLayerStack := by native_decide
  have hOut := cx.outOk_frame ha hn ho (by omega : o + 24 ≤ 3920)
  obtain ⟨hStack, _, hRc⟩ := cx.tstateOk ha hn
  have htS : SpongeOk d (tA m) squeezeStack := by
    change (NativeRustcVm.Mapped d.dmem (tA m) 368 ∧ (tA m).toNat + 368 ≤ 2 ^ 64 ∧
      Apart (tA m) 368 (stackBelow d squeezeStack) (squeezeStack + 8) ∧ Apart (tA m) 368 rcAddr 192)
    have ht' := g.ht
    have hStack' : Apart (tA m) 728 _ _ := hStack
    have hRc' : Apart (tA m) 728 rcAddr 192 := hRc
    refine ⟨fun i hi ↦ ht.footprint.1.1 i (by change i < 728; omega), by omega, ?_, ?_⟩
    · unfold Apart at hStack' ⊢; omega
    · unfold Apart at hRc' ⊢; omega
  simp only [SqueezePre, hdi, hsi]
  refine ⟨cx.stackOk ha hn, cx.rcAt ha hn, htS, ht.sponge, hOut.1, hOut.2.1, ?_,
    hOut.2.2.2.2.2, hOut.2.2.2.2.1, ?_⟩
  · have hOt : Apart (localAddr m o) 24 (tA m) 728 := hOut.2.2.1
    change Apart (localAddr m o) 24 (tA m) 368
    unfold Apart at hOt ⊢
    omega
  · refine (hb.got h hW (by native_decide) (by native_decide) ?_).symbols (by simp)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨(tA m, tstateBytes), by simp, le_rfl, by
        change (tA m).toNat + 368 ≤ (tA m).toNat + 728; omega⟩
    · refine ⟨(stackBelow m verifyLayerStack, verifyLayerStack + 8), by simp, ?_, ?_⟩
      all_goals
        have hN := g.hN
        have hh := g.fa (o := o) (by omega)
        rw [g.sbN, hh]; try rw [stack_eq]
        omega
    · exact ⟨_, by simp, le_rfl, le_rfl⟩

theorem localSqueezePost (h : VerifyLayerPre a s c m) (hW : ∀ q, W q → outs m q)
    (hTapeW : ∀ q, InRange (tA m) tstateBytes q → W q)
    (hb : Body m W 0 d) {t : TState} (ht : TStateAt d.dmem (tA m) a t)
    {o : Nat} (ho : 8 ≤ o) (hf : o + 24 ≤ 3872)
    (hdi : reg d .rdi = localAddr m o) (hsi : reg d .rsi = tA m)
    (hsp : rspOf d' = rspOf d + 8#64) (hp : SqueezePost t.sponge d d') :
    Body m W 8 d' ∧ TStateAt d'.dmem (tA m) a (sqS t).2 ∧
      EWAt d'.dmem (localAddr m o) (sqS t).1 ∧ Saved d d' ∧
      ∀ l n, 8 ≤ l → l + n ≤ 3920 → (l + n ≤ o ∨ o + 24 ≤ l) → FrSame m d.dmem d'.dmem l n := by
  have g := geo_of h
  have cx := ctx h (F := 3920) (by native_decide)
  have ha := hb.at_ h hW (by native_decide)
  obtain ⟨hx, hs, hso, hsv⟩ := hp
  simp only [hdi, hsi] at hx hs hso
  have hso' : SameOutside d.dmem d'.dmem (fun q ↦
      InRange (stackBelow d squeezeStack) squeezeStack q ∨
        InRange (localAddr m o) 24 q ∨ InRange (tA m) spongeBytes q) :=
    NativeRustcVm.SameOutside.mono hso fun _ hq ↦ hq.elim (.inr ∘ .inl) (fun h ↦ h.elim (.inr ∘ .inr) .inl)
  refine ⟨Body.call g hW hb (by native_decide) hsv hsp (by native_decide) hso' fun q hq ↦ ?_,
    ?_, hx, hsv, fun l n hl hn hap ↦ ?_⟩
  · rcases hq with hq | hq
    · exact .inr (localSub g ho hf hq)
    · exact .inl (hTapeW q (inRange_mono hq (by native_decide)))
  · refine ht.with_sponge hsv.2 (R := fun q ↦
      InRange (stackBelow d squeezeStack) squeezeStack q ∨ InRange (localAddr m o) 24 q)
      (fun q hq ↦ ?_) (fun q hq ↦ hso' q ?_) hs
    · exact cx.stack_not_t (hq.elim
        (fun hq ↦ (cx.inRange_callee ha (by native_decide) hq).1) (localStack g (by omega)))
    · rintro (hw | hw | hw)
      · exact hq (.inr (.inl hw))
      · exact hq (.inr (.inr hw))
      · obtain ⟨j, hj, hj', he⟩ := NativeRustcVm.Transcript.touch_of_inRange (o := 0)
          (n := spongeBytes) ht.footprint.1.2 (by change 368 ≤ 728; native_decide) (by
            rwa [NativeRustcVm.Transcript.off_zero])
        exact hq (.inl ⟨j, hj, hj'.2, he⟩)
  · exact frSame_call g hb (by native_decide) hso' (by omega) (by omega) fun q hq ↦ hq.elim
      (localApart g (by omega) hn hap.symm) fun ht' hq ↦
        (cx.stack_not_t (localStack g hn hq)).1 (inRange_mono ht' (by native_decide))

theorem afterLocalCall (h : VerifyLayerPre a s c m) (hW : ∀ q, W q → outs m q)
    (hb : Body m W 0 d) {t : TState} (ht : TStateAt d.dmem (tA m) a t)
    {o n sk : Nat} (ho : 8 ≤ o) (hf : o + n ≤ 3872) (hk : 3920 + sk ≤ verifyLayerStack)
    (hsv : Saved d d') (hsp : rspOf d' = rspOf d + 8#64)
    (hs : SameOutside d.dmem d'.dmem (fun q ↦
      InRange (localAddr m o) n q ∨ InRange (stackBelow d sk) sk q)) :
    Body m W 8 d' ∧ TStateAt d'.dmem (tA m) a t ∧
      ∀ l z, 8 ≤ l → l + z ≤ 3920 → (l + z ≤ o ∨ o + n ≤ l) → FrSame m d.dmem d'.dmem l z := by
  have g := geo_of h
  have cx := ctx h (F := 3920) (by native_decide)
  have ha := hb.at_ h hW (by native_decide)
  have hk' : 3920 - 0 + sk ≤ 5240 := stack_eq ▸ hk
  have hs' : SameOutside d.dmem d'.dmem (fun q ↦
      InRange (stackBelow d sk) sk q ∨ InRange (localAddr m o) n q) :=
    NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.symm
  refine ⟨Body.call g hW hb (by native_decide) hsv hsp hk' hs' fun q hq ↦ .inr (localSub g ho hf hq), ?_, ?_⟩
  · exact frameTape h ht hsv.2 hs' fun q hq ↦ hq.elim
      (fun hq ↦ (cx.inRange_callee ha hk hq).1) (localStack g (by omega))
  · intro l z hl hz hap
    exact frSame_call g hb hk' hs' hl (by omega) fun q hq ↦
      localApart g (by omega) hz hap.symm hq

omit [Host] in
theorem keptWord {o : Nat} {x : EW}
    (hk : FrSame m d.dmem d'.dmem o 24) (hx : EWAt d.dmem (localAddr m o) x) :
    EWAt d'.dmem (localAddr m o) x :=
  hk.bytes hx (by rw [NativeRustcVm.length_ewBytes])

theorem blockTape {ex : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    (h : VerifyLayerPre a s c m) {t : TState} (ht : TStateAt d.dmem (tA m) a t)
    (wf : (envB m d ex (fun _ ↦ 0) ret).WF)
    (hm : Match (envB m d ex (fun _ ↦ 0) ret) S d')
    (hbr : belowRet frameBytes S = true) (h0 : S.mem.all (fun w ↦ w.r == 0) = true) :
    TStateAt d'.dmem (tA m) a t :=
  frameTape h ht (hm.kept wf) (fun _ hh ↦ hm.get?_mem0 wf hh) fun _ hh ↦
    (written_chg (W := fun _ ↦ False) (geo_of h) hbr (hex0 h0) hh).elim id False.elim

/-- Squeeze and convert the next challenge, starting immediately after the first check. -/
theorem samplePoint (hp : Placed code k) (h : VerifyLayerPre a s c m)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp))
    (hsquare : Spec (Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hb : Body m (wFront m) 8 d) (t : TState) (ht : TStateAt d.dmem (tA m) a t)
    (hargs : BackArgs m d.dmem)
    {R : MachineState → Prop}
    (cont : ∀ d', Body m (wFront m) 8 d' → TStateAt d'.dmem (tA m) a (sqS t).2 →
      EWAt d'.dmem (localAddr m 1344) (keccakLayerPoint (sqS t).1) →
      reg d' .rbx = localAddr m 1344 → reg d' .rbp = tA m →
      reg d' .r12 = reg d .r12 → reg d' .r13 = reg d .r13 →
      FrSame m d.dmem d'.dmem 8 208 → FrSame m d.dmem d'.dmem 2744 1128 →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b38Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b35Offset)⟩ := by
  have g := geo_of h
  have hW := wFront_outs g
  let E := envB m d [] (fun _ ↦ 0) (Host.addrOf (k + b35Offset + b35.length)).toBitVec
  have hwf : E.WF := wf0 h.1 hb
  refine Body.blk (o' := 0) g hb hwf (blk hp b35_in_code (by native_decide)) e35 (fun _ _ ↦ rfl)
    (pureBodyMatch hb) (by native_decide) (hex0 (by native_decide)) fun st hm hpc hf _ ↦ ?_
  have hdi : reg st.data .rdi = localAddr m 432 := (hm.regs .rdi _ rfl).trans (eval_ptr0 432)
  have hlt : E.load 0 104 8 = tA m := load_ofMachine (n := 3928) rfl hargs.tape
  have hsi : reg st.data .rsi = tA m := (hm.regs .rsi _ rfl).trans hlt
  have hbp : reg st.data .rbp = tA m := (hm.regs .rbp _ rfl).trans hlt
  have hkeep₁ := frSame_blk hwf hm (by native_decide) (o := 8) (n := 208) (by native_decide) (by native_decide)
  have hkeep₂ := frSame_blk hwf hm (by native_decide) (o := 2744) (n := 1128) (by native_decide) (by native_decide)
  have ht₁ := blockTape h ht hwf hm (by native_decide) (by native_decide)
  refine call_then hpc (hsq t.sponge)
    (localSqueezePre h hW hf ht₁ (by native_decide) (by native_decide) hdi hsi) fun st₁ hpc₁ hsp₁ hpost ↦ ?_
  obtain ⟨hf₁, ht₂, hx, hsv₁, hk₁⟩ :=
    localSqueezePost h hW (fun _ hq ↦ .inl hq) hf ht₁ (by native_decide) (by native_decide) hdi hsi hsp₁ hpost
  refine startAt (hpc₁.trans (by rw [Nat.add_assoc])) ?_
  let E₂ := envB m st₁.data [] (fun _ ↦ 0) (Host.addrOf (k + b36Offset + b36.length)).toBitVec
  have hwf₂ : E₂.WF := wf0 h.1 hf₁
  refine Body.blk (o' := 0) g hf₁ hwf₂ (blk hp b36_in_code (by native_decide)) e36 (fun _ _ ↦ rfl)
    (pureBodyMatch hf₁) (by native_decide) (hex0 (by native_decide)) fun st₂ hm₂ hpc₂ hf₂ _ ↦ ?_
  have hdi₂ : reg st₂.data .rdi = localAddr m 576 := (hm₂.regs .rdi _ rfl).trans (eval_ptr0 576)
  have hsi₂ : reg st₂.data .rsi = localAddr m 432 :=
    (hm₂.regs .rsi _ rfl).trans ((hsv₁.1 .rbx rfl).trans ((hm.regs .rbx _ rfl).trans (eval_ptr0 432)))
  have ht₃ := blockTape h ht₂ hwf₂ hm₂ (by native_decide) (by native_decide)
  have pre₂ : EWSquarePre st₂.data := by
    rw [EWSquarePre, hdi₂, hsi₂]
    have cx := ctx h (F := 3920) (by native_decide)
    exact ⟨cx.stackOk (hf₂.at_ h hW (by native_decide)) (by native_decide),
      localEWArg h hW hf₂ (by native_decide) (by native_decide) (by native_decide),
      localEWArg h hW hf₂ (by native_decide) (by native_decide) (by native_decide)⟩
  have hx₂ := keptWord (frSame_blk hwf₂ hm₂ (by native_decide) (by native_decide) (by native_decide)) hx
  refine call_then hpc₂ hsquare pre₂ fun st₃ hpc₃ hsp₃ hpost₃ ↦ ?_
  obtain ⟨hout₃, hso₃, hsv₃⟩ := hpost₃
  simp only [hdi₂, hsi₂] at hout₃ hso₃
  rw [NativeRustcVm.ewOf_of_ewAt hx₂] at hout₃
  obtain ⟨hf₃, ht₄, hk₃⟩ := afterLocalCall h hW hf₂ ht₃ (by native_decide) (by native_decide) (by native_decide) hsv₃ hsp₃ hso₃
  refine startAt (hpc₃.trans (by rw [Nat.add_assoc])) ?_
  refine cubicPoint hp h hmul hW hf₃ _ _ ht₄
    (keptWord (hk₃ 432 24 (by native_decide) (by native_decide) (by native_decide)) hx₂) hout₃ ?_
  intro d' hf' ht' hx' hbx' hreg hfA hfP
  have hreg₃ {r : Reg64} (hr : calleeSaved r = true)
      (hR₂ : reg st₂.data r = reg st₁.data r) (hR : reg st.data r = reg d r) :
      reg st₃.data r = reg d r := (hsv₃.1 r hr).trans (hR₂.trans ((hsv₁.1 r hr).trans hR))
  have hb₃ : reg st₃.data .rbp = tA m :=
    (hsv₃.1 .rbp rfl).trans ((hm₂.regs .rbp (.reg .rbp) rfl).trans ((hsv₁.1 .rbp rfl).trans hbp))
  refine cont _ hf' ht' hx' hbx' ((hreg .rbp (by simp)).trans hb₃)
    ((hreg .r12 (by simp)).trans (hreg₃ rfl (hm₂.regs .r12 (.reg .r12) rfl) (hm.regs .r12 (.reg .r12) rfl)))
    ((hreg .r13 (by simp)).trans (hreg₃ rfl (hm₂.regs .r13 (.reg .r13) rfl) (hm.regs .r13 (.reg .r13) rfl))) ?_ ?_
  · exact hkeep₁.trans ((hk₁ 8 208 (by native_decide) (by native_decide) (by native_decide)).trans
      ((frSame_blk hwf₂ hm₂ (by native_decide) (by native_decide) (by native_decide)).trans
        ((hk₃ 8 208 (by native_decide) (by native_decide) (by native_decide)).trans (hfA.sub (by native_decide) (by native_decide)))))
  · exact hkeep₂.trans ((hk₁ 2744 1128 (by native_decide) (by native_decide) (by native_decide)).trans
      ((frSame_blk hwf₂ hm₂ (by native_decide) (by native_decide) (by native_decide)).trans
        ((hk₃ 2744 1128 (by native_decide) (by native_decide) (by native_decide)).trans (hfP.sub (by native_decide) (by native_decide)))))

omit [Host] in
theorem keptMu {ch : EW} (hk : FrSame m d.dmem d'.dmem 2352 392)
    (hmu : NativeRustcVm.BufEWAt d.dmem (localAddr m 2352) 16 (keccakInstanceWeights ch).toList) :
    NativeRustcVm.BufEWAt d'.dmem (localAddr m 2352) 16 (keccakInstanceWeights ch).toList := by
  have h := (hk.sub (o' := 2360) (n' := 384) (by native_decide) (by native_decide)).ews
    (xs := (keccakInstanceWeights ch).toList)
  have he : localAddr m 2352 + 8#64 = localAddr m 2360 := by
    change off (localAddr m 2352) 8 = _; rw [off_off]
  refine ⟨hmu.1, hk.word hmu.2.1 (by native_decide), ?_⟩
  rw [he]
  exact h (by simpa only [he] using hmu.2.2)
    (by rw [Array.length_toList, NativeVm.Math.Keccak.instanceWeights_size])

private theorem calleeLocal (h : VerifyLayerPre a s c m) (hW : ∀ q, W q → outs m q)
    (hb : Body m W 0 d) {sk o n : Nat} (hsk : 3920 + sk ≤ verifyLayerStack)
    (ho : 8 ≤ o) (hf : o + n ≤ 3920) :
    OutOk d (tA m) a (localAddr m o) n sk :=
  (ctx h (F := 3920) (by native_decide)).outOk_frame (hb.at_ h hW (by native_decide)) hsk ho hf

omit [Host] in
private theorem noAlias (g : Geo m) {o n l j : Nat} (ho : o + n ≤ 3920) (hl : l + j ≤ 3920)
    (hap : o + n ≤ l ∨ l + j ≤ o) : Apart (localAddr m o) n (localAddr m l) j := by
  unfold Apart
  rw [g.fa (o := o) (by omega), g.fa (o := l) (by omega)]
  omega

private theorem callInstPre (h : VerifyLayerPre a s c m) (hW : ∀ q, W q → outs m q)
    (hb : Body m W 0 d) (hd : reg d .rdi = localAddr m 2352)
    (hs : reg d .rsi = localAddr m 1344) : InstanceWeightsPre d := by
  have g := geo_of h
  have cx := ctx h (F := 3920) (by native_decide)
  have ha := hb.at_ h hW (by native_decide)
  have hk : 3920 + instanceWeightsStack ≤ verifyLayerStack := by native_decide
  have hO := calleeLocal h hW hb hk (o := 2352) (n := 392) (by native_decide) (by native_decide)
  have hX := calleeLocal h hW hb hk (o := 1344) (n := 24) (by native_decide) (by native_decide)
  have hR := pre_rok h (r := embedRegion) (by simp)
  have hRStack := NativeRustcVm.Apart.symm
    (pre_apart h (w := stackRegion m verifyLayerStack) (r := embedRegion) (by simp) (by simp))
  simp only [InstanceWeightsPre, hd, hs]
  change StackOk d instanceWeightsStack ∧ EmbedAt d ∧
    Areas d instanceWeightsStack [⟨localAddr m 2352, 392⟩]
      [⟨localAddr m 1344, 24⟩, embedRegion] ∧
    GotAt d instanceWeightsStack [(localAddr m 2352, 392), (localAddr m 1344, 24),
      (embedRegion.addr, embedRegion.size)] ["memcpy", "memset"]
  refine ⟨cx.stackOk ha hk, hb.embed h hW, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨hO.1, hO.2.1⟩
    · exact ⟨hX.1, hX.2.1⟩
    · exact ⟨NativeRustcVm.Transcript.Mapped.keeps hR.1 hb.fr.kept, hR.2⟩
  · exact List.pairwise_pair.mpr (NativeRustcVm.Apart.symm hO.2.2.2.2.1)
  · intro w hw r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hr
    rcases hw with rfl | rfl <;> rcases hr with rfl | rfl
    · exact NativeRustcVm.Apart.symm hX.2.2.2.2.1
    · exact NativeRustcVm.Apart.symm (cx.apart ha hk hRStack)
    · exact noAlias g (o := 2352) (n := 392) (l := 1344) (j := 24) (by native_decide) (by native_decide) (by native_decide)
    · exact NativeRustcVm.Apart.symm (cx.apart_of_stack (o := 2352) (k := 392) hRStack (by native_decide))
  · refine hb.got h hW (by native_decide) (by native_decide) ?_
    intro p hp
    have hN := g.hN
    have hTop := g.top
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨(stackBelow m verifyLayerStack, verifyLayerStack + 8), by simp, ?_, ?_⟩
      · change (stackBelow m verifyLayerStack).toNat ≤ (localAddr m 2352).toNat
        rw [g.sbN, g.fa (o := 2352) (by native_decide)]; omega
      · change (localAddr m 2352).toNat + 392 ≤
          (stackBelow m verifyLayerStack).toNat + (verifyLayerStack + 8)
        rw [g.sbN, stack_eq, g.fa (o := 2352) (by native_decide)]; omega
    · refine ⟨(stackBelow m verifyLayerStack, verifyLayerStack + 8), by simp, ?_, ?_⟩
      · change (stackBelow m verifyLayerStack).toNat ≤ (localAddr m 1344).toNat
        rw [g.sbN, g.fa (o := 1344) (by native_decide)]; omega
      · change (localAddr m 1344).toNat + 24 ≤
          (stackBelow m verifyLayerStack).toNat + (verifyLayerStack + 8)
        rw [g.sbN, stack_eq, g.fa (o := 1344) (by native_decide)]; omega
    · exact ⟨_, by simp, le_rfl, le_rfl⟩

/-- Generate all 16 instance weights from the converted point and sum them to `κ`. -/
theorem instanceKappa (hp : Placed code k) (h : VerifyLayerPre a s c m)
    (hiw : Spec (Labels.label NativeRustcVmX64.Vm.InstanceWeights.entryLabel)
      InstanceWeightsPre InstanceWeightsPost)
    (hsum : Spec (Labels.label NativeRustcVmX64.Vm.SumE.entryLabel) SumEPre SumEPost)
    (hb : Body m (wFront m) 8 d) (t : TState) (ch : EW) (ht : TStateAt d.dmem (tA m) a t)
    (hx : EWAt d.dmem (localAddr m 1344) ch) (hrbx : reg d .rbx = localAddr m 1344)
    {R : MachineState → Prop}
    (cont : ∀ d', Body m (wFront m) 8 d' → TStateAt d'.dmem (tA m) a t →
      NativeRustcVm.BufEWAt d'.dmem (localAddr m 2352) 16 (keccakInstanceWeights ch).toList →
      EWAt d'.dmem (localAddr m 288) (sumE (keccakInstanceWeights ch)) →
      EWAt d'.dmem (localAddr m 1344) ch →
      (∀ r, calleeSaved r = true → reg d' r = reg d r) →
      FrSame m d.dmem d'.dmem 8 208 → FrSame m d.dmem d'.dmem 2744 1128 →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b40Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b38Offset)⟩ := by
  have g := geo_of h
  have hW := wFront_outs g
  let E := envB m d [] (fun _ ↦ 0) (Host.addrOf (k + b38Offset + b38.length)).toBitVec
  have hwf : E.WF := wf0 h.1 hb
  refine Body.blk (o' := 0) g hb hwf (blk hp b38_in_code (by native_decide)) e38 (fun _ _ ↦ rfl)
    (pureBodyMatch hb) (by native_decide) (hex0 (by native_decide)) fun st hm hpc hf _ ↦ ?_
  have hdi : reg st.data .rdi = localAddr m 2352 := (hm.regs .rdi _ rfl).trans (eval_ptr0 2352)
  have hsi : reg st.data .rsi = localAddr m 1344 := (hm.regs .rsi _ rfl).trans hrbx
  have ht₀ := blockTape h ht hwf hm (by native_decide) (by native_decide)
  have hx₀ := keptWord (frSame_blk hwf hm (by native_decide) (by native_decide) (by native_decide)) hx
  refine call_then hpc hiw (callInstPre h hW hf hdi hsi) fun st₁ hpc₁ hsp₁ hpost ↦ ?_
  obtain ⟨hmu₁, hso₁, hsv₁⟩ := hpost
  simp only [hdi, hsi, NativeRustcVm.ewOf_of_ewAt hx₀] at hmu₁ hso₁
  have hs₁ : SameOutside st.data.dmem st₁.data.dmem (fun q ↦
      InRange (localAddr m 2352) 392 q ∨ InRange (stackBelow st.data instanceWeightsStack) instanceWeightsStack q) := by
    intro q hq
    apply hso₁ q
    rintro ⟨r, hr, hR⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hq (.inr hR)
    · exact hq (.inl hR)
  obtain ⟨hf₁, ht₁, hk₁⟩ := afterLocalCall h hW hf ht₀ (by native_decide) (by native_decide) (by native_decide) hsv₁ hsp₁ hs₁
  refine startAt (hpc₁.trans (by rw [Nat.add_assoc])) ?_
  let E₂ := envB m st₁.data [] (fun _ ↦ 0) (Host.addrOf (k + b39Offset + b39.length)).toBitVec
  have hwf₂ : E₂.WF := wf0 h.1 hf₁
  refine Body.blk (o' := 0) g hf₁ hwf₂ (blk hp b39_in_code (by native_decide)) e39 (fun _ _ ↦ rfl)
    (pureBodyMatch hf₁) (by native_decide) (hex0 (by native_decide)) fun st₂ hm₂ hpc₂ hf₂ _ ↦ ?_
  have hlen : (keccakInstanceWeights ch).toList.length = 16 := by
    rw [Array.length_toList, NativeVm.Math.Keccak.instanceWeights_size]
  have hl : E₂.load 0 2352 8 = 16#64 := by
    rw [load_ofMachine (n := 3928) rfl hmu₁.2.1, hlen]; rfl
  have hdi₂ : reg st₂.data .rdi = localAddr m 288 := (hm₂.regs .rdi _ rfl).trans (eval_ptr0 288)
  have hsi₂ : reg st₂.data .rsi = localAddr m 2360 := by
    rw [show reg st₂.data .rsi = _ from hm₂.regs .rsi _ rfl]
    change (if CmpOp.apply .ult .W64 (E₂.load 0 2352 8) 17#64 = true then
      (Sym.ptr 0 2360).eval E₂ else 8#64) = _
    rw [hl, show CmpOp.apply .ult .W64 16#64 17#64 = true by native_decide, ite_eq_left rfl]
    exact eval_ptr0 2360
  have hdx₂ : reg st₂.data .rdx = 16#64 := by
    rw [show reg st₂.data .rdx = _ from hm₂.regs .rdx _ rfl]
    change (if CmpOp.apply .ult .W64 (E₂.load 0 2352 8) 17#64 = true then E₂.load 0 2352 8 else 0#64) = _
    rw [hl, show CmpOp.apply .ult .W64 16#64 17#64 = true by native_decide, ite_eq_left rfl]
  have ht₂ := blockTape h ht₁ hwf₂ hm₂ (by native_decide) (by native_decide)
  have hmu₂ := keptMu (frSame_blk hwf₂ hm₂ (by native_decide) (by native_decide) (by native_decide)) hmu₁
  have pre₂ : SumEPre st₂.data := by
    have cx := ctx h (F := 3920) (by native_decide)
    have hn : 3920 + sumEStack ≤ verifyLayerStack := by native_decide
    have hO := calleeLocal h hW hf₂ hn (o := 288) (n := 24) (by native_decide) (by native_decide)
    have hM := calleeLocal h hW hf₂ hn (o := 2360) (n := 384) (by native_decide) (by native_decide)
    rw [SumEPre, EWResultOk, EWResultApart, hdi₂, hsi₂, hdx₂]
    exact ⟨cx.stackOk (hf₂.at_ h hW (by native_decide)) hn, by native_decide, ⟨⟨hM.1, hM.2.1⟩, hM.2.2.2.2.1⟩,
      ⟨⟨hO.1, hO.2.1⟩, hO.2.2.2.2.1⟩, noAlias g (by native_decide) (by native_decide) (by native_decide)⟩
  have hslice : slice st₂.data (localAddr m 2360) 16#64 = keccakInstanceWeights ch := by
    have he : localAddr m 2352 + 8#64 = localAddr m 2360 := by
      change off (localAddr m 2352) 8 = _; rw [off_off]
    have hEq := NativeRustcVm.ewsOf_of_ewsAt (he ▸ hmu₂.2.2)
    unfold slice
    rw [show (16#64).toNat = (keccakInstanceWeights ch).toList.length from hlen.symm, hEq, Array.toArray_toList]
  refine call_then hpc₂ hsum pre₂ fun st₃ hpc₃ hsp₃ hpost₃ ↦ ?_
  obtain ⟨hk, hso₃, hsv₃⟩ := hpost₃
  simp only [hdi₂, hsi₂, hdx₂, hslice] at hk hso₃
  obtain ⟨hf₃, ht₃, hk₃⟩ := afterLocalCall h hW hf₂ ht₂ (by native_decide) (by native_decide) (by native_decide) hsv₃ hsp₃ hso₃
  have hkeep {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 3920)
      (ha : o + n ≤ 2352 ∨ 2744 ≤ o) (hk : o + n ≤ 288 ∨ 312 ≤ o) :
      FrSame m d.dmem st₃.data.dmem o n :=
    have hmiss : ((decide (8 ≤ o) || decide (o + n ≤ 0)) && true) = true := by simp [ho]
    (frSame_blk hwf hm (by native_decide) (o := o) (n := n) (by omega) hmiss).trans
      ((hk₁ o n ho hn ha).trans ((frSame_blk hwf₂ hm₂ (by native_decide) (by omega) hmiss).trans
        (hk₃ o n ho hn hk)))
  refine startAt (hpc₃.trans (by rw [Nat.add_assoc]; rfl)) (cont _ hf₃ ht₃
    (keptMu (hk₃ 2352 392 (by native_decide) (by native_decide) (by native_decide)) hmu₂) hk
    (keptWord (hkeep (by native_decide) (by native_decide) (by native_decide) (by native_decide)) hx) ?_
    (hkeep (by native_decide) (by native_decide) (by native_decide) (by native_decide))
    (hkeep (by native_decide) (by native_decide) (by native_decide) (by native_decide)))
  intro r hr
  have hr₁ : reg st.data r = reg d r :=
    hm.regs r (.reg r) (by cases r <;> first | rfl | exact absurd hr (by native_decide))
  have hr₂ : reg st₂.data r = reg st₁.data r :=
    hm₂.regs r (.reg r) (by cases r <;> first | rfl | exact absurd hr (by native_decide))
  exact (hsv₃.1 r hr).trans (hr₂.trans ((hsv₁.1 r hr).trans hr₁))

/-- Clear the equality-mode sumcheck's output slots and evaluate the product at the cubic point. -/
theorem evaluateProduct (hp : Placed code k) (h : VerifyLayerPre a s c m)
    (hms : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hb : Body m (wFront m) 8 d) (t : TState) (p : Array EW) (ch : EW)
    (ht : TStateAt d.dmem (tA m) a t) (hargs : BackArgs m d.dmem)
    (hprod : NativeRustcVm.EWsAt d.dmem (localAddr m 2744) p.toList)
    (hsize : p.size = 47)
    (hmu : NativeRustcVm.BufEWAt d.dmem (localAddr m 2352) 16 (keccakInstanceWeights ch).toList)
    (hkap : EWAt d.dmem (localAddr m 288) (sumE (keccakInstanceWeights ch)))
    (hx : EWAt d.dmem (localAddr m 1344) ch)
    (hrbx : reg d .rbx = localAddr m 1344) (hrbp : reg d .rbp = tA m)
    (hr13 : reg d .r13 = off (cA m) 424) (hr12 : reg d .r12 = BitVec.ofNat 64 c.point.size)
    (hcount : NativeRustcVm.WordAt d.dmem (localAddr m 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size)))
    {R : MachineState → Prop}
    (cont : ∀ d', BeforeLayer m a c p ch t d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b42Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b40Offset)⟩ := by
  have g := geo_of h
  have hW := wFront_outs g
  let E := envB m d [(gotAddr "memset", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b40Offset + b40.length)).toBitVec
  have hslot := (pre_got h).1 "memset" (by simp)
  have hwf : E.WF :=
    wf1 (x := (gotAddr "memset", 8)) h.1 hb
      (NativeRustcVm.Transcript.Mapped.keeps ((pre_got h).mapped (by simp)) hb.fr.kept)
      hslot.2.1 (apart_frame hslot.2.2.1 h.1.1 (by decide : frameBytes ≤ verifyLayerStack)).symm
  have hm : Match E (gotS 8 "memset") d := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      have hB := ((hb.got_bytes h hW "memset" (by simp) i hi).trans ((pre_got h).byte (by simp) hi))
      simpa [E, Sym.eval, Env.base, frameEnv] using hB
  refine Body.blk (o' := 0) g hb hwf (blk hp b40_in_code (by native_decide)) e40 (fun _ _ ↦ rfl)
    hm (by native_decide) (hex0 (by native_decide)) fun st hm₀ hpc hf _ ↦ ?_
  have hdi : reg st.data .rdi = localAddr m 1368 := (hm₀.regs .rdi _ rfl).trans (eval_ptr0 1368)
  have hdx : (reg st.data .rdx).toNat = 720 := congrArg BitVec.toNat (hm₀.regs .rdx _ rfl)
  have hsi : reg st.data .rsi = 0 := hm₀.regs .rsi _ rfl
  have ht₀ := blockTape h ht hwf hm₀ (by native_decide) (by native_decide)
  refine call_then hpc hms (localMemsetPre h hW hf hdi hdx (by native_decide) (by native_decide)) fun st₁ hpc₁ hsp₁ hpost ↦ ?_
  obtain ⟨_, hzero, hso, hsv⟩ := hpost
  simp only [hdi, hdx, hsi] at hzero hso
  have hs₁ : SameOutside st.data.dmem st₁.data.dmem (fun q ↦
      InRange (localAddr m 1368) 720 q ∨ InRange (stackBelow st.data 0) 0 q) :=
    NativeRustcVm.SameOutside.mono hso fun _ hq ↦ .inl hq
  obtain ⟨hf₁, ht₁, hk₁⟩ := afterLocalCall h hW hf ht₀ (by native_decide) (by native_decide) (by native_decide) hsv hsp₁ hs₁
  refine startAt (hpc₁.trans (by rw [Nat.add_assoc])) ?_
  let E₂ := envB m st₁.data [] (fun _ ↦ 0) (Host.addrOf (k + b41Offset + b41.length)).toBitVec
  have hwf₂ : E₂.WF := wf0 h.1 hf₁
  refine Body.blk (o' := 0) g hf₁ hwf₂ (blk hp b41_in_code (by native_decide)) e41 (fun _ _ ↦ rfl)
    (pureBodyMatch hf₁) (by native_decide) (hex0 (by native_decide)) fun st₂ hm₂ hpc₂ hf₂ _ ↦ ?_
  have ht₂ := blockTape h ht₁ hwf₂ hm₂ (by native_decide) (by native_decide)
  have hdi₂ : reg st₂.data .rdi = localAddr m 2088 := (hm₂.regs .rdi _ rfl).trans (eval_ptr0 2088)
  have hsi₂ : reg st₂.data .rsi = localAddr m 2744 := (hm₂.regs .rsi _ rfl).trans (eval_ptr0 2744)
  have hdx₂ : reg st₂.data .rdx = 47#64 := hm₂.regs .rdx _ rfl
  have hcx₂ : reg st₂.data .rcx = localAddr m 1344 :=
    (hm₂.regs .rcx _ rfl).trans ((hsv.1 .rbx rfl).trans ((hm₀.regs .rbx (.reg .rbx) rfl).trans hrbx))
  have hkeep {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 3920)
      (ha : o + n ≤ 1368 ∨ 2088 ≤ o) : FrSame m d.dmem st₂.data.dmem o n :=
    have hmiss : ((decide (8 ≤ o) || decide (o + n ≤ 0)) && true) = true := by simp [ho]
    (frSame_blk hwf hm₀ (by native_decide) (o := o) (n := n) (by omega) hmiss).trans
      ((hk₁ o n ho hn ha).trans (frSame_blk hwf₂ hm₂ (by native_decide) (by omega) hmiss))
  have hprod₂ := (hkeep (o := 2744) (n := 1128) (by native_decide) (by native_decide) (by native_decide)).ews hprod
    (by rw [Array.length_toList, hsize])
  have hx₂ := keptWord (hkeep (by native_decide) (by native_decide) (by native_decide)) hx
  have pre₂ : PolyEvalPre st₂.data := by
    have cx := ctx h (F := 3920) (by native_decide)
    have hn : 3920 + polyEvalStack ≤ verifyLayerStack := by native_decide
    have hO := calleeLocal h hW hf₂ hn (o := 2088) (n := 24) (by native_decide) (by native_decide)
    have hP := calleeLocal h hW hf₂ hn (o := 2744) (n := 1128) (by native_decide) (by native_decide)
    have hX := calleeLocal h hW hf₂ hn (o := 1344) (n := 24) (by native_decide) (by native_decide)
    rw [PolyEvalPre, EWResultOk, EWResultApart, hdi₂, hsi₂, hdx₂, hcx₂]
    exact ⟨cx.stackOk (hf₂.at_ h hW (by native_decide)) hn, by native_decide, ⟨⟨hP.1, hP.2.1⟩, hP.2.2.2.2.1⟩,
      ⟨hX.1, hX.2.1⟩, hX.2.2.2.2.1, ⟨⟨hO.1, hO.2.1⟩, hO.2.2.2.2.1⟩,
      noAlias g (by native_decide) (by native_decide) (by native_decide), noAlias g (by native_decide) (by native_decide) (by native_decide)⟩
  have hslice : slice st₂.data (localAddr m 2744) 47#64 = p := by
    unfold slice
    rw [show (47#64).toNat = p.toList.length by rw [Array.length_toList, hsize]; rfl,
      NativeRustcVm.ewsOf_of_ewsAt hprod₂, Array.toArray_toList]
  refine call_then hpc₂ hpe pre₂ fun st₃ hpc₃ hsp₃ hpost₃ ↦ ?_
  obtain ⟨hval, hso₃, hsv₃⟩ := hpost₃
  simp only [hdi₂, hsi₂, hdx₂, hcx₂, hslice, NativeRustcVm.ewOf_of_ewAt hx₂] at hval hso₃
  obtain ⟨hf₃, ht₃, hk₃⟩ := afterLocalCall h hW hf₂ ht₂ (by native_decide) (by native_decide) (by native_decide) hsv₃ hsp₃ hso₃
  have keep {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 3920)
      (ha : o + n ≤ 1368 ∨ 2088 ≤ o) (hk : o + n ≤ 2088 ∨ 2112 ≤ o) :
      FrSame m d.dmem st₃.data.dmem o n := (hkeep ho hn ha).trans (hk₃ o n ho hn hk)
  have hreg {r : Reg64} (hcs : calleeSaved r = true)
      (hR₂ : reg st₂.data r = reg st₁.data r) (hR₀ : reg st.data r = reg d r) :
      reg st₃.data r = reg d r := (hsv₃.1 r hcs).trans (hR₂.trans ((hsv.1 r hcs).trans hR₀))
  refine startAt (hpc₃.trans (by rw [Nat.add_assoc]; rfl)) (cont _ ⟨hf₃, ht₃, ?_, hval, ?_, ?_, ?_,
    (hreg rfl (hm₂.regs .r13 (.reg .r13) rfl) (hm₀.regs .r13 (.reg .r13) rfl)).trans hr13,
    (hreg rfl (hm₂.regs .r12 (.reg .r12) rfl) (hm₀.regs .r12 (.reg .r12) rfl)).trans hr12,
    (keep (o := 120) (n := 8) (by native_decide) (by native_decide) (by native_decide) (by native_decide)).word hcount (by native_decide),
    (hreg rfl (hm₂.regs .rbp (.reg .rbp) rfl) (hm₀.regs .rbp (.reg .rbp) rfl)).trans hrbp,
    (hsv₃.1 .r14 rfl).trans ((hm₂.regs .r14 _ rfl).trans (eval_ptr0 2088)), ?_⟩)
  · exact hargs.keep (keep (o := 8) (n := 208) (by native_decide) (by native_decide) (by native_decide) (by native_decide))
      (by native_decide) (by native_decide)
  · exact keptWord (keep (by native_decide) (by native_decide) (by native_decide) (by native_decide)) hkap
  · exact keptMu (keep (by native_decide) (by native_decide) (by native_decide) (by native_decide)) hmu
  · exact ((frSame_blk hwf₂ hm₂ (by native_decide) (by native_decide) (by native_decide)).trans
      (hk₃ 1368 720 (by native_decide) (by native_decide) (by native_decide))).bytes hzero (by rw [List.length_replicate])
  · exact (hsv₃.1 .r15 rfl).trans ((hm₂.regs .r15 (.reg .r15) rfl).trans
      ((hsv.1 .r15 rfl).trans ((hm₀.regs .r15 _ rfl).trans (eval_ptr0 1368))))

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
