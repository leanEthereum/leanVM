module

public import NativeRustcVmArm.Field.EqKernelScaled.Inner

/-!
# `eq_kernel_scaled` on AArch64: the steps a level is made of

`mid_step`: a block from `midS` (registers, and the frame's first 16 bytes) keeps the body.
`fill_step`: a block ending in `bl Scaled::fill`, run with region 1 coordinate `ℓ`, then the call:
the `Scaled` holds `Scaled.fill` of coordinate `ℓ`, the body kept. `loop_ctx`, `loop_start`,
`loop_end`: a level's pairs from a body with `out` holding the level's kernel to a body with
`out` holding the next level's.
-/

namespace NativeRustcVmArm.Field.EqKernelScaled

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt)

public section

theorem fb_toNat_add {m0 : MachineData} (hn : Nums m0) {j : Nat} (hj : j ≤ 112) :
    (fb m0 + BitVec.ofNat 64 j).toNat = (fb m0).toNat + j := by
  have := m0.regs.SP.toNat_lt; have := hn.fbv; have := hn.sp
  exact toNat_add_ofNat _ _ (by omega)

/-- The stack below the frame: `C ≤ 704` bytes for a callee. -/
theorem stackOk_fb {m0 st : MachineData} (hS : StackOk m0 816) (hb : BK m0 st) {C : Nat}
    (hC : C ≤ 704) : StackOk st C := by
  have := m0.regs.SP.toNat_lt
  have hfb : (fb m0).toNat = m0.regs.SP.toNat - 112 := NativeRustcVmArm.stackBelow_toNat (by
    have := hS.2.1; omega)
  have h816 := hS.2.1; have hal := hS.1
  have hsp : st.regs.SP.toNat = (fb m0).toNat := by
    rw [← UInt64.toNat_toBitVec, hb.sp]
  refine ⟨by omega, by omega, fun i hi ↦ hb.kept _ ?_⟩
  have e : st.regs.SP.toBitVec - BitVec.ofNat 64 C + BitVec.ofNat 64 i =
      m0.regs.SP.toBitVec - BitVec.ofNat 64 816 + BitVec.ofNat 64 (704 - C + i) := by
    rw [hb.sp]
    apply BitVec.eq_of_toNat_eq
    have h1 : (fb m0 - BitVec.ofNat 64 C).toNat = (fb m0).toNat - C := toNat_sub_ofNat (by omega)
    have h2 : (m0.regs.SP.toBitVec - BitVec.ofNat 64 816).toNat = m0.regs.SP.toNat - 816 :=
      toNat_sub_ofNat h816
    rw [toNat_add_ofNat _ _ (by omega), h1, toNat_add_ofNat _ _ (by omega), h2]
    omega
  rw [e]
  exact hS.2.2 _ (by omega)

/-- The frame's environment of a state. -/
abbrev fE (m0 st : MachineData) : Env := Env.ofMachine st [(fb m0, 112)]

theorem fE_wf {m0 st : MachineData} (hS : StackOk m0 816) (hk : Kept m0.dmem st.dmem) :
    (fE m0 st).WF := by
  obtain ⟨hmap, hnw, -⟩ := frame_ok hS (show 112 ≤ 816 by decide)
  exact Env.wf_of ⟨⟨fun i hi ↦ hk _ (hmap i hi), hnw⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem fE_match [Labels] {m0 st : MachineData} (hS : StackOk m0 816) (hb : BK m0 st) :
    Match (fE m0 st) midS st :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS (by decide) (by decide), trivial⟩
    (by show st.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 0; rw [hb.sp]; simp)
    trivial trivial trivial trivial

/-- Bytes outside the frame's `[lo, hi)` kept by a block writing only there. -/
theorem frame_keep [Labels] {m0 st m : MachineData} {S : SState} (hm : Match (fE m0 st) S m)
    (hwf : (fE m0 st).WF) {lo hi : Nat} (hw : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi)
    {p : BitVec 64} (hp : ¬((fb m0).toNat + lo ≤ p.toNat ∧ p.toNat < (fb m0).toNat + hi)) :
    m.dmem.get? p = st.dmem.get? p :=
  hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb', h1, h2⟩ ↦ by
    obtain ⟨hr, hlo, hoff⟩ := hw w hw'
    rw [hr] at hb'
    change some (fb m0, 112) = some (b, sz) at hb'
    cases hb'
    exact hp ⟨by omega, by omega⟩

section
variable [Host]

/-- **A block from `midS`** writing the frame's first 16 bytes at most keeps the body. -/
theorem mid_step {m0 : MachineData} (hn : Nums m0) (hS : StackOk m0 816) {ds : List Directive}
    {kk : Nat} {S' : SState} {x : Exit} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog kk) (hx : exec ds midS = some (S', x)) (hsp' : S'.sp = .ptr 0 0)
    (hw : ∀ w ∈ S'.mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 16) {s : MachineState}
    (hpc : s.pc = Host.addrOf kk) (hb : BK m0 s.data)
    (cont : ∀ st', Match (fE m0 s.data) S' st'.data →
      PcOk (fE m0 s.data) x (Host.addrOf (kk + ds.length)) st' → BK m0 st'.data →
      (∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 16) →
        st'.data.dmem.get? p = s.data.dmem.get? p) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R s := by
  have hwf := fE_wf hS hb.kept
  have hm := fE_match hS hb
  refine exec_at hk hx hwf hpc hm fun st' hm' hpc' ↦ ?_
  have hkeep : ∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 16) →
      st'.data.dmem.get? p = s.data.dmem.get? p := fun p hp ↦
    frame_keep hm' hwf (lo := 0) hw (by simpa using hp)
  refine cont st' hm' hpc' ?_ hkeep
  refine hb.step ?_ (fun j h1 h2 ↦ hkeep _ ?_) (fun p hp ↦ hkeep p fun h ↦ hp (frame_out hn
    ⟨h.1, by omega⟩)) (fun p h ↦ hm'.kept hwf p h)
  · apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hsp', hb.sp]
    show fb m0 + BitVec.ofInt 64 0 = _
    simp
  · rw [fb_toNat_add hn (by omega)]; omega

end


theorem pt_not_out {m0 : MachineData} (hn : Nums m0) {x : Nat} (hx : x < 16 * np m0) :
    ¬Out m0 (pt m0 + BitVec.ofNat 64 x) := by
  have := m0.regs.SP.toNat_lt
  have hpw := hn.pw; have hps := hn.ps; have hpo := hn.po; have hcp := hn.cp; have := hn.sp
  have hcw := hn.cw; have how := hn.ow
  have e := toNat_add_ofNat (pt m0) x (by omega)
  rintro (h | h | h)
  · rw [Sym.inRange_iff (by omega), e] at h; omega
  · rw [NativeRustcVm.Field.scaledBytes_val, Sym.inRange_iff (by omega), e] at h; omega
  · rw [eqKernelScaledStack_eq, Sym.inRange_iff
      (by rw [NativeRustcVmArm.stackBelow_toNat hn.sp]; omega),
      NativeRustcVmArm.stackBelow_toNat hn.sp, e] at h
    omega

theorem apart_aux {c f sp : Nat} (hcs : c + 22528 ≤ sp - 816 ∨ sp ≤ c) (hfb : f = sp - 112)
    (h : 816 ≤ sp) : c + 22528 ≤ f - 272 ∨ f - 272 + 272 ≤ c := by
  subst hfb
  rw [Nat.sub_sub]
  rcases hcs with h1 | h1
  · left; exact Nat.le_trans h1 (Nat.sub_le_sub_left (by decide) _)
  · right
    have : sp - (112 + 272) + 272 ≤ sp := by omega
    exact Nat.le_trans this h1

/-- Coordinate `ℓ` in a body's memory. -/
theorem rr_ewOf {m0 st : MachineData} (hn : Nums m0) (hb : BK m0 st) {l : Nat} (hl : l < np m0) :
    ewOf st.dmem (pt m0 + BitVec.ofNat 64 (16 * l)) = rr m0 l := by
  rw [rr_eq m0 hl, NativeRustcVm.getElem_ewsOf]
  refine NativeRustcVm.ewOf_congr fun i hi ↦ ?_
  rw [NativeRustcVm.addr_add]
  exact hb.same _ (pt_not_out hn (by omega))

section
variable [Host]

/-- The environment of a fill block: the frame, coordinate `ℓ`. -/
abbrev cE (m0 st : MachineData) (l : Nat) : Env :=
  Env.ofMachine st [(fb m0, 112), (pt m0 + BitVec.ofNat 64 (16 * l), 16)]

/-- **A call of `Scaled::fill`** with coordinate `ℓ`. -/
theorem fill_step {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hn : Nums m0)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {bF : List Directive} {kF : Nat} {known : List (XReg × Sym)} {SF : SState} {lF : Label}
    {R : MachineState → Prop} (hk : bF.IsInfixAt Host.prog kF)
    (hx : exec bF (init [(112, true), (16, false)] (.ptr 0 0) known) = some (SF, .call lF))
    (hl : lF = NativeRustcVmArm.Vm.ScaledFill.entryLabel)
    (h0 : SF.reg .X0 = some (.reg .X20)) (h1 : SF.reg .X1 = some (.load 1 0 8))
    (h2 : SF.reg .X2 = some (.load 1 8 8)) (hmem : SF.mem = []) (hsp : SF.sp = .ptr 0 0)
    {l : Nat} (hlt : l < np m0) {s : MachineState} (hpc : s.pc = Host.addrOf kF)
    (hb : BK m0 s.data) (h20 : s.data.regs.X20.toBitVec = sc m0)
    (hknown : AllOf (fun p ↦ (s.data.regs.getXReg p.1).toBitVec = p.2.eval (cE m0 s.data l)) known)
    (cont : ∀ s2 : MachineState, s2.pc = Host.addrOf (kF + bF.length) → BK m0 s2.data →
      NativeRustcVm.Field.ScaledAt s2.data.dmem (sc m0) (Scaled.fill (rr m0 l)) →
      (∀ r v, calleeSaved r = true → SF.reg r = some v →
        (s2.data.regs.getXReg r).toBitVec = v.eval (cE m0 s.data l)) →
      (∀ p, ¬InRange (sc m0) 22528 p → ¬(m0.regs.SP.toNat - 816 ≤ p.toNat ∧ p.toNat < (fb m0).toNat) →
        s2.data.dmem.get? p = s.data.dmem.get? p) →
      Eventually (step1 Host.exe) R s2) :
    Eventually (step1 Host.exe) R s := by
  have hS : StackOk m0 816 := hpre.1
  have := m0.regs.SP.toNat_lt
  have hfb := hn.fbv; have h816 := hn.sp; have hpw := hn.pw; have hps := hn.ps
  have hcs := hn.cs; have hcw := hn.cw; have hcp := hn.cp
  set a := pt m0 + BitVec.ofNat 64 (16 * l) with ha
  have hA : a.toNat = (pt m0).toNat + 16 * l := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmapF, hnwF, -⟩ := frame_ok hS (show 112 ≤ 816 by decide)
  have hwf : (cE m0 s.data l).WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hb.kept _ (hmapF i hi), hnwF⟩,
      ⟨fun i hi ↦ ?_, by show a.toNat + 16 ≤ 2 ^ 64; omega⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (fb m0).toNat + 112 ≤ a.toNat ∨ a.toNat + 16 ≤ (fb m0).toNat
        omega))
    rw [NativeRustcVm.addr_add]
    exact hb.kept _ (hpre.2.2.1.1.1 _ (by show 16 * l + i < 16 * np m0; omega))
  have hm : Match (cE m0 s.data l) (init [(112, true), (16, false)] (.ptr 0 0) known) s.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS (by decide) (by decide), rfl,
      fun h ↦ absurd h Bool.false_ne_true, trivial⟩
      (by show s.data.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 0; rw [hb.sp]; simp)
      hknown trivial trivial trivial
  refine exec_at hk hx hwf hpc hm fun s1 hm1 hpc1 ↦ ?_
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf hmem
  have hsp1 : s1.data.regs.SP.toBitVec = fb m0 := by
    rw [hm1.sp, hsp]; show fb m0 + BitVec.ofInt 64 0 = _; simp
  have hb1 : BK m0 s1.data :=
    ⟨hsp1, by rw [hd1]; exact hb.frame, fun p hp ↦ by rw [hd1]; exact hb.same p hp,
      by rw [hd1]; exact hb.kept⟩
  have hX0 : s1.data.regs.X0.toBitVec = sc m0 := by
    show (s1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ h0]; exact h20
  have hsb : (stackBelow s1.data 272).toNat = (fb m0).toNat - 272 := by
    unfold stackBelow; rw [hsp1]; exact toNat_sub_ofNat (by omega)
  have hpre1 : ScaledFillPre s1.data := by
    refine ⟨stackOk_fb hS hb1 (by decide), ?_, ?_⟩
    · rw [hX0]
      exact ⟨fun i hi ↦ hb1.kept _ (hpre.2.2.2.2.2.1.1 i hi), hpre.2.2.2.2.2.1.2⟩
    · rw [hX0]
      unfold OffStack Apart
      rw [show scaledFillStack = 272 from rfl, hsb, NativeRustcVm.Field.scaledBytes_val]
      exact apart_aux hcs hfb h816
  rw [hl] at hpc1
  refine call_then hpc1 hfill hpre1 fun s2 hpc2 hq ↦ ?_
  obtain ⟨hscl, hch, hsv⟩ := hq
  have hkeep : ∀ p, ¬InRange (sc m0) 22528 p →
      ¬(m0.regs.SP.toNat - 816 ≤ p.toNat ∧ p.toNat < (fb m0).toNat) →
      s2.data.dmem.get? p = s.data.dmem.get? p := fun p h1' h2' ↦ by
    rw [← hd1]
    refine hch p fun h ↦ ?_
    rcases h with h | h
    · rw [hX0, NativeRustcVm.Field.scaledBytes_val] at h; exact h1' h
    · rw [show scaledFillStack = 272 from rfl, Sym.inRange_iff (by rw [hsb]; omega), hsb] at h
      exact h2' ⟨by omega, by omega⟩
  have hb2 : BK m0 s2.data := by
    refine hb.step (UInt64.toBitVec_inj.mp (by rw [hsv.2.1, hsp1, hb.sp])) (fun j hj1 hj2 ↦ ?_)
      (fun p hp ↦ hkeep p (fun h ↦ hp (Or.inr (Or.inl (by
        rwa [NativeRustcVm.Field.scaledBytes_val])))) fun h ↦ hp (out_stack hn h.1 (by omega)))
      (fun p h ↦ hsv.2.2 p (by rw [hd1]; exact h))
    refine hkeep _ (by
      have := (frame_not hn (show j < 112 by omega)).2
      rwa [NativeRustcVm.Field.scaledBytes_val] at this) ?_
    rw [fb_toNat_add hn (by omega)]; omega
  refine cont s2 (hpc2.trans rfl) hb2 ?_ (fun r v hr hv ↦ by
    rw [hsv.1 r hr]; exact hm1.regs r v hv) hkeep
  have hr : (⟨s1.data.regs.X1, s1.data.regs.X2⟩ : EW) = rr m0 l := by
    have e := ewOf_loads (cE m0 s.data l) 1 0
    have eb : (cE m0 s.data l).base 1 = a := rfl
    rw [eb, add_ofNat_zero] at e
    have e1 : s1.data.regs.X1 = UInt64.ofBitVec ((cE m0 s.data l).load 1 0 8) :=
      UInt64.toBitVec_inj.mp (hm1.regs .X1 _ h1)
    have e2 : s1.data.regs.X2 = UInt64.ofBitVec ((cE m0 s.data l).load 1 (0 + 8) 8) :=
      UInt64.toBitVec_inj.mp (hm1.regs .X2 _ h2)
    rw [e1, e2, ← e]
    exact rr_ewOf hn hb hlt
  have := hscl
  rw [hX0] at this
  rw [← hr]
  exact this

end




/-! ## A level's pairs -/

/-- Level `ℓ`'s loop. -/
abbrev ctx (m0 : MachineData) (l : Nat) : LoopCtx :=
  ⟨out m0, sc m0, fb m0, 2 ^ l, rr m0 l, (KS m0 l).toList⟩

theorem pow_le_len {m0 : MachineData} (hle : 2 ^ np m0 ≤ len m0) {l : Nat} (hl : l < np m0) :
    2 * 2 ^ l ≤ len m0 := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show l + 1 ≤ np m0 from hl)
  rw [Nat.pow_succ] at this
  omega

theorem loop_ok {m0 st : MachineData} (hpre : EqKernelScaledPre m0) (hn : Nums m0)
    (hle : 2 ^ np m0 ≤ len m0) {l : Nat} (h8 : 8 ≤ l) (hl : l < np m0) (hb : BK m0 st)
    (h20 : st.regs.X20.toBitVec = sc m0)
    (hscl : NativeRustcVm.Field.ScaledAt st.dmem (sc m0) (Scaled.fill (rr m0 l))) :
    LoopOk (ctx m0 l) st := by
  have hS : StackOk m0 816 := hpre.1
  have := m0.regs.SP.toNat_lt
  have hfb := hn.fbv; have h816 := hn.sp; have how := hn.ow; have hos := hn.os
  have hco := hn.co; have hcw := hn.cw; have hal := hn.al
  have h2 := pow_le_len hle hl
  have hsm : 2 ^ l < 2 ^ 58 := Nat.pow_lt_pow_right (by decide) (by have := hn.np14; omega)
  obtain ⟨hmapF, hnwF, -⟩ := frame_ok hS (show 112 ≤ 816 by decide)
  refine ⟨length_KS m0 h8 hl.le, Nat.two_pow_pos l, hsm, by show (out m0).toNat + 32 * 2 ^ l ≤ 2 ^ 64; omega, hnwF,
    frame_aligned hS (by decide) (by decide), hcw, ?_, ?_, hb.sp,
    fun i hi ↦ hb.kept _ (hpre.2.2.2.1.1.1 i (by
      have : i < 32 * 2 ^ l := hi
      show i < 16 * len m0; omega)),
    fun i hi ↦ hb.kept _ (hmapF i hi),
    fun i hi ↦ hb.kept _ (hpre.2.2.2.2.2.1.1 i (by rw [NativeRustcVm.Field.scaledBytes_val]; exact hi)),
    h20, hscl⟩
  · show (out m0).toNat + 32 * 2 ^ l ≤ (fb m0).toNat ∨ (fb m0).toNat + 112 ≤ (out m0).toNat
    omega
  · show (out m0).toNat + 32 * 2 ^ l ≤ (sc m0).toNat ∨ (sc m0).toNat + 22528 ≤ (out m0).toNat
    omega

/-- The pairs' start. -/
theorem pinv0 {m0 st : MachineData} {P Q C : XReg} {l : Nat} (hok : LoopOk (ctx m0 l) st)
    (hker : EWsAt st.dmem (out m0) (KS m0 l).toList)
    (hP : (st.regs.getXReg P).toBitVec = out m0 + BitVec.ofNat 64 8)
    (hQ : (st.regs.getXReg Q).toBitVec = out m0 + BitVec.ofNat 64 (16 * 2 ^ l + 8))
    (hC : (st.regs.getXReg C).toBitVec = BitVec.ofNat 64 (2 ^ l)) :
    PInv (ctx m0 l) st P Q C 0 st :=
  ⟨hok.pos, rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ h, by simpa using hP,
    by simpa using hQ, by simpa using hC, by rw [halfF_zero]; exact hker,
    by simp [EWsAt, NativeRustcVm.BytesAt]⟩

/-- **The pairs done**: the body kept, `out` the next level's kernel. -/
theorem loop_end {m0 s0 st : MachineData} {P Q C : XReg} (hn : Nums m0)
    (hle : 2 ^ np m0 ≤ len m0) {l : Nat} (h8 : 8 ≤ l)
    (hl : l < np m0) (hok : LoopOk (ctx m0 l) s0) (hb : BK m0 s0)
    (hD : PDone (ctx m0 l) s0 P Q C st) :
    BK m0 st ∧ EWsAt st.dmem (out m0) (KS m0 (l + 1)).toList := by
  have := m0.regs.SP.toNat_lt
  have hoF : (out m0).toNat + 32 * 2 ^ l ≤ (fb m0).toNat ∨ (fb m0).toNat + 112 ≤ (out m0).toNat :=
    hok.oF
  have how : (out m0).toNat + 32 * 2 ^ l ≤ 2 ^ 64 := hok.ow
  have hin : ∀ p, InRange (out m0) (32 * 2 ^ l) p → InRange (out m0) (16 * len m0) p := by
    intro p hp
    have hlen := hn.ow
    have h2 := pow_le_len hle hl
    rw [Sym.inRange_iff how] at hp
    rw [Sym.inRange_iff hlen]
    show (out m0).toNat ≤ p.toNat ∧ p.toNat < (out m0).toNat + 16 * len m0
    omega
  refine ⟨hb.step (hD.sp) (fun j h1 h2 ↦ hD.same _ ?_) (fun p hp ↦ hD.same p fun h ↦ hp (Or.inl
      (hin p h))) hD.kept, ?_⟩
  · rw [Sym.inRange_iff how]
    rw [fb_toNat_add hn (by omega)]
    show ¬((out m0).toNat ≤ (fb m0).toNat + j ∧ (fb m0).toNat + j < (out m0).toNat + 32 * 2 ^ l)
    omega
  · rw [KS_succ_list m0 h8 hl, NativeRustcVm.ewsAt_append]
    refine ⟨hD.low, ?_⟩
    rw [List.length_map, length_KS m0 h8 hl.le]
    exact hD.high

section
variable [Host]

/-- **A level's set-up and pairs**: the set-up block (`P`, `Q` the two halves' first entries plus 8,
`oS` the high half's offset), then the pairs; at the end the body kept, `out` the next level's
kernel, the callee-saved registers but `P`, `Q`, `C` kept, memory outside `out` kept. -/
theorem su_loop {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hn : Nums m0)
    (hle : 2 ^ np m0 ≤ len m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {P Q C : XReg} {su hd tl : List Directive} {ks : Nat} {lb : Label} {S0 S1 S2 : SState} {oS : Sym}
    (hP : P ∈ calleeRegs) (hQ : Q ∈ calleeRegs) (hC : C ∈ calleeRegs)
    (hPQ : P ≠ Q) (hPC : P ≠ C) (hQC : Q ≠ C) (hP20 : P ≠ .X20) (hQ20 : Q ≠ .X20)
    (hC20 : C ≠ .X20)
    (hks : su.IsInfixAt Host.prog ks) (hhd : hd.IsInfixAt Host.prog (ks + su.length))
    (htl : tl.IsInfixAt Host.prog (ks + su.length + hd.length))
    (hlb : Labels.label lb = Host.addrOf (ks + su.length))
    (hsx : exec su midS = some (S0, .fall)) (hs0 : S0.mem = []) (hsp0 : S0.sp = .ptr 0 0)
    (hsP : S0.reg P = some (.bin .add .W64 (.reg .X21) (.lit 8)))
    (hsQ : S0.reg Q = some (.bin .add .W64 (.bin .add .W64 (.reg .X21) (.lit 8)) oS))
    (hsk : ∀ r ∈ calleeRegs, r ≠ P → r ≠ Q → S0.reg r = some (.reg r))
    (hhx : exec hd (hdS P) = some (S1, .call NativeRustcVmArm.Vm.ScaledMul.entryLabel))
    (hhf : hdOk P S1 = true)
    (htx : exec tl (tlS P Q) = some (S2, .cond (.not (.cmp .eq .W64 (.reg C) (.lit 1))) lb))
    (htf : tlOk P Q C S2 = true)
    {l : Nat} (h8 : 8 ≤ l) (hl : l < np m0) {s : MachineState} (hpc : s.pc = Host.addrOf ks)
    (hb : BK m0 s.data) (hker : EWsAt s.data.dmem (out m0) (KS m0 l).toList)
    (h20 : s.data.regs.X20.toBitVec = sc m0) (h21 : s.data.regs.X21.toBitVec = out m0)
    (hCv : (s.data.regs.getXReg C).toBitVec = BitVec.ofNat 64 (2 ^ l))
    (hoS : oS.eval (fE m0 s.data) = BitVec.ofNat 64 (16 * 2 ^ l))
    (hscl : NativeRustcVm.Field.ScaledAt s.data.dmem (sc m0) (Scaled.fill (rr m0 l))) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (ks + su.length + hd.length + tl.length) ∧
      BK m0 s'.data ∧ EWsAt s'.data.dmem (out m0) (KS m0 (l + 1)).toList ∧
      (∀ r, calleeSaved r = true → r ≠ P → r ≠ Q → r ≠ C →
        s'.data.regs.getXReg r = s.data.regs.getXReg r) ∧
      (∀ p, ¬InRange (out m0) (16 * len m0) p → s'.data.dmem.get? p = s.data.dmem.get? p)) s := by
  have hS : StackOk m0 816 := hpre.1
  have hwf := fE_wf hS hb.kept
  have hm := fE_match hS hb
  refine exec_at hks hsx hwf hpc hm fun s1 hm1 hpc1 ↦ ?_
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf hs0
  have hb1 : BK m0 s1.data :=
    hb.step (UInt64.toBitVec_inj.mp (by rw [hm1.sp, hsp0, hb.sp]; show fb m0 + BitVec.ofInt 64 0 = _; simp))
      (fun _ _ _ ↦ by rw [hd1]) (fun _ _ ↦ by rw [hd1]) (by rw [hd1]; exact fun _ h ↦ h)
  have hreg1 : ∀ r, calleeSaved r = true → r ≠ P → r ≠ Q →
      s1.data.regs.getXReg r = s.data.regs.getXReg r := fun r hr h1 h2 ↦
    UInt64.toBitVec_inj.mp (hm1.regs r _ (hsk r (mem_calleeRegs hr) h1 h2))
  have hok := loop_ok hpre hn hle h8 hl hb1
    (by rw [show s1.data.regs.X20 = s1.data.regs.getXReg .X20 from rfl, hreg1 .X20 rfl
      (Ne.symm hP20) (Ne.symm hQ20)]; exact h20)
    (by rw [hd1]; exact hscl)
  have hI := pinv0 (P := P) (Q := Q) (C := C) hok (by rw [hd1]; exact hker)
    (by
      rw [hm1.regs P _ hsP]
      show BinOp.apply .add .W64 (s.data.regs.getXReg .X21).toBitVec (BitVec.ofNat 64 8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show (s.data.regs.getXReg .X21) = s.data.regs.X21 from rfl, h21])
    (by
      rw [hm1.regs Q _ hsQ]
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (s.data.regs.getXReg .X21).toBitVec
        (BitVec.ofNat 64 8)) (oS.eval (fE m0 s.data)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show (s.data.regs.getXReg .X21) = s.data.regs.X21 from rfl, h21, hoS, BitVec.add_assoc,
        BitVec.add_comm (BitVec.ofNat 64 8), ← BitVec.add_assoc, NativeRustcVm.addr_add])
    (by rw [hreg1 C (callee_of_mem hC) hPC.symm hQC.symm]; exact hCv)
  have hpc1' : s1.pc = Host.addrOf (ks + su.length) := hpc1
  refine Eventually.mono (pairs hP hQ hC hPQ hPC hP20 hQ20 hC20 hhd htl hlb hmul hhx hhf htx htf hok
    hpc1' hI) fun s' ⟨hpc', hD⟩ ↦ ?_
  obtain ⟨hb', hker'⟩ := loop_end hn hle h8 hl hok hb1 hD
  refine ⟨hpc', hb', hker', fun r hr h1 h2 h3 ↦ (hD.regs r hr h1 h2 h3).trans (hreg1 r hr h1 h2),
    fun p hp ↦ ?_⟩
  rw [hD.same p fun h ↦ hp ?_, hd1]
  have how := hn.ow
  have h2 := pow_le_len hle hl
  have hOw : (out m0).toNat + 32 * 2 ^ l ≤ 2 ^ 64 := hok.ow
  have h' : InRange (out m0) (32 * 2 ^ l) p := h
  rw [Sym.inRange_iff hOw] at h'
  rw [Sym.inRange_iff how]
  omega

end

end

end NativeRustcVmArm.Field.EqKernelScaled
