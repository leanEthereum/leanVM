module

public import NativeRustcVmArm.Field.EqKernelScaled.Inner
public meta import NativeRustcVmArm.Spec.Scaled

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

theorem fb_toNat_add {m0 : MachineData} (hn : Nums m0) {j : Nat} (hj : j ≤ 128) :
    (fb m0 + BitVec.ofNat 64 j).toNat = (fb m0).toNat + j := by
  have := m0.regs.SP.toNat_lt; have := hn.fbv; have := hn.sp
  exact toNat_add_ofNat _ _ (by omega)

/-- The stack below the frame: `C ≤ 720` bytes for a callee. -/
theorem stackOk_fb {m0 st : MachineData} (hS : StackOk m0 848) (hb : BK m0 st) {C : Nat}
    (hC : C ≤ 720) : StackOk st C := by
  have := m0.regs.SP.toNat_lt
  have hfb : (fb m0).toNat = m0.regs.SP.toNat - 128 := NativeRustcVmArm.stackBelow_toNat (by
    have := hS.2.1; omega)
  have h848 := hS.2.1; have hal := hS.1
  have hsp : st.regs.SP.toNat = (fb m0).toNat := by
    rw [← UInt64.toNat_toBitVec, hb.sp]
  refine ⟨by omega, by omega, fun i hi ↦ hb.kept _ ?_⟩
  have e : st.regs.SP.toBitVec - BitVec.ofNat 64 C + BitVec.ofNat 64 i =
      m0.regs.SP.toBitVec - BitVec.ofNat 64 848 + BitVec.ofNat 64 (720 - C + i) := by
    rw [hb.sp]
    apply BitVec.eq_of_toNat_eq
    have h1 : (fb m0 - BitVec.ofNat 64 C).toNat = (fb m0).toNat - C := toNat_sub_ofNat (by omega)
    have h2 : (m0.regs.SP.toBitVec - BitVec.ofNat 64 848).toNat = m0.regs.SP.toNat - 848 :=
      toNat_sub_ofNat h848
    rw [toNat_add_ofNat _ _ (by omega), h1, toNat_add_ofNat _ _ (by omega), h2]
    omega
  rw [e]
  exact hS.2.2 _ (by omega)

/-- The frame's environment of a state. -/
abbrev fE (m0 st : MachineData) : Env := Env.ofMachine st [(fb m0, 128)]

theorem fE_wf {m0 st : MachineData} (hS : StackOk m0 848) (hk : Kept m0.dmem st.dmem) :
    (fE m0 st).WF := by
  obtain ⟨hmap, hnw, -⟩ := frame_ok hS (show 128 ≤ 848 by native_decide)
  exact Env.wf_of ⟨⟨fun i hi ↦ hk _ (hmap i hi), hnw⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem fE_match [Labels] {m0 st : MachineData} (hS : StackOk m0 848) (hb : BK m0 st) :
    Match (fE m0 st) midS st :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS (by native_decide) (by native_decide), trivial⟩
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
    change some (fb m0, 128) = some (b, sz) at hb'
    cases hb'
    exact hp ⟨by omega, by omega⟩

theorem pt_not_out {m0 : MachineData} (hn : Nums m0) {x : Nat} (hx : x < 24 * np m0) :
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

theorem apart_aux {c f sp : Nat} (hcs : c + 50688 ≤ sp - 848 ∨ sp ≤ c) (hfb : f = sp - 128)
    (h : 848 ≤ sp) : c + 50688 ≤ f - 208 ∨ f - 208 + 208 ≤ c := by
  omega

/-- Coordinate `ℓ` in a body's memory. -/
theorem rr_ewOf {m0 st : MachineData} (hn : Nums m0) (hb : BK m0 st) {l : Nat} (hl : l < np m0) :
    ewOf st.dmem (pt m0 + BitVec.ofNat 64 (24 * l)) = rr m0 l := by
  rw [rr_eq m0 hl, NativeRustcVm.getElem_ewsOf]
  refine NativeRustcVm.ewOf_congr fun i hi ↦ ?_
  rw [NativeRustcVm.addr_add]
  exact hb.same _ (pt_not_out hn (by omega))

section
variable [Host]

/-- The environment of a fill block: the frame, coordinate `ℓ`. -/
abbrev cE (m0 st : MachineData) (l : Nat) : Env :=
  Env.ofMachine st [(fb m0, 128), (pt m0 + BitVec.ofNat 64 (24 * l), 16)]

/-- A placed block with known register expressions and no stores. -/
theorem regs_step {m0 : MachineData} (hS : StackOk m0 848) {ds : List Directive}
    {kk : Nat} {S' : SState} {x : Exit} {R : MachineState → Prop} {known : List (XReg × Sym)}
    (hk : ds.IsInfixAt Host.prog kk) (hx : exec ds (knownS known) = some (S', x))
    (hsp : S'.sp = .ptr 0 0) (hm' : S'.mem = []) {s : MachineState}
    (hpc : s.pc = Host.addrOf kk) (hb : BK m0 s.data)
    (hknown : AllOf (fun p ↦ (s.data.regs.getXReg p.1).toBitVec = p.2.eval (fE m0 s.data)) known)
    (cont : ∀ st', Match (fE m0 s.data) S' st'.data →
      PcOk (fE m0 s.data) x (Host.addrOf (kk + ds.length)) st' → BK m0 st'.data →
      st'.data.dmem = s.data.dmem → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R s := by
  have hwf := fE_wf hS hb.kept
  have hm : Match (fE m0 s.data) (knownS known) s.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS (by native_decide) (by native_decide), trivial⟩
      (by show s.data.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 0; rw [hb.sp]; simp)
      hknown trivial trivial trivial
  refine exec_at hk hx hwf hpc hm fun st hm1 hpc1 ↦ ?_
  have hd := hm1.dmem_eq hwf hm'
  have hs : st.data.regs.SP.toBitVec = fb m0 := by
    rw [hm1.sp, hsp]; show fb m0 + BitVec.ofInt 64 0 = _; simp
  exact cont st hm1 hpc1
    ⟨hs, by rw [hd]; exact hb.frame, fun p hp ↦ by rw [hd]; exact hb.same p hp,
      by rw [hd]; exact hb.kept⟩ hd

/-- A placed fill receives the coordinate's address and changes only the tables and callee stack. -/
theorem fill_step {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hn : Nums m0)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost)
    {d : List Directive} {k : Nat} {known : List (XReg × Sym)} {S : SState} {arg : Sym}
    {R : MachineState → Prop} (hk : d.IsInfixAt Host.prog k)
    (hx : exec d (knownS known) = some (S, .call NativeRustcVmArm.Vm.ScaledFill.entryLabel))
    (h0 : S.reg .X0 = some (.reg .X20)) (h1 : S.reg .X1 = some arg)
    (hsp : S.sp = .ptr 0 0) (hm : S.mem = [])
    {l : Nat} (hl : l < np m0) {s : MachineState} (hpc : s.pc = Host.addrOf k)
    (hb : BK m0 s.data) (h20 : s.data.regs.X20.toBitVec = sc m0)
    (harg : arg.eval (fE m0 s.data) = pt m0 + BitVec.ofNat 64 (24 * l))
    (hknown : AllOf (fun p ↦ (s.data.regs.getXReg p.1).toBitVec = p.2.eval (fE m0 s.data)) known)
    (cont : ∀ s2 : MachineState, s2.pc = Host.addrOf (k + d.length) → BK m0 s2.data →
      NativeRustcVm.Field.ScaledAt s2.data.dmem (sc m0) (Scaled.fill (rr m0 l)) →
      (∀ r v, calleeSaved r = true → S.reg r = some v →
        (s2.data.regs.getXReg r).toBitVec = v.eval (fE m0 s.data)) →
      (∀ p, ¬InRange (sc m0) 50688 p → ¬(m0.regs.SP.toNat - 848 ≤ p.toNat ∧ p.toNat < (fb m0).toNat) →
        s2.data.dmem.get? p = s.data.dmem.get? p) → Eventually (step1 Host.exe) R s2) :
    Eventually (step1 Host.exe) R s := by
  have hS : StackOk m0 848 := hpre.1
  have := m0.regs.SP.toNat_lt
  have hfb := hn.fbv; have h848 := hn.sp; have hpw := hn.pw; have hps := hn.ps
  have hcs := hn.cs; have hcw := hn.cw
  let a := pt m0 + BitVec.ofNat 64 (24 * l)
  have hA : a.toNat = (pt m0).toNat + 24 * l := toNat_add_ofNat _ _ (by omega)
  refine regs_step hS hk hx hsp hm hpc hb hknown fun s1 hm1 hpc1 hb1 hd1 ↦ ?_
  have hX0 : s1.data.regs.X0.toBitVec = sc m0 := (hm1.regs _ _ h0).trans h20
  have hX1 : s1.data.regs.X1.toBitVec = a := (hm1.regs _ _ h1).trans harg
  have hsb : (stackBelow s1.data 208).toNat = (fb m0).toNat - 208 := by
    unfold stackBelow; rw [hb1.sp]; exact toNat_sub_ofNat (by omega)
  have hmA : Mapped s1.data.dmem a 24 := fun i hi ↦ by
    rw [show a = pt m0 + BitVec.ofNat 64 (24 * l) from rfl, addr_add]
    exact hb1.kept _ (hpre.2.2.1.1.1 _ (by show 24 * l + i < 24 * np m0; omega))
  have hpre1 : ScaledFillPre s1.data := by
    refine ⟨stackOk_fb hS hb1 (by native_decide), ?_, ?_, ?_, ?_⟩
    · rw [hX0]
      exact ⟨fun i hi ↦ hb1.kept _ (hpre.2.2.2.2.2.1.1 i hi), hpre.2.2.2.2.2.1.2⟩
    · rw [hX0]
      unfold OffStack Apart
      rw [show scaledFillStack = 208 from rfl, hsb, NativeRustcVm.Field.scaledBytes_val]
      exact apart_aux hcs hfb h848
    · rw [hX1]; exact ⟨hmA, by show a.toNat + 24 ≤ 2 ^ 64; omega⟩
    · unfold OffStack Apart
      rw [hX1, show scaledFillStack = 208 from rfl, hsb, hA]
      omega
  refine call_then hpc1 hfill hpre1 fun s2 hpc2 ⟨hscl, hch, hsv⟩ ↦ ?_
  have hkeep : ∀ p, ¬InRange (sc m0) 50688 p →
      ¬(m0.regs.SP.toNat - 848 ≤ p.toNat ∧ p.toNat < (fb m0).toNat) →
      s2.data.dmem.get? p = s.data.dmem.get? p := fun p h1' h2' ↦ by
    rw [← hd1]
    refine hch p fun h ↦ ?_
    rcases h with h | h
    · rw [hX0, NativeRustcVm.Field.scaledBytes_val] at h; exact h1' h
    · rw [show scaledFillStack = 208 from rfl, Sym.inRange_iff (by rw [hsb]; omega), hsb] at h
      exact h2' ⟨by omega, by omega⟩
  have hb2 : BK m0 s2.data := by
    refine hb.step (UInt64.toBitVec_inj.mp (by rw [hsv.2.1, hb1.sp, hb.sp])) (fun j hj1 hj2 ↦ ?_)
      (fun p hp ↦ hkeep p (fun h ↦ hp (Or.inr (Or.inl (by
        rwa [NativeRustcVm.Field.scaledBytes_val])))) fun h ↦ hp (out_stack hn h.1 (by omega)))
      (fun p h ↦ hsv.2.2 p (by rw [hd1]; exact h))
    refine hkeep _ (by
      have := (frame_not hn (show j < 128 by omega)).2
      rwa [NativeRustcVm.Field.scaledBytes_val] at this) ?_
    rw [fb_toNat_add hn (by omega)]; omega
  refine cont s2 hpc2 hb2 ?_ (fun r v hr hv ↦ by rw [hsv.1 r hr]; exact hm1.regs r v hv) hkeep
  have hcoord := NativeRustcVm.ewAt_of_mapped hmA
  rw [rr_ewOf hn hb1 hl] at hcoord
  rw [hX0, hX1] at hscl
  exact hscl _ hcoord

end

/-! ## Completing one level -/

/-- Level `ℓ`'s loop. -/
abbrev ctx (m0 : MachineData) (l : Nat) : LoopCtx :=
  ⟨out m0, sc m0, fb m0, 2 ^ l, rr m0 l, (KS m0 l).toList⟩

theorem pow_le_len {m0 : MachineData} (hle : 2 ^ np m0 ≤ len m0) {l : Nat} (hl : l < np m0) :
    2 * 2 ^ l ≤ len m0 := by
  have := Nat.pow_le_pow_right (show 0 < 2 by native_decide) (show l + 1 ≤ np m0 from hl)
  rw [Nat.pow_succ] at this
  omega

theorem loop_ok {m0 st : MachineData} (hpre : EqKernelScaledPre m0) (hn : Nums m0)
    (hle : 2 ^ np m0 ≤ len m0) {l : Nat} (h8 : 8 ≤ l) (hl : l < np m0) (hb : BK m0 st)
    (h20 : st.regs.X20.toBitVec = sc m0)
    (hscl : NativeRustcVm.Field.ScaledAt st.dmem (sc m0) (Scaled.fill (rr m0 l))) :
    LoopOk (ctx m0 l) st := by
  have hS : StackOk m0 848 := hpre.1
  have := m0.regs.SP.toNat_lt
  have hfb := hn.fbv; have h848 := hn.sp; have how := hn.ow; have hos := hn.os
  have hco := hn.co; have hcw := hn.cw; have hal := hn.al
  have h2 := pow_le_len hle hl
  have hcs := hn.cs
  have hsm : 2 ^ l < 2 ^ 58 := Nat.pow_lt_pow_right (by native_decide) (by have := hn.np13; omega)
  obtain ⟨hmapF, hnwF, -⟩ := frame_ok hS (show 128 ≤ 848 by native_decide)
  refine ⟨length_KS m0 h8 hl.le, Nat.two_pow_pos l, hsm, by show (out m0).toNat + 48 * 2 ^ l ≤ 2 ^ 64; omega, hnwF,
    frame_aligned hS (by native_decide) (by native_decide), hcw, ?_, ?_, ?_, hb.sp,
    fun i hi ↦ hb.kept _ (hpre.2.2.2.1.1.1 i (by
      have : i < 48 * 2 ^ l := hi
      show i < 24 * len m0; omega)),
    fun i hi ↦ hb.kept _ (hmapF i hi),
    fun i hi ↦ hb.kept _ (hpre.2.2.2.2.2.1.1 i (by rw [NativeRustcVm.Field.scaledBytes_val]; exact hi)),
    h20, hscl⟩
  · show (out m0).toNat + 48 * 2 ^ l ≤ (fb m0).toNat ∨ (fb m0).toNat + 128 ≤ (out m0).toNat
    omega
  · show (out m0).toNat + 48 * 2 ^ l ≤ (sc m0).toNat ∨ (sc m0).toNat + 50688 ≤ (out m0).toNat
    omega
  · show (sc m0).toNat + 50688 ≤ (fb m0).toNat ∨ (fb m0).toNat + 128 ≤ (sc m0).toNat
    omega

/-- The pairs' start. -/
theorem pinv0 {m0 st : MachineData} {P Q C : XReg} {l : Nat} (hok : LoopOk (ctx m0 l) st)
    (hker : EWsAt st.dmem (out m0) (KS m0 l).toList)
    (hP : (st.regs.getXReg P).toBitVec = out m0)
    (hQ : (st.regs.getXReg Q).toBitVec = out m0 + BitVec.ofNat 64 (24 * 2 ^ l))
    (hC : (st.regs.getXReg C).toBitVec = BitVec.ofNat 64 (2 ^ l)) :
    PInv (ctx m0 l) st P Q C 0 st :=
  ⟨hok.pos, rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ h, by simpa [add_ofNat_zero] using hP,
    by simpa using hQ, by simpa using hC, by rw [halfF_zero]; exact hker,
    by simp [EWsAt, NativeRustcVm.BytesAt]⟩

/-- **The pairs done**: the body kept, `out` the next level's kernel. -/
theorem loop_end {m0 s0 st : MachineData} {P Q C : XReg} (hn : Nums m0)
    (hle : 2 ^ np m0 ≤ len m0) {l : Nat} (h8 : 8 ≤ l)
    (hl : l < np m0) (hok : LoopOk (ctx m0 l) s0) (hb : BK m0 s0)
    (hD : PDone (ctx m0 l) s0 P Q C st) :
    BK m0 st ∧ EWsAt st.dmem (out m0) (KS m0 (l + 1)).toList := by
  have := m0.regs.SP.toNat_lt
  have hoF : (out m0).toNat + 48 * 2 ^ l ≤ (fb m0).toNat ∨ (fb m0).toNat + 128 ≤ (out m0).toNat :=
    hok.oF
  have how : (out m0).toNat + 48 * 2 ^ l ≤ 2 ^ 64 := hok.ow
  have hin : ∀ p, InRange (out m0) (48 * 2 ^ l) p → InRange (out m0) (24 * len m0) p := by
    intro p hp
    have hlen := hn.ow
    have h2 := pow_le_len hle hl
    rw [Sym.inRange_iff how] at hp
    rw [Sym.inRange_iff hlen]
    show (out m0).toNat ≤ p.toNat ∧ p.toNat < (out m0).toNat + 24 * len m0
    omega
  have hts : ((ctx m0 l).tmp).toNat = (fb m0).toNat + 8 := fb_toNat_add hn (by native_decide)
  have htw : (ctx m0 l).tmp.toNat + 24 ≤ 2 ^ 64 := by have := hn.fbv; have := hn.sp; omega
  refine ⟨hb.step hD.sp (fun j h1 h2 ↦ hD.same _ ?_) (fun p hp ↦ hD.same p ?_) hD.kept, ?_⟩
  · rintro (h | h)
    · rw [Sym.inRange_iff how, fb_toNat_add hn (by omega)] at h; omega
    · rw [Sym.inRange_iff htw, hts, fb_toNat_add hn (by omega)] at h; omega
  · rintro (h | h)
    · exact hp (Or.inl (hin p h))
    · rw [Sym.inRange_iff htw, hts] at h
      exact hp (frame_out hn (by omega))
  · rw [KS_succ_list m0 h8 hl, NativeRustcVm.ewsAt_append]
    refine ⟨hD.low, ?_⟩
    rw [List.length_map, length_KS m0 h8 hl.le]
    exact hD.high

end

end NativeRustcVmArm.Field.EqKernelScaled
