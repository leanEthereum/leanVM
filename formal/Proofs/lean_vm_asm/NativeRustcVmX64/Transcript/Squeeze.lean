module

public import NativeRustcVmX64.Transcript.Squeeze.Exec
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWDuplex.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public meta import NativeRustcVmX64.Transcript.Squeeze.Exec

namespace NativeRustcVmX64.Transcript.Squeeze

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SpongeWSqueeze
open NativeRustcVm.Transcript NativeVm.Model

public section

theorem squeeze_some {sp : SpongeW} {c : EW} (h : sp.ground = some c) :
    sp.squeeze = (c, { sp with ground := none }) := by
  simp only [SpongeW.squeeze, h]

theorem squeeze_none {sp : SpongeW} (h : sp.ground = none) :
    sp.squeeze = (SpongeW.challengeOf sp.duplex.state, sp.duplex) := by
  simp only [SpongeW.squeeze, h]

private theorem with_none {sp : SpongeW} (h : sp.ground = none) : { sp with ground := none } = sp := by
  cases sp; simp_all

private theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 32 := by native_decide

variable [Host] {k : Nat}

private theorem result_at {env : Env} {S : SState} {m : MachineData} {o : BitVec 64}
    {w0 w1 w2 : Sym} (hm : Match env S m) (ho : env.regions[2]? = some (o, 24))
    (h : ReturnOk w0 w1 w2 S) :
    NativeRustcVm.EWAt m.dmem o
      ⟨.ofBitVec (w0.eval env), .ofBitVec (w1.eval env), .ofBitVec (w2.eval env)⟩ := by
  apply ewAt_iff.mpr
  refine ⟨?_, wordAt_write hm ho (by native_decide) h.2.2.2.1, wordAt_write hm ho (by native_decide) h.2.2.2.2⟩
  have w := wordAt_write hm (o := 0) ho (by native_decide) (fun i hi ↦ by simpa using h.2.2.1 i hi)
  simpa only [off_zero] using w

/-- The ground case copies the saved challenge; otherwise the call to duplex provides the lanes
for the cubic reduction. Both cases write their result to the SysV sret pointer. -/
theorem squeeze_spec (hp : Placed code k)
    (hdup : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWDuplex.entryLabel) (DuplexPre sp) (DuplexPost sp))
    (sp : SpongeW) :
    Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp) := by
  rintro m0 ⟨hst, hrc, ⟨hmap, hnw, hapS, hapR⟩, hsp, hom, hon, hop, hor, hos, hgot⟩
  set p := reg m0 .rsi
  set o := reg m0 .rdi
  have hn := hst.1
  have h8 := hst.2.1
  have hfnw := frame_noWrap (F := 32) hst (by native_decide)
  have hpF := apart_frame hapS hn (show 32 ≤ squeezeStack by native_decide)
  have hoF := apart_frame hos hn (show 32 ≤ squeezeStack by native_decide)
  have hpnot : ∀ q, NativeRustcVm.InRange p 368 q →
      ¬ NativeRustcVm.InRange (stackBelow m0 32) 40 q :=
    fun q hq ↦ not_inRange_of_apart hpF hnw hfnw hq
  have hdis : (frameEnv m0 m0 32 [(p, 368), (o, 24)]).regions.Pairwise
      (fun a b ↦ NativeRustcVm.Apart a.1 a.2 b.1 b.2) := by
    refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl)
      · exact Apart.symm' hpF
      · exact Apart.symm' hoF
    · exact Apart.symm' hop
  have hwf (d : MachineData) (hk : Kept m0.dmem d.dmem) :
      (frameEnv m0 d 32 [(p, 368), (o, 24)]).WF := by
    apply frame_wf ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hk, hfnw⟩ _ hdis
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl)
    · exact ⟨Mapped.keeps hmap hk, hnw⟩
    · exact ⟨Mapped.keeps hom hk, hon⟩
  have h0 := hwf m0 (fun _ h ↦ h)
  unfold NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.SpongeWSqueeze.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 h0 nofun
    (match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨match_rsp, known_ptr rfl rfl, known_ptr rfl rfl, trivial⟩ trivial trivial trivial)
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hpro, hrs, hrb, hwt, hwr⟩ := after_eq run_b0 ▸ ok_b0
  have hf1 : Frame m0 32 slots 8 st1.data := Frame.of_prologue Frame.entry h0 hm1 hpro slots_le (by native_decide)
  have hs1 := sameOutside_W2 h0 hm1 (r := 0) (r' := 1) rfl rfl
    (W := fun j ↦ j < 32) (W' := fun j ↦ 336 ≤ j ∧ j < 344) fun w hw ↦ by
      rcases hwr w hw with ⟨hr, hz⟩ | ⟨hr, hlo, hhi⟩
      · exact Or.inl ⟨hr, by omega, fun _ _ _ ↦ by omega⟩
      · exact Or.inr ⟨hr, by omega, fun _ _ _ ↦ by omega⟩
  have hA : Agree m0.dmem st1.data.dmem p spongeBytes (fun j ↦ 336 ≤ j ∧ j < 344) := by
    exact agree_of_sameOutside hnw
      (R := fun q ↦ Touch (stackBelow m0 32) 40 (· < 32) q)
      (fun q hq hpq ↦ hpnot q hpq (inRange_of_touch hfnw hq))
      (SameOutside.mono hs1 fun _ h ↦ h.elim Or.inr Or.inl)
  have hg1 := wordAt_write hm1 (r := 1) (o := 336) (b := p) (sz := 368) rfl (by native_decide) hwt
  change NativeRustcVm.WordAt st1.data.dmem (off p 336) 0 at hg1
  have hsp1 := hsp.with_ground (hA.mono fun _ h ↦ h.1) (g := none) hg1
  let W := fun q ↦ NativeRustcVm.InRange p 368 q ∨
    NativeRustcVm.InRange (stackBelow m0 squeezeStack) squeezeStack q
  have hW1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem W := by
    apply SameOutside.mono hs1
    intro q hq
    rcases hq with ⟨i, hi, hlt, rfl⟩ | hq
    · exact Or.inr (inRange_frame_stack h8 hn (by native_decide) (inRange_off_self hlt (by omega)))
    · exact Or.inl (inRange_of_touch hnw hq)
  have hsip := (hm1.regs .rsi _ hrs).trans (eval_ptr rfl)
  have hbo := (hm1.regs .rbx _ hrb).trans (eval_ptr rfl)
  simp only [PcOk] at hpc1
  sym_simp_at hpc1
  cases hg : sp.ground with
  | some c =>
    have hgr := hsp.ground
    rw [hg] at hgr
    have hl : (frameEnv m0 m0 32 [(p, 368), (o, 24)]).load 1 336 8 = 1#64 :=
      load_ofMachine (o := 336) rfl hgr.1
    simp (config := {decide := true}) only [hl, ↓reduceIte] at hpc1
    have hc : NativeRustcVm.EWAt st1.data.dmem (off p 344) c := by
      rcases ewAt_iff.mp hgr.2 with ⟨h0, h1, h2⟩
      apply ewAt_iff.mpr
      simp only [off_off] at h0 h1 h2 ⊢
      exact ⟨wordAt_agree hA (o := 344) (by native_decide) (by omega) h0,
        wordAt_agree hA (o := 352) (by native_decide) (by omega) h1,
        wordAt_agree hA (o := 360) (by native_decide) (by omega) h2⟩
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 (hwf _ hf1.kept) nofun
      (hpc1.trans (by rw [Nat.add_assoc]; rfl))
      (match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨hf1.rsp_eval, known_ptr rfl hsip, known_ptr rfl hbo, trivial⟩ trivial trivial trivial)
      fun st2 hm2 hpc2 => ?_
    have hret := after_eq run_b1 ▸ ok_b1
    obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf1 (hwf _ hf1.kept) hm2 hret.1
    have hout := result_at hm2 rfl hret
    rcases ewAt_iff.mp hc with ⟨h0, h1, h2⟩
    have l0 : (frameEnv m0 st1.data 32 [(p, 368), (o, 24)]).load 1 344 8 = c.c0.toBitVec :=
      load_ofMachine (o := 344) rfl h0
    have l1 : (frameEnv m0 st1.data 32 [(p, 368), (o, 24)]).load 1 352 8 = c.c1.toBitVec :=
      load_ofMachine (o := 352) rfl (by simpa only [off_off] using h1)
    have l2 : (frameEnv m0 st1.data 32 [(p, 368), (o, 24)]).load 1 360 8 = c.c2.toBitVec :=
      load_ofMachine (o := 360) rfl (by simpa only [off_off] using h2)
    have hs2 := sameOutside_region (hwf _ hf1.kept) hm2 (r := 2) (b := o) (N := 24) rfl
      (fun w h ↦ ⟨(hret.2.1 w h).1, Nat.zero_le _, (hret.2.1 w h).2⟩)
    simp only [PcOk] at hpc2
    refine .done _ ⟨by rw [hpc2]; exact hf1.load_ret hst (by native_decide), hrsp, ?_, ?_, ?_, hsv⟩
    · rw [squeeze_some hg]
      simpa only [Sym.eval, l0, l1, l2, UInt64.ofBitVec_toBitVec] using hout
    · rw [squeeze_some hg]
      exact hsp1.frame hnw (fun q hq hpq ↦ not_inRange_of_apart hop hon hnw hq hpq) hs2
    · exact fun q hq ↦ (hs2 q fun h ↦ hq (Or.inl h)).trans (hW1 q fun h ↦ hq (Or.inr h))
  | none =>
    have hgr := hsp.ground
    rw [hg] at hgr
    have hl : (frameEnv m0 m0 32 [(p, 368), (o, 24)]).load 1 336 8 = 0#64 :=
      load_ofMachine (o := 336) rfl hgr
    simp (config := {decide := true}) only [hl, ↓reduceIte] at hpc1
    rw [with_none hg] at hsp1
    let ret := (Host.addrOf (k + NativeRustcVmX64.Vm.SpongeWSqueeze.b2Offset + b2.length)).toBitVec
    have hwfc := frame_wf (m0 := m0) (d := st1.data) (F := 32) (rest := []) (vars := fun _ ↦ 0)
      (ret := ret) ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf1.kept, hfnw⟩ (by simp)
      (List.pairwise_singleton _ _)
    refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwfc (fun _ _ ↦ rfl)
      (hpc1.trans (hp.label NativeRustcVmX64.Vm.SpongeWSqueeze.label_3_at))
      (match_ofMachine ⟨rfl, trivial⟩ ⟨hf1.rsp_eval, trivial⟩ trivial trivial trivial)
      fun st2 hm2 hpc2 => ?_
    obtain ⟨hmid, hwc, hdi, h14, hbx⟩ := after_eq run_b2 ▸ ok_b2
    have hf2 : Frame m0 32 slots 0 st2.data := Frame.of_block hf1 hwfc hm2 hmid slots_le
    have hrdi : reg st2.data .rdi = p := (hm2.regs .rdi _ hdi).trans hsip
    have hr14 : reg st2.data .r14 = p := (hm2.regs .r14 _ h14).trans hsip
    have hrbo : reg st2.data .rbx = o := (hm2.regs .rbx _ hbx).trans hbo
    have hrsp : rspOf st2.data = stackBelow m0 32 := by rw [hf2.sp, off_zero]
    have hs2 := sameOutside_low hwfc hm2 (r := 0) rfl (by native_decide) hwc
    have hW2 : NativeRustcVm.SameOutside m0.dmem st2.data.dmem W := fun q hq ↦
      (hs2 q fun h ↦ hq (Or.inr (inRange_frame_stack h8 hn (by native_decide) (inRange_mono h (by native_decide))))).trans (hW1 q hq)
    have hR : ∀ q, W q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
      intro q hq hr
      rcases hq with hq | hq
      · exact not_inRange_of_apart (Apart.symm' hapR) hrc.2.1 hnw hr hq
      · exact not_inRange_of_apart hrc.2.2 hrc.2.1 (noWrap_stackBelow hst) hr (inRange_mono hq (by omega))
    have hgot2 := got_keep hgot hst (writes := [(p, spongeBytes)])
      (by simp [p]) (by intro b hb; obtain rfl := List.mem_singleton.mp hb; exact hnw)
      (by simpa [W, spongeBytes] using hW2)
    have hpre : DuplexPre sp st2.data := by
      unfold DuplexPre
      rw [hrdi]
      exact ⟨stackOk_callee hst hf2.kept hrsp (by native_decide),
        RcAt.callee hrc (rc_keep hW2 hR) hrsp hn (by native_decide),
        ⟨Mapped.keeps hmap hf2.kept, hnw, apart_callee hapS hrsp hn (by native_decide), hapR⟩,
        hsp1.frame hnw (fun q hq h ↦ hpnot q h (inRange_mono hq (by native_decide))) hs2,
        got_callee hgot hgot2 hrsp hn (by native_decide) (by
          intro l hl b hb
          exact (hgot.1 l hl).2.2.2 b (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
            exact hb.imp id Or.inr))⟩
    refine call_then hpc2 (hdup sp) hpre fun st3 hpc3 hrsp3 ⟨hsp3, hs3, hsv3⟩ => ?_
    rw [hrdi] at hsp3 hs3
    have hcal : ∀ q, NativeRustcVm.InRange (stackBelow st2.data duplexStack) duplexStack q →
        NativeRustcVm.InRange (stackBelow m0 squeezeStack) squeezeStack q ∧
          ¬ NativeRustcVm.InRange (stackBelow m0 32) 40 q :=
      fun q hq ↦ inRange_callee hrsp h8 hn (by native_decide) hq
    have hf3 : Frame m0 32 slots 8 st3.data := by
      refine Frame.call hf2 hsv3 hrsp3 hs3 (fun q hq ↦ ?_) hfnw slots_le
      rcases hq with hq | hq
      · exact hpnot q hq
      · exact (hcal q hq).2
    have hW3 : NativeRustcVm.SameOutside m0.dmem st3.data.dmem W := fun q hq ↦
      (hs3 q fun h ↦ by
        rcases h with h | h
        · exact hq (Or.inl h)
        · exact hq (Or.inr (hcal q h).1)).trans (hW2 q hq)
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 (hwf _ hf3.kept) nofun
      (hpc3.trans (by rw [Nat.add_assoc]; rfl))
      (match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨hf3.rsp_eval, known_ptr rfl ((hsv3.1 .r14 rfl).trans hr14),
          known_ptr rfl ((hsv3.1 .rbx rfl).trans hrbo), trivial⟩ trivial trivial trivial)
      fun st4 hm4 hpc4 => ?_
    have hret := after_eq run_b3 ▸ ok_b3
    obtain ⟨hsv, hrsp4⟩ := Frame.epilogue hf3 (hwf _ hf3.kept) hm4 hret.1
    have hout := result_at (o := o) hm4 rfl hret
    let e := frameEnv m0 st3.data 32 [(p, 368), (o, 24)]
    have hw := wordsAt_iff.mp hsp3.state
    have l0 : e.load 1 0 8 = (sp.duplex.state.toList[0]'(by simp)).toBitVec := load_ofMachine (o := 0) rfl (hw 0 (by simp))
    have l1 : e.load 1 8 8 = (sp.duplex.state.toList[1]'(by simp)).toBitVec := load_ofMachine (o := 8) rfl (hw 1 (by simp))
    have l2 : e.load 1 16 8 = (sp.duplex.state.toList[2]'(by simp)).toBitVec := load_ofMachine (o := 16) rfl (hw 2 (by simp))
    have l3 : e.load 1 24 8 = (sp.duplex.state.toList[3]'(by simp)).toBitVec := load_ofMachine (o := 24) rfl (hw 3 (by simp))
    have hs4 := sameOutside_region (hwf _ hf3.kept) hm4 (r := 2) (b := o) (N := 24) rfl
      (fun w h ↦ ⟨(hret.2.1 w h).1, Nat.zero_le _, (hret.2.1 w h).2⟩)
    simp only [PcOk] at hpc4
    refine .done _ ⟨by rw [hpc4]; exact hf3.load_ret hst (by native_decide), hrsp4, ?_, ?_, ?_, hsv⟩
    · rw [squeeze_none hg]
      change NativeRustcVm.EWAt st4.data.dmem o
        ⟨.ofBitVec (e.load 1 0 8 ^^^ e.load 1 24 8),
          .ofBitVec (e.load 1 24 8 ^^^ e.load 1 8 8), .ofBitVec (e.load 1 16 8)⟩ at hout
      rw [l0, l1, l2, l3, BitVec.xor_comm _ (sp.duplex.state.toList[1]'(by simp)).toBitVec,
        ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor] at hout
      simp only [UInt64.ofBitVec_toBitVec, Vector.getElem_toList] at hout
      change NativeRustcVm.EWAt st4.data.dmem o (SpongeW.challengeOf sp.duplex.state)
      exact hout
    · rw [squeeze_none hg]
      exact hsp3.frame hnw (fun q hq hpq ↦ not_inRange_of_apart hop hon hnw hq hpq) hs4
    · exact fun q hq ↦ (hs4 q fun h ↦ hq (Or.inl h)).trans (hW3 q fun h ↦ hq (Or.inr h))

end

end NativeRustcVmX64.Transcript.Squeeze
