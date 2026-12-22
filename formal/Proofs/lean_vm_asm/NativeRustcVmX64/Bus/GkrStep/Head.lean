module

public import NativeRustcVmX64.Bus.GkrStep.Frame

/-! # The initial squeeze and evaluation of the claim -/

namespace NativeRustcVmX64.Bus.GkrStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrStep
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus

public section

variable {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData}

theorem fb_byte {o n i : Nat} (hi : i < n) (ho : o + n ≤ 2096) :
    NativeRustcVm.InRange (off (fb m0) o) n (off (fb m0) (o+i)) := by
  rw [← off_off]
  exact inRange_off_self hi (by omega)

theorem apartFb [Labels] (h : GkrStepPre a s0 g0 m0) {o n o' n' : Nat}
    (h1 : o + n ≤ 2096) (h2 : o' + n' ≤ 2096) (hd : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (off (fb m0) o) n (off (fb m0) o') n' := by
  unfold Apart
  rw [fb_off_toNat h.1 N_ge (by omega), fb_off_toNat h.1 N_ge (by omega)]
  omega

theorem readFb [Labels] (h : GkrStepPre a s0 g0 m0) {c : Nat} {d : MachineData} (fr : FR m0 c d)
    {Nc o n : Nat} (hle : 2096 - c + Nc ≤ gkrStepStack) (ho : c + 8 ≤ o) (hon : o + n ≤ 2096) :
    Readable d (off (fb m0) o) n ∧ OffStack d (off (fb m0) o) n Nc := by
  have hw := outFb h fr hle ho hon
  exact ⟨⟨hw.1, hw.2.1⟩, hw.2.2.2.2.1⟩

theorem loadFb [Labels] {d : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {o : Nat} {w : UInt64} (hw : NativeRustcVm.WordAt d.dmem (off (fb m0) o) w) :
    (Sym.load 0 o 8).eval (frameEnv m0 d 2096 rest (fun _ ↦ 0) ret) = w.toBitVec :=
  load_ofMachine (r := 0) rfl hw

theorem keepB [Labels] {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {r : Nat} (hwf : (frameEnv m0 d 2096 rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 2096 rest (fun _ ↦ 0) ret) S d') (hmid : MidOk 2096 r slots S = true)
    {o : Nat} {bs : List UInt8} (hle : o + bs.length ≤ 2096)
    (hmiss : ∀ w ∈ S.mem, w.r = 0 → w.off + w.n ≤ o ∨ o + bs.length ≤ w.off)
    (h : NativeRustcVm.BytesAt d.dmem (off (fb m0) o) bs) :
    NativeRustcVm.BytesAt d'.dmem (off (fb m0) o) bs :=
  keep_frame hwf hm (writesIn_of_mid hmid) (by omega) hmiss h

/-- Preserve a local field element across a call that writes a disjoint local result. -/
theorem keepLocalEW [Labels] (h : GkrStepPre a s0 g0 m0) {d d' : MachineData} {c Nc o dst n : Nat}
    (fr : FR m0 c d) (hle : 2096 - c + Nc ≤ gkrStepStack)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow d Nc) Nc q ∨ NativeRustcVm.InRange (off (fb m0) dst) n q))
    (ho : c ≤ o) (h1 : o + 24 ≤ 2096) (h2 : dst + n ≤ 2096)
    (hd : o + 24 ≤ dst ∨ dst + n ≤ o) {x : EW}
    (hw : NativeRustcVm.EWAt d.dmem (off (fb m0) o) x) :
    NativeRustcVm.EWAt d'.dmem (off (fb m0) o) x :=
  keepCall h fr hle hs (bs := NativeRustcVm.ewBytes x) ho
    (by simpa only [NativeRustcVm.length_ewBytes] using h1)
    (fun i hi ↦ fbo_apart h h1 h2 hd (fb_byte (by simpa only [NativeRustcVm.length_ewBytes] using hi) h1)) hw

section
variable [Host] {k : Nat}

private theorem squeeze_pre (h : GkrStepPre a s0 g0 m0) {d : MachineData} (fr : FR m0 16 d)
    (hout : reg d .rdi = off (fb m0) 1712) (ht : reg d .rsi = reg m0 .rdi)
    (hts : TStateAt d.dmem (reg m0 .rdi) a s0) : SqueezePre s0.sponge d := by
  have hl := le16 (X := squeezeStack) (by simp)
  have cx := ctxF h 2080 (Nat.le_trans (by native_decide) N_ge)
  have ha := atC h (by native_decide) fr
  have tok := cx.tstateOk ha hl
  have hs := hts.footprint.1
  have ho := outFb h fr hl (o := 1712) (n := 24) (by native_decide) (by native_decide)
  unfold SqueezePre
  rw [hout, ht]
  refine ⟨cx.stackOk ha hl, cx.rcAt ha hl,
    ⟨fun i hi ↦ hs.1 i (by simp only [spongeBytes, tstateBytes] at hi ⊢; omega),
      ?_, ?_, ?_⟩, hts.sponge, ho.1, ho.2.1, ?_, ho.2.2.2.2.2, ho.2.2.2.2.1, ?_⟩
  · have hs' := hs.2
    change (reg m0 .rdi).toNat + tstateBytes ≤ 2 ^ 64 at hs'
    change (reg m0 .rdi).toNat + spongeBytes ≤ 2 ^ 64
    exact Nat.le_trans (Nat.add_le_add_left (by decide : spongeBytes ≤ tstateBytes) _) hs'
  · exact (NativeRustcVm.Apart.mono_right (Apart.symm' tok.1) (Nat.le_refl _)
      (Nat.add_le_add_left (by decide : spongeBytes ≤ tstateBytes) _)).symm
  · exact (NativeRustcVm.Apart.mono_right (Apart.symm' tok.2.2) (Nat.le_refl _)
      (Nat.add_le_add_left (by decide : spongeBytes ≤ tstateBytes) _)).symm
  · exact NativeRustcVm.Apart.mono_right ho.2.2.1 (Nat.le_refl _)
      (Nat.add_le_add_left (by decide : spongeBytes ≤ tstateBytes) _)
  · apply got_atC h (by native_decide) fr hl
    intro l hl b hb
    have hl' : l ∈ (["memcpy", "memset"] : List Label) := by simpa using Or.inl (show l = "memcpy" by simpa using hl)
    have hp := ((pre_got h).1 l hl').2.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact NativeRustcVm.Apart.mono_right (hp (reg m0 .rdi, tstateBytes) (by simp))
        (Nat.le_refl _) (Nat.add_le_add_left (by decide : spongeBytes ≤ tstateBytes) _)
    · exact got_apart_frame (pre_got h) h.1 hl' N_ge (by change 1712 + 24 ≤ 2096; native_decide)
    · exact hp _ (by simp)

/-- The prologue squeezes a challenge and evaluates the three current values at it. -/
theorem pre_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (cont : ∀ d, AtPE a s0 g0 m0 d → Eventually (step1 Host.exe) (Goal a s0 g0 m0)
      ⟨d, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let t := reg m0 .rdi
  let p := reg m0 .rdx
  let cb := off (fb m0) 1712
  let out := off (fb m0) 2024
  let s1 : TState := {s0 with sponge := s0.sponge.squeeze.2}
  let cx := ctxF h 2096 N_ge
  let c16 := ctxF h 2080 (Nat.le_trans (by native_decide) N_ge)
  have hS := pre_stack h
  have wf := wf0 h (d := m0) (fun _ e ↦ e) (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hmatch : Match (frameEnv m0 m0 2096 [] (fun _ ↦ 0)
      (Host.addrOf (k + b0Offset + b0.length)).toBitVec) entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 wf (fun _ _ ↦ rfl)
    hmatch fun st hm hpc ↦ ?_
  obtain ⟨hpro, hw, hdi, hsi, hbx, h14, h15, h12⟩ := ok_b0
  have fr : FR m0 16 st.data := Fr.of_prologue hS N_ge wf hm hpro slots_le slots_cs
    (fun w hw' ↦ (W0_spec hw w hw').1)
  have hs0 : NativeRustcVm.SameOutside m0.dmem st.data.dmem (NativeRustcVm.InRange (fb m0) 2096) :=
    fun q hq ↦ hm.get?_mem0 wf fun hw' ↦ hq (written_fb hS N_ge
      (fun w hw' ↦ ⟨(W0_spec hw w hw').1, belowRet_spec (belowRet_of_pro hpro) w hw' (W0_spec hw w hw').1⟩) hw')
  have hts := tsKeep h (hm.kept wf) hs0 (fun _ hq ↦ .inl (fb_stack h hq)) (pre_ts h)
  have hgs := gsKeep h hs0 (fun _ hq ↦ .inl (fb_stack h hq)) (pre_gs h)
  have hdi' : reg st.data .rdi = cb := (rv hm hdi).trans (eval_ptr0 1712)
  have hsi' : reg st.data .rsi = t := rv hm hsi
  have hl := le16 (X := squeezeStack) (by simp)
  refine fr.call (c := 16) (Nc := squeezeStack) (lo := 1712) (len := 24)
    (X := fun q ↦ NativeRustcVm.InRange cb 24 q ∨ NativeRustcVm.InRange t spongeBytes q)
    hS N_ge (by native_decide) hl (slots_call (by native_decide) (by native_decide)) (by native_decide) (outs_not_frame h)
    (fun _ hq ↦ hq.elim .inr fun ht ↦ .inl (.inl (inRange_mono ht (by native_decide))))
    (hsq s0.sponge) hpc (squeeze_pre h fr hdi' hsi' hts) (fun d q ↦ ⟨?_, q.2.2.2⟩)
    fun m1 fr1 hq1 hs1 hcs1 ↦ ?_
  · have hs := q.2.2.1
    rw [hdi', hsi'] at hs
    exact NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim (.inr ∘ .inl) fun hq ↦ hq.elim (.inr ∘ .inr) .inl
  obtain ⟨hcb, hsp, -, hsave⟩ := hq1
  rw [hdi'] at hcb
  rw [hsi'] at hsp
  have hst1 : TStateAt m1.dmem t a s1 := by
    refine hts.with_sponge hsave.2 (R := NativeRustcVm.InRange (stackBelow m0 gkrStepStack) gkrStepStack)
      (fun _ hq ↦ cx.stack_not_t hq) (fun q hq ↦ hs1 q ?_) hsp
    rintro (hc | hc | hc)
    · exact hq (.inr (calleeStack h (by native_decide) fr hl hc))
    · exact hq (.inr (fbo_stack h (by decide : 1712 + 24 ≤ 2096) hc))
    · obtain ⟨j, hj, hw, e⟩ := touch_of_inRange (o := 0) (n := spongeBytes) hts.footprint.1.2
        (by change 0 + spongeBytes ≤ tstateBytes; native_decide) (by rwa [off_zero])
      exact hq (.inl ⟨j, hj, hw.2, e⟩)
  have hgs1 := gsKeep h hs1 (fun _ hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl (calleeStack h (by native_decide) fr hl hq)
    · exact .inl (fbo_stack h (by decide : 1712 + 24 ≤ 2096) hq)
    · exact .inr (inRange_mono hq (by native_decide))) hgs
  have hb1 : reg m1 .rbx = p := (hcs1 .rbx rfl).trans (rv hm hbx)
  have ht1 : reg m1 .r15 = t := (hcs1 .r15 rfl).trans (rv hm h15)
  have hn1 : reg m1 .r14 = reg m0 .rsi := (hcs1 .r14 rfl).trans (rv hm h14)
  have hc1 : reg m1 .r12 = cb := (hcs1 .r12 rfl).trans ((rv hm h12).trans (eval_ptr0 1712))
  have wf1 := wf0 h fr1.frame.kept (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 wf1 (fun _ _ ↦ rfl)
    (next_pc b0_next) (match_head fr1 _) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hw1, hdi1, hsi1, hdx1, hcx1, h13, hk1⟩ := ok_b1
  obtain ⟨fr2, hs2⟩ := fr1.block0 hS N_ge wf1 hm1 hmid1 slots_le (fun w hw' ↦ (W0_spec hw1 w hw').1)
  have hcb2 : NativeRustcVm.EWAt st1.data.dmem cb s0.sponge.squeeze.1 :=
    keepB wf1 hm1 hmid1 (by simp [NativeRustcVm.length_ewBytes]) (fun w hw' _ ↦ by
      obtain ⟨-, r, hr, _, hlim⟩ := W0_spec hw1 w hw'
      simp only [List.mem_singleton] at hr; subst r
      exact .inl (by omega)) hcb
  have hts2 := tsKeep h (hm1.kept wf1) hs2 (fun _ hq ↦ .inl (fb_stack h hq)) hst1
  have hgs2 := gsKeep h hs2 (fun _ hq ↦ .inl (fb_stack h hq)) hgs1
  have hb2 := (kr hm1 hk1 (by simp : .rbx ∈ _)).trans hb1
  have ht2 := (kr hm1 hk1 (by simp : .r15 ∈ _)).trans ht1
  have hn2 := (kr hm1 hk1 (by simp : .r14 ∈ _)).trans hn1
  have edi : reg st1.data .rdi = out := (rv hm1 hdi1).trans (eval_ptr0 2024)
  have esi : reg st1.data .rsi = p := (rv hm1 hsi1).trans hb1
  have edx : reg st1.data .rdx = 3#64 := rv hm1 hdx1
  have ecx : reg st1.data .rcx = cb := (rv hm1 hcx1).trans hc1
  have hl2 := le16 (X := polyEvalStack) (by simp)
  have ha2 := atC h (by native_decide) fr2
  have hok := c16.outOk ha2 hl2 (pre_gk h)
  have hpa : Apart out 24 p 72 := Apart.symm' (cx.apart_of_stack
    (NativeRustcVm.Apart.mono_right (Apart.symm' (pre_gk h).2.2.2.2.1)
      (Nat.le_refl _) (Nat.add_le_add_left (by decide : 72 ≤ gkrStateBytes) _)).symm (by native_decide))
  have hp0 : PolyEvalPre st1.data := by
    unfold PolyEvalPre SliceOk EWResultOk EWResultApart
    rw [edi, esi, edx, ecx]
    change StackOk _ _ ∧ 1 ≤ 3 ∧ (Readable _ _ 72 ∧ OffStack _ _ 72 _) ∧ _
    have ha := readFb h fr2 hl2 (o := 1712) (n := 24) (by native_decide) (by native_decide)
    exact ⟨c16.stackOk ha2 hl2, by native_decide, ⟨⟨fun i hi ↦ hok.1 i (by have := hi; change i < 1592; omega),
      by
        have hnw : p.toNat + 1592 ≤ 2 ^ 64 := hok.2.1
        change p.toNat + 72 ≤ 2 ^ 64
        omega⟩,
      (NativeRustcVm.Apart.mono_right (Apart.symm' hok.2.2.2.2.1) (Nat.le_refl _)
        (Nat.add_le_add_left (by decide : 72 ≤ gkrStateBytes) _)).symm⟩,
      ha.1, ha.2, readFb h fr2 hl2 (by native_decide) (by native_decide), hpa, apartFb h (by native_decide) (by native_decide) (.inr (by native_decide))⟩
  refine fr2.call (c := 16) (Nc := polyEvalStack) (lo := 2024) (len := 24)
    (X := NativeRustcVm.InRange out 24) hS N_ge (by native_decide) hl2 (slots_call (by native_decide) (by native_decide))
    (by native_decide) (outs_not_frame h) (fun _ ↦ .inr) hpe hpc1 hp0 (fun d q ↦ ⟨?_, q.2.2⟩)
    fun m2 fr3 hq2 hs3 hcs3 ↦ ?_
  · have hs := q.2.1
    rw [edi] at hs
    exact NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim .inr .inl
  have hval : slice st1.data (reg st1.data .rsi) (reg st1.data .rdx) = g0.values := by
    unfold slice
    rw [esi, edx, show (3#64).toNat = g0.values.toList.length by simp [hgs2.values_size],
      NativeRustcVm.ewsOf_of_ewsAt hgs2.values, Array.toArray_toList]
  have hv := hq2.1
  rw [edi, hval, ecx, NativeRustcVm.ewOf_of_ewAt hcb2] at hv
  have hs3' : ∀ q, NativeRustcVm.InRange (stackBelow st1.data polyEvalStack) polyEvalStack q ∨
      NativeRustcVm.InRange out 24 q → NativeRustcVm.InRange (stackBelow m0 gkrStepStack) gkrStepStack q :=
    fun _ hq ↦ hq.elim (calleeStack h (by native_decide) fr2 hl2) (fbo_stack h (by decide : 2024 + 24 ≤ 2096))
  exact at_pc (next_pc b1_next) (cont m2 ⟨fr3, (hcs3 .rbx rfl).trans hb2, (hcs3 .r14 rfl).trans hn2,
    (hcs3 .r15 rfl).trans ht2, (hcs3 .r13 rfl).trans ((rv hm1 h13).trans (eval_ptr0 2024)),
    keepLocalEW h fr2 hl2 hs3 (by native_decide) (by native_decide) (by native_decide) (.inl (by native_decide)) hcb2,
    hv, tsKeep h hq2.2.2.2 hs3 (fun q hq ↦ .inl (hs3' q hq)) hts2,
    gsKeep h hs3 (fun q hq ↦ .inl (hs3' q hq)) hgs2⟩)

end
end
end NativeRustcVmX64.Bus.GkrStep
