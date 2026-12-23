module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Transpose

/-! The two cubic multiplications in the Horner update of the running claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off off_off)
open NativeRustcVm (EWAt)

public section

variable [Host] {a : NativeRustcVm.Region} {s s6 : TState} {c : KeccakClaimW}
  {m : MachineData} {k : Nat} {pt lp t : Array EW} {ch beta : EW} {d d' : MachineData}

private theorem keepBlockWeights (h : VerifyLayerPre a s c m) (live : TailOutputs m a ch pt lp t beta s6 d)
    {ex : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    (hm : Match (envB m d ex (fun _ ↦ 0) ret) S d') (hf : (envB m d ex (fun _ ↦ 0) ret).WF)
    (hw : ∀ q, Written (envB m d ex (fun _ ↦ 0) ret) S q → InRange (stackBelow m verifyLayerStack) verifyLayerStack q) :
    NativeRustcVm.KeccakGkr.WeightsAt d'.dmem (lA m) (newClaim ch pt lp t beta) :=
  keepTailWeights h _ live.weights (fun _ hq ↦ hm.get?_mem0 hf hq) fun q hq ↦ .inl (hw q hq)

private theorem mulTail (h : VerifyLayerPre a s c m) (hb : Body m (outs m) 0 d)
    (ht : NativeRustcVm.Transcript.TStateAt d.dmem (tA m) a s6)
    (hw : NativeRustcVm.KeccakGkr.WeightsAt d.dmem (lA m) (newClaim ch pt lp t beta))
    (hsv : Saved d d') (hsp : rspOf d' = rspOf d + 8#64)
    (hs : Changes d d' ewMulStack (localAddr m 16) 24) :
    TailOutputs m a ch pt lp t beta s6 d' ∧ FrSame m d.dmem d'.dmem 112 3808 := by
  obtain ⟨hb', ht', hk⟩ := afterLocalCall h (fun _ h ↦ h) hb ht (o := 16) (n := 24)
    (by native_decide) (by native_decide) (by native_decide) hsv hsp hs
  have hW := keepTailWeights h _ hw hs fun q hq ↦ .inl (hq.elim (localStack (geo_of h) (by native_decide))
    fun hh ↦ ((ctx h (F := 3920) (by native_decide)).inRange_callee
      (hb.at_ h (fun _ h ↦ h) (by native_decide)) (by native_decide) hh).1)
  exact ⟨⟨hb', ht', hW⟩, hk 112 3808 (by native_decide) (by native_decide) (by native_decide)⟩

/-- b73–74 evaluate `β * (t₁ + β * t₂)` without touching the old claim. -/
theorem claim_value (hp : Placed code k) (h : VerifyLayerPre a s c m)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {d₀ : MachineData} (hi : TailInput m a c ch pt lp t beta s6 d₀)
    (live : TailOutputs m a ch pt lp t beta s6 d) (hk₀ : FrSame m d₀.dmem d.dmem 8 3912)
    {R : MachineState → Prop}
    (cont : ∀ d', TailOutputs m a ch pt lp t beta s6 d' →
      EWAt d'.dmem (localAddr m 16) (beta * (t.getD 1 0 + beta * t.getD 2 0)) →
      FrSame m d₀.dmem d'.dmem 112 3808 →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b75Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b73Offset)⟩ := by
  have g := geo_of h
  let E := envB m d [] (fun _ ↦ 0) (Host.addrOf (k + b73Offset + b73.length)).toBitVec
  have hwf : E.WF := wf0 h.1 live.body
  refine Body.blk (o' := 0) g live.body hwf (blk hp b73_in_code (by native_decide)) e73 (fun _ _ ↦ rfl)
    (pureBodyMatch live.body) (by native_decide) (hex0 (by native_decide)) fun st hm hpc hf _ ↦ ?_
  have hdi : reg st.data .rdi = localAddr m 16 := (hm.regs .rdi _ rfl).trans (eval_ptr0 16)
  have hsi : reg st.data .rsi = localAddr m 552 := (hm.regs .rsi _ rfl).trans (eval_ptr0 552)
  have hdx : reg st.data .rdx = localAddr m 264 := (hm.regs .rdx _ rfl).trans (eval_ptr0 264)
  have hbeta := keptWord ((hk₀.sub (o' := 552) (n' := 24) (by native_decide) (by native_decide)).trans
    (frSame_blk hwf hm (by native_decide) (by native_decide) (by native_decide))) hi.beta
  have ht2 := keptWord ((hk₀.sub (o' := 264) (n' := 24) (by native_decide) (by native_decide)).trans
    (frSame_blk hwf hm (by native_decide) (by native_decide) (by native_decide))) hi.t2
  have ht := blockTape h live.tape hwf hm (by native_decide) (by native_decide)
  have hw := keepBlockWeights h live hm hwf (fun q hq ↦
    (written_chg (W := fun _ ↦ False) g (by native_decide) (hex0 (by native_decide)) hq).elim id False.elim)
  have hpre : EWMulPre st.data := by
    rw [EWMulPre, hdi, hsi, hdx]
    have cx := ctx h (F := 3920) (by native_decide)
    exact ⟨cx.stackOk (hf.at_ h (fun _ h ↦ h) (by native_decide)) (by native_decide),
      localEWArg h (fun _ h ↦ h) hf (by native_decide) (by native_decide) (by native_decide),
      localEWArg h (fun _ h ↦ h) hf (by native_decide) (by native_decide) (by native_decide),
      localEWArg h (fun _ h ↦ h) hf (by native_decide) (by native_decide) (by native_decide)⟩
  refine call_then hpc hmul hpre fun st₁ hpc₁ hsp₁ hpost ↦ ?_
  obtain ⟨hO, hs, hsv⟩ := hpost
  simp only [hdi, hsi, hdx, NativeRustcVm.ewOf_of_ewAt hbeta, NativeRustcVm.ewOf_of_ewAt ht2] at hO hs
  obtain ⟨l₁, hk₁⟩ := mulTail h hf ht hw hsv hsp₁ hs
  have hk : FrSame m d₀.dmem st₁.data.dmem 112 3808 :=
    (hk₀.sub (by native_decide) (by native_decide)).trans
      ((frSame_blk hwf hm (by native_decide) (by native_decide) (by native_decide)).trans hk₁)
  refine startAt (hpc₁.trans (by rw [Nat.add_assoc])) ?_
  let E₂ := envB m st₁.data [] (fun _ ↦ 0) (Host.addrOf (k + b74Offset + b74.length)).toBitVec
  have hwf₂ : E₂.WF := wf0 h.1 l₁.body
  refine Body.blk (o' := 0) g l₁.body hwf₂ (blk hp b74_in_code (by native_decide)) e74 (fun _ _ ↦ rfl)
    (pureBodyMatch l₁.body) (by native_decide) (hex0 (by native_decide)) fun st₂ hm₂ hpc₂ hf₂ _ ↦ ?_
  have hD₂ : reg st₂.data .rdi = localAddr m 16 := (hm₂.regs .rdi _ rfl).trans (eval_ptr0 16)
  have hX₂ : reg st₂.data .rdx = localAddr m 72 := (hm₂.regs .rdx _ rfl).trans (eval_ptr0 72)
  have hB₂ : reg st₂.data .rsi = localAddr m 552 :=
    (hm₂.regs .rsi _ rfl).trans ((hsv.1 .rbx rfl).trans ((hm.regs .rbx _ rfl).trans (eval_ptr0 552)))
  have kh := frSame_blk hwf₂ hm₂ (by native_decide) (o := 112) (n := 3808) (by native_decide) (by native_decide)
  have hbeta₂ := keptWord ((hk.trans kh).sub (by native_decide) (by native_decide)) hi.beta
  have hT₂ := blockTape h l₁.tape hwf₂ hm₂ (by native_decide) (by native_decide)
  have hW₂ := keepBlockWeights h l₁ hm₂ hwf₂ (fun q hq ↦
    (written_chg (W := fun _ ↦ False) g (by native_decide) (hex0 (by native_decide)) hq).elim id False.elim)
  have hAdd : EWAt st₂.data.dmem (localAddr m 72) (t.getD 1 0 + beta * t.getD 2 0) := by
    obtain ⟨h0, h1, h2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hO
    rw [off_off] at h1 h2
    have hl0 : E₂.load 0 16 8 = _ := load_ofMachine (n := 3928) rfl h0
    have hl1 : E₂.load 0 24 8 = _ := load_ofMachine (n := 3928) rfl h1
    have hl2 : E₂.load 0 32 8 = _ := load_ofMachine (n := 3928) rfl h2
    have ht0 : E₂.load 0 160 8 = _ := load_ofMachine (n := 3928) rfl
      ((hk.sub (n' := 8) (by native_decide) (by native_decide)).word hi.t1Lo (by native_decide))
    have ht1 : E₂.load 0 152 8 = _ := load_ofMachine (n := 3928) rfl
      ((hk.sub (n' := 8) (by native_decide) (by native_decide)).word hi.t1Mid (by native_decide))
    have ht2 : E₂.load 0 144 8 = _ := load_ofMachine (n := 3928) rfl
      ((hk.sub (n' := 8) (by native_decide) (by native_decide)).word hi.t1Hi (by native_decide))
    apply NativeRustcVmX64.Sumcheck.ewAt_written (r := 0) (o := 72) (sz := 3928)
      (v0 := .bin .xor .W64 (.load 0 160 8) (.load 0 16 8))
      (v1 := .bin .xor .W64 (.load 0 152 8) (.load 0 24 8))
      (v2 := .bin .xor .W64 (.load 0 144 8) (.load 0 32 8))
      hm₂ rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    · change E₂.load 0 160 8 ^^^ E₂.load 0 16 8 = _
      rw [ht0, hl0]; exact (UInt64.toBitVec_xor _ _).symm
    · change E₂.load 0 152 8 ^^^ E₂.load 0 24 8 = _
      rw [ht1, hl1]; exact (UInt64.toBitVec_xor _ _).symm
    · change E₂.load 0 144 8 ^^^ E₂.load 0 32 8 = _
      rw [ht2, hl2]; exact (UInt64.toBitVec_xor _ _).symm
  have pre₂ : EWMulPre st₂.data := by
    rw [EWMulPre, hD₂, hB₂, hX₂]
    have cx := ctx h (F := 3920) (by native_decide)
    exact ⟨cx.stackOk (hf₂.at_ h (fun _ h ↦ h) (by native_decide)) (by native_decide),
      localEWArg h (fun _ h ↦ h) hf₂ (by native_decide) (by native_decide) (by native_decide),
      localEWArg h (fun _ h ↦ h) hf₂ (by native_decide) (by native_decide) (by native_decide),
      localEWArg h (fun _ h ↦ h) hf₂ (by native_decide) (by native_decide) (by native_decide)⟩
  refine call_then hpc₂ hmul pre₂ fun st₃ hpc₃ hsp₃ hpost₃ ↦ ?_
  obtain ⟨hO₃, hso₃, hsv₃⟩ := hpost₃
  simp only [hD₂, hB₂, hX₂, NativeRustcVm.ewOf_of_ewAt hbeta₂, NativeRustcVm.ewOf_of_ewAt hAdd] at hO₃ hso₃
  obtain ⟨l₃, hk₃⟩ := mulTail h hf₂ hT₂ hW₂ hsv₃ hsp₃ hso₃
  exact startAt (hpc₃.trans (by rw [Nat.add_assoc]; rfl)) (cont _ l₃ hO₃ ((hk.trans kh).trans hk₃))

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
