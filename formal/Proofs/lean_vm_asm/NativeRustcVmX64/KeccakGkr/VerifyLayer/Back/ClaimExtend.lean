module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.ClaimCopy
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW30Extend.Names

/-! Install the sumcheck point into the updated claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off)
open NativeRustcVm (EWAt BufEWAt)

public section

variable [Host] {a : NativeRustcVm.Region} {s s6 : TState} {c : KeccakClaimW}
  {m : MachineData} {k : Nat} {pt lp t : Array EW} {ch beta : EW} {d : MachineData}

/-- b76 resets the point buffer's count, then appends the sumcheck's replacement point. -/
theorem claim_extend (hp : Placed code k) (h : VerifyLayerPre a s c m)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel)
      (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hpt : pt.size ≤ 30) {d₀ : MachineData} (hi : TailInput m a c ch pt lp t beta s6 d₀)
    (live : TailOutputs m a ch pt lp t beta s6 d) (hbx : reg d .rbx = cA m)
    (hv : EWAt d.dmem (cA m) (newClaim ch pt lp t beta).value)
    (hmu : BufEWAt d.dmem (off (cA m) 24) 16 (keccakInstanceWeights ch).toList)
    (hkeep : FrSame m d₀.dmem d.dmem 112 3808) {R : MachineState → Prop}
    (cont : ∀ d', TailOutputs m a ch pt lp t beta s6 d' → OkAl d' true →
      NativeRustcVm.KeccakGkr.ClaimAt d'.dmem (cA m) (newClaim ch pt lp t beta) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b77Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b76Offset)⟩ := by
  have g := geo_of h
  let E := envB m d [(cA m, 1144)] (fun _ ↦ 0) (Host.addrOf (k + b76Offset + b76.length)).toBitVec
  have hok := areas_ok (pre_areas h) (r := ⟨cA m, NativeRustcVm.KeccakGkr.claimBytes⟩) (.inl (by simp))
  have hwf : E.WF := wf1 (x := (cA m, 1144)) h.1 live.body
    (NativeRustcVm.Transcript.Mapped.keeps hok.1 live.body.fr.kept) hok.2 (claimFrameApart h)
  have hm : Match E (claimS (.reg .rbx)) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨live.body.rsp, trivial⟩ trivial trivial
      ⟨by change reg d .rbx = cA m + BitVec.ofInt 64 0; rw [hbx]; simp, trivial⟩
  have hex : ∀ w ∈ (after b76 (claimS (.reg .rbx))).mem, w.r ≠ 0 → ∀ b sz, E.regions[w.r]? = some (b, sz) →
      ∀ q, b.toNat + w.off ≤ q.toNat → q.toNat < b.toNat + w.off + w.n → InRange (off (cA m) 416) 8 q := by
    intro w hw hr b sz hb q h1 h2
    exact claimHex g (by native_decide) (by native_decide) (by native_decide) hw hr hb h1 h2
  refine Body.blk (o' := 0) g live.body hwf (blk hp b76_in_code (by native_decide)) e76 (fun _ _ ↦ rfl)
    hm (by native_decide) (fun w hw hr b sz hb q h1 h2 ↦ .inr (.inl (claim_range g (by native_decide)
      (hex w hw hr b sz hb q h1 h2)))) fun st hm₀ hpc hf hs ↦ ?_
  have hp₀ : SameOutside d.dmem st.data.dmem (fun q ↦
      InRange (stackBelow m verifyLayerStack) verifyLayerStack q ∨ InRange (off (cA m) 416) 8 q) :=
    NativeRustcVm.SameOutside.mono hs fun _ hq ↦ written_chg g (by native_decide) hex hq
  have ht := tailTape h live.tape (hm₀.kept hwf) hp₀ fun q hq ↦
    hq.elim .inl (fun hq ↦ .inr (.inl (claim_range g (by native_decide) hq)))
  have hw := keepTailWeights h _ live.weights hp₀ fun q hq ↦
    hq.elim .inl (fun hq ↦ .inr (claim_range g (by native_decide) hq))
  have hv₀ := NativeRustcVm.Layout.EWAt.of_same hv (n := 24) (by
    rw [← NativeRustcVm.Transcript.off_zero (b := cA m)]
    exact claimSame g (o := 416) (n := 8) (p := 0) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) hp₀)
    (by native_decide)
  have hmu₀ := NativeRustcVm.Layout.BufEWAt.of_same hmu (n := 392)
    (claimSame g (o := 416) (n := 8) (p := 24) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) hp₀)
    (by native_decide)
  have hzero : NativeRustcVm.WordAt st.data.dmem (off (cA m) 416) 0 :=
    NativeRustcVmX64.Sumcheck.wordAt_written (r := 1) (o := 416) (sz := 1144) (v := .lit 0)
      hm₀ rfl (by native_decide) (by native_decide) rfl
  have hdi : reg st.data .rdi = off (cA m) 416 :=
    (hm₀.regs .rdi _ rfl).trans (load_ofMachine (n := 3928) rfl
      ((hkeep.sub (n' := 8) (by native_decide) (by native_decide)).word hi.point (by native_decide)))
  have hsi : reg st.data .rsi = localAddr m 1368 := (hm₀.regs .rsi _ rfl).trans (eval_ptr0 1368)
  have hdx : reg st.data .rdx = BitVec.ofNat 64 pt.size :=
    (hm₀.regs .rdx _ rfl).trans (load_ofMachine (n := 3928) rfl
      ((hkeep.sub (n' := 8) (by native_decide) (by native_decide)).word hi.pointCount (by native_decide)))
  have hn : (reg st.data .rdx).toNat = pt.size := by
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn' : 24 * pt.size ≤ 720 := by omega
  have hpt₀ := (hkeep.trans (frSame_blk hwf hm₀ (by native_decide) (o := 112) (n := 3808)
    (by native_decide) (by native_decide))).sub (o' := 1368) (n' := 720) (by native_decide) (by native_decide)
  have hpt₁ := hpt₀.ews hi.pt (by rw [Array.length_toList]; exact hn')
  have pre₀ : BufEWExtendPre 30 st.data := by
    rw [BufEWExtendPre, hdi, hsi, hn, NativeRustcVm.wordOf_of_wordAt hzero]
    have hDst := claimSlice h (fun _ h ↦ h) hf (Sk := bufEWExtendStack) (by native_decide)
      (o := 416) (n := 728) (by native_decide) (by native_decide)
    have cx := ctx h (F := 3920) (by native_decide)
    have hSrc := cx.outOk_frame (hf.at_ h (fun _ h ↦ h) (by native_decide)) (Nc := bufEWExtendStack)
      (by native_decide) (o := 1368) (n := 24 * pt.size) (by native_decide) (by omega)
    refine ⟨cx.stackOk (hf.at_ h (fun _ h ↦ h) (by native_decide)) (by native_decide), by native_decide,
      ⟨hDst.1, hDst.2.1⟩, ⟨hSrc.1, hSrc.2.1⟩,
      claimLocalApart g (by native_decide) (by native_decide) (by omega), hDst.2.2, hSrc.2.2.2.2.1⟩
  refine call_then hpc hext pre₀ fun st₁ hpc₁ hsp₁ hpost ↦ ?_
  obtain ⟨hResult, hso, hsv⟩ := hpost
  have hslice : slice st.data (reg st.data .rsi) (reg st.data .rdx) = pt := by
    unfold slice
    rw [hsi, hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hpt₁, Array.toArray_toList]
  rw [hdi, hn, NativeRustcVm.wordOf_of_wordAt hzero] at hResult
  have hEmpty : NativeRustcVm.bufEWOf st.data.dmem (off (cA m) 416) = [] := by
    simp [NativeRustcVm.bufEWOf, NativeRustcVm.wordOf_of_wordAt hzero, NativeRustcVm.ewsOf]
  simp only [UInt64.toNat_zero, zero_add, ite_eq_left hpt, hEmpty, List.nil_append, hslice] at hResult
  simp only [hdi] at hso
  obtain ⟨l₁, _⟩ := claimCall h hf ht hw (by native_decide) (by native_decide) hsv hsp₁ hso
  have hp₁ : SameOutside st.data.dmem st₁.data.dmem (fun q ↦
      InRange (stackBelow m verifyLayerStack) verifyLayerStack q ∨ InRange (off (cA m) 416) 728 q) :=
    NativeRustcVm.SameOutside.mono hso fun _ hq ↦ hq.elim .inr fun hq ↦
      .inl ((ctx h (F := 3920) (by native_decide)).inRange_callee
        (hf.at_ h (fun _ h ↦ h) (by native_decide)) (by native_decide) hq).1
  have hv₁ := NativeRustcVm.Layout.EWAt.of_same hv₀ (n := 24) (by
    rw [← NativeRustcVm.Transcript.off_zero (b := cA m)]
    exact claimSame g (o := 416) (n := 728) (p := 0) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) hp₁)
    (by native_decide)
  have hmu₁ := NativeRustcVm.Layout.BufEWAt.of_same hmu₀ (n := 392)
    (claimSame g (o := 416) (n := 728) (p := 24) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) hp₁)
    (by native_decide)
  exact startAt (hpc₁.trans (by rw [Nat.add_assoc]; rfl)) (cont _ l₁ hResult.1 ⟨hv₁, hmu₁, hResult.2⟩)

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
