module

public import NativeRustcVmX64.Whir.VerifyStackedOpening.Step
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names

/-!
# `verify_stacked_opening`: the batching challenge's squeeze (x86-64)

`Parts.squeeze` samples from the sponge into the caller's three-word challenge slot.
-/

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- **`squeeze`** on the `TState`'s sponge from a state of the frame at its call. -/
theorem Parts.squeeze (h : Parts a s layout target coefficients point slices cs z value m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {env : Env} {st : MachineState} (hok : Ok m0 st.data 0) {s' : TState}
    (hts : TStateAt st.data.dmem (tA m0) a s') (hsi : reg st.data .rsi = tA m0)
    (hdi : reg st.data .rdi = off (fb m0) 344) {next : Int64}
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) next st) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = next → Ok m0 st2.data 8 →
      TStateAt st2.data.dmem (tA m0) a (sq s').2 →
      NativeRustcVm.EWAt st2.data.dmem (off (fb m0) 344) (sq s').1 →
      Saved st.data st2.data →
      (∀ q, NativeRustcVm.InRange (fb m0) 568 q →
        ¬ NativeRustcVm.InRange (off (fb m0) 344) 24 q →
        st2.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hN : 560 + squeezeStack ≤ verifyStackedOpeningStack := by native_decide
  have hsp := hok.sp
  have htok := h.wt.2.2.2.1
  have hfp := hts.footprint
  have hTn : (tA m0).toNat + 728 ≤ 2 ^ 64 := hfp.1.2
  have hbn := h.fbn
  have hR := h.rsp
  have hL : (off (fb m0) 344).toNat = (rspOf m0).toNat - 560 + 344 := by
    rw [toNat_off (by omega), hbn]
  obtain ⟨hlm, hln, hla⟩ := h.ew_arg_local hok (o := 344) (by native_decide) (by native_decide) hN
  have hpre : SqueezePre s'.sponge st.data := by
    unfold SqueezePre
    rw [hsi, hdi]
    have h1 := apart_callee htok.1 hsp h.wt.1.1 hN
    have h2 : (tA m0).toNat + 728 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (tA m0).toNat := htok.2.2
    refine ⟨hok.stackOk h hN, hok.rcAt h hN,
      ⟨fun j hj ↦ hfp.1.1 j (by change j < 368 at hj; change j < 728; omega), ?_, ?_, ?_⟩,
      hts.sponge, hlm, hln, ?_, ?_, hla, ?_⟩
    · show (tA m0).toNat + 368 ≤ 2 ^ 64; omega
    · unfold NativeRustcVm.Apart at h1
      have : tstateBytes = 728 := rfl
      show (tA m0).toNat + 368 ≤ _ ∨ _ ≤ (tA m0).toNat
      omega
    · show (tA m0).toNat + 368 ≤ _ ∨ _ ≤ (tA m0).toNat; omega
    · have ht := h.t_nat.2
      change (off (fb m0) 344).toNat + 24 ≤ (tA m0).toNat ∨
        (tA m0).toNat + 368 ≤ (off (fb m0) 344).toNat
      rw [hL]; omega
    · have hr := h.off_nat h.wt.2.1.2.2
      change (off (fb m0) 344).toNat + 24 ≤ rcAddr.toNat ∨
        rcAddr.toNat + 192 ≤ (off (fb m0) 344).toNat
      rw [hL]; omega
    · apply hok.got_callee h hN (by simp)
      intro ar har
      simp only [List.mem_cons, List.not_mem_nil, or_false] at har
      rcases har with rfl | rfl | rfl
      · exact ⟨(tA m0, tstateBytes), by simp, le_rfl, by change (tA m0).toNat + 368 ≤ (tA m0).toNat + 728; omega⟩
      · refine ⟨(stackBelow m0 verifyStackedOpeningStack, verifyStackedOpeningStack + 8), by simp, ?_, ?_⟩
        all_goals
          dsimp only [Prod.fst, Prod.snd]
          rw [h.sb, hL]
          try rw [stack_eq]
          omega
      · have hrc : (rcAddr, 192) ∈ rodataAreas := by
          change (rodataAddr .keccakRC, NativeRustcVm.Data.Item.bytes .keccakRC |>.length) ∈ rodataAreas
          exact List.mem_map.mpr ⟨.keccakRC, by native_decide, rfl⟩
        exact ⟨(rcAddr, 192), by simp [hrc], le_rfl, le_rfl⟩
  refine call_then (P := SqueezePre s'.sponge) (Q := SqueezePost s'.sponge) hpc (hsq s'.sponge) hpre
    fun st2 hpc2 hrsp2 ⟨hw, hsp2, hs2, hsv2⟩ ↦ ?_
  rw [hdi] at hw hs2
  rw [hsi] at hsp2 hs2
  obtain ⟨hok2, hfs⟩ := hok.call_local h hsv2 hrsp2 hN (by decide : 8 ≤ 344) (by decide : 344 + 24 ≤ 512)
    (R := NativeRustcVm.InRange (tA m0) spongeBytes)
    (fun q hq ↦ .inr (.inr (inRange_mono hq (by decide : spongeBytes ≤ tstateBytes))))
    (NativeRustcVm.SameOutside.mono hs2 fun _ hq ↦ hq.elim (.inl ∘ .inr) (fun e ↦ e.elim (.inl ∘ .inl) .inr))
  have hcal : ∀ q, NativeRustcVm.InRange (stackBelow st.data squeezeStack) squeezeStack q ∨
      NativeRustcVm.InRange (off (fb m0) 344) 24 q →
      ¬ NativeRustcVm.InRange (tA m0) tstateBytes q ∧
        ¬ NativeRustcVm.InRange a.addr a.size q := fun q hq ↦ by
    rcases hq with hq | hq
    swap
    · exact h.frame_not_t (inRange_of_off h.fnw (by native_decide) hq)
    have hs := (h.callee_stack hsp hN hq).1
    have hsnw := noWrap_stackBelow h.wt.1
    exact ⟨fun ht ↦ not_inRange_of_apart htok.1 hTn hsnw ht (inRange_mono hs (by omega)),
      fun hd ↦ not_inRange_of_apart htok.2.1 hfp.2.1.2 hsnw hd (inRange_mono hs (by omega))⟩
  have hts2 : TStateAt st2.data.dmem (tA m0) a (sq s').2 := by
    refine hts.with_sponge hsv2.2 hcal (fun q hq ↦ hs2 q ?_) hsp2
    rintro (hl | h' | h')
    · exact hq (.inr (.inr hl))
    · obtain ⟨j, hj, hw, hq'⟩ := touch_of_inRange (o := 0) (n := 368)
        (hTn : NativeRustcVm.NoWrap (tA m0) 728) (by native_decide) (by rwa [off_zero])
      exact hq (Or.inl ⟨j, hj, hw.2, hq'⟩)
    · exact hq (.inr (.inl h'))
  exact cont st2 hpc2 hok2 hts2 hw hsv2 hfs

end

end NativeRustcVmX64.Whir.VerifyStackedOpening
