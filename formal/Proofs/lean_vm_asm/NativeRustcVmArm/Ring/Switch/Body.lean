module

public import Bridge.NativeRustcVmArm.Code.Vm.RingCoefficients.Names
public import NativeRustcVmArm.Ring.Switch.Sample

/-! `ring_switch` computes the coefficients directly into the caller's `RingW`. -/

namespace NativeRustcVmArm.Ring.Switch

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVm.Transcript NativeRustcVmArm.Vm.RingSwitch

@[expose] public section

/-- The state after `ring_coefficients`: the sampled inputs and the coefficients at byte 24. -/
structure G3 (a : NativeRustcVm.Region) (s : TState) (f g : Array EW) (m0 m : MachineData) : Prop
    extends G2 a s f g m0 m where
  coef : NativeRustcVm.EWsAt m.dmem (off (oA m0) 24) (ringCoefficients f g).toList

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}

/-- The coefficients' range is part of the `RingW`. -/
theorem coef_within (h : RingSwitchPre a s m0) {q : BitVec 64}
    (hq : InRange (off (oA m0) 24) 1536 q) : InRange (oA m0) ringWBytes q := by
  have hw := o_noWrap h
  have hw' : NoWrap (off (oA m0) 24) 1536 := NativeRustcVm.NoWrap.sub hw (by native_decide)
  unfold NoWrap ringWBytes coeffCount at hw
  rw [Sym.inRange_iff hw', NativeRustcVm.toNat_add_ofNat (by omega)] at hq
  exact (Sym.inRange_iff (o_noWrap h)).mpr (by unfold ringWBytes coeffCount; omega)

/-- A callee's stack lies in the `ring_switch` stack. -/
theorem stack_within (h : RingSwitchPre a s m0) {m : MachineData} (hf : SFr m0 m)
    {N' : Nat} (hle : 464 + N' ≤ ringSwitchStack) {q : BitVec 64}
    (hq : InRange (stackBelow m N') N' q) : Within m0 q := by
  have hn := hN h
  have hsp := m0.regs.SP.toNat_lt
  have hw : NoWrap (base m0 (464 + N')) N' := by
    unfold NoWrap; rw [base_toNat (by omega)]; omega
  rw [stackBelow_eq hf.sp (by omega), Sym.inRange_iff hw, base_toNat (by omega)] at hq
  exact .inl ((Sym.inRange_iff (nw_stack h)).mpr (by rw [base_toNat hn]; omega))

/-- A callee writing only its stack and the external outputs leaves frame locals intact. -/
theorem local_keep (h : RingSwitchPre a s m0) {m m' : MachineData} (hf : SFr m0 m)
    {N' : Nat} (hn : 464 + N' ≤ ringSwitchStack)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N') N' q ∨ outs m0 q))
    {o : Nat} {bs : List UInt8} (ho : o < 464) (hle : o + bs.length ≤ 464)
    (hbs : NativeRustcVm.BytesAt m.dmem (off (fb m0) o) bs) :
    NativeRustcVm.BytesAt m'.dmem (off (fb m0) o) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hbs hs fun i hi hq ↦ ?_
  rcases hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange_add (local_offStack h hf ho hn)
      (local_readable h hf hle).2 (base_noWrap (hf.stackOk h.1 (by native_decide) hn).2.1) hi hq
  · rw [NativeRustcVm.addr_add_add] at hq
    have hw := fbw h
    unfold NoWrap at hw
    exact outs_frame h _ hq (NativeRustcVm.inRange_add (by omega) (by omega))

/-- Call `ring_coefficients(f, g, out.coefficients)`. -/
theorem stepCoeff (hp : Placed code k) (h : RingSwitchPre a s m0)
    (hrc : Spec (Labels.label NativeRustcVmArm.Vm.RingCoefficients.entryLabel)
      RingCoefficientsPre RingCoefficientsPost) {s2 : TState} {f g : Array EW} {m : MachineData}
    (hG : G2 a s2 f g m0 m) {R : MachineState → Prop}
    (cont : ∀ m', G3 a s2 f g m0 m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have hwf := envM_wf h hG.fr
  have hm := matchM h hG.fr
  refine exec_then (hb b4_in_code (by simp [b4]) hp) run_b4 hwf hm fun st hm' hpc ↦ ?_
  have hf := framed_block hG.fr hm hm' hwf rfl rfl (by native_decide)
  have hd := hm'.dmem_eq hwf rfl
  have e0 : st.data.regs.X0.toBitVec = off (fb m0) fOff := hm'.regs .X0 (.ptr 0 8) rfl
  have e1 : st.data.regs.X1.toBitVec = off (fb m0) gOff := hm'.regs .X1 (.ptr 0 200) rfl
  have e2 : st.data.regs.X2.toBitVec = off (oA m0) 24 :=
    (hm'.regs .X2 (.bin .add .W64 (.reg .X19) (.lit 24)) rfl).trans (by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hG.x19]; rfl)
  have hn : 464 + ringCoefficientsStack ≤ ringSwitchStack := by native_decide
  have hout := h.2.2.2.2.1
  have how := o_noWrap h
  have hoN : (oA m0).toNat + 1560 ≤ 2 ^ 64 := how
  have eoff : (off (oA m0) 24).toNat = (oA m0).toNat + 24 :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  have hrw : NoWrap (off (oA m0) 24) 1536 := NativeRustcVm.NoWrap.sub how (by native_decide)
  have ha (o : Nat) (ho : o < 464) (hle : o + 192 ≤ 464) :
      Apart (off (oA m0) 24) 1536 (off (fb m0) o) 192 := by
    have hh := local_apart h ho hle (o_frame h).symm
    exact NativeRustcVm.Apart.mono hh.symm
      (by rw [eoff]; omega) (by rw [eoff, Nat.add_assoc, ringWBytes, coeffCount]) le_rfl le_rfl
  have hpre : RingCoefficientsPre st.data := by
    simp only [RingCoefficientsPre, ArrOk, e0, e1, e2]
    refine ⟨hf.stackOk h.1 (by native_decide) hn,
      ⟨local_readable h hf (by native_decide), local_offStack h hf (by native_decide) hn⟩,
      ⟨local_readable h hf (by native_decide), local_offStack h hf (by native_decide) hn⟩,
      ⟨⟨fun i hi ↦ hf.kept _ (NativeRustcVm.Mapped.sub hout.1 (by native_decide) i hi), hrw⟩, ?_⟩,
      ha fOff (by native_decide) (by native_decide), ha gOff (by native_decide) (by native_decide)⟩
    have hp := hf.apart (hN h) hout.2.2.2.2.1 hn
    change Apart (oA m0) ringWBytes _ _ at hp
    exact NativeRustcVm.Apart.mono hp
      (by rw [eoff]; omega) (by rw [eoff, Nat.add_assoc, ringWBytes]) le_rfl le_rfl
  have hnext : k + b4Offset + b4.length = k + b5Offset := by rw [Nat.add_assoc, b4_next]
  have lift {m'} (hq : RingCoefficientsPost st.data m') :
      SameOutside st.data.dmem m'.dmem
        (fun q ↦ InRange (stackBelow st.data ringCoefficientsStack) ringCoefficientsStack q ∨ outs m0 q) :=
    NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq ↦ hq.elim
      (fun hh ↦ .inr (.inl (coef_within h (by rwa [e2] at hh)))) .inl
  refine hf.leafAt (hN h) hn keep_cs slots_le (outs_frame h) hrc
    (by simpa only [PcOk, hnext] using hpc) hpre (fun _ q ↦ ⟨lift q, q.2.2⟩) fun m' hf' q hcs ↦ ?_
  have hfat : NativeRustcVm.EWsAt st.data.dmem (off (fb m0) fOff) f.toList := by rw [hd]; exact hG.fAt
  have hgat : NativeRustcVm.EWsAt st.data.dmem (off (fb m0) gOff) g.toList := by rw [hd]; exact hG.gAt
  have hc := q.1
  rw [e2, arr, e0, arr, e1, ringWidth, arr_of_sample hfat hG.fs, arr_of_sample hgat hG.gs] at hc
  refine cont m' ⟨⟨⟨hf', (hcs .X19 rfl).trans ((Match.reg_eq hm hm' (r := .X19) rfl rfl).trans hG.x19),
    (hcs .X20 rfl).trans ((Match.reg_eq hm hm' (r := .X20) rfl rfl).trans hG.x20),
    (hcs .X21 rfl).trans ((Match.reg_eq hm hm' (r := .X21) rfl rfl).trans hG.x21), ?_⟩,
    hG.fs, hG.gs, ?_, ?_⟩, hc⟩
  · apply ts_keep h (by rw [hd]; exact hG.ts) q.2.2.2.2 q.2.1
    intro p hp
    exact hp.elim (fun hq ↦ .inr (coef_within h (by rwa [e2] at hq))) (stack_within h hf hn)
  · exact local_keep h hf hn (lift q) (by native_decide)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hG.fs]; native_decide) hfat
  · exact local_keep h hf hn (lift q) (by native_decide)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hG.gs]; native_decide) hgat

end

end NativeRustcVmArm.Ring.Switch
