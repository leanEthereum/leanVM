module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Checks
public import NativeRustcVm.Sumcheck.RoundPoly

/-! Read the three local values, then prepare the two equality output buffers. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.VerifyLayer
open NativeRustcVm (Region EWAt EWsAt WordAt)
open NativeRustcVm.Transcript (TStateAt tstateBytes)
open NativeRustcVm.KeccakGkr (off eqOff)

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

/-- The measured registers at the start of the two equality kernels. -/
structure LocalArgs (m0 m : MachineData) (v : EW) : Prop where
  x19 : m.regs.X19.toBitVec = loc m0 2488
  x21 : m.regs.X21 = v.c0
  x29 : m.regs.X29 = v.c1
  x22 : m.regs.X22 = v.c2
  x26 : m.regs.X26.toBitVec = off (sA m0) eqOff
  x28 : m.regs.X28.toBitVec = sA m0

/-- Run the read and prepare local buffers, preserving everything except the indicated locals
and transcript. -/
theorem values_run (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    {s₁ : TState} {pt lp : Array EW} {ch v : EW}
    (hz : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hr : Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s₁) (ReadScalarsPost a s₁))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b42Offset)) (hb : Body m0 st.data)
    (ht : TStateAt st.data.dmem (tA m0) a s₁) (hv : EWAt st.data.dmem (loc m0 2832) v)
    (hs : WordAt st.data.dmem (loc m0 72) m0.regs.X4)
    (hx : st.data.regs.X20.toBitVec = tA m0) (h19 : st.data.regs.X19.toBitVec = loc m0 2488)
    (hrun : runL s c m0 = rest5 c ch pt lp v s₁)
    (cont : ∀ m' tv ts, Body m0 m' → LocalArgs m0 m' v → TStateAt m'.dmem (tA m0) a ts →
      EWsAt m'.dmem (loc m0 2752) tv.toList → tv.size = 3 →
      runL s c m0 = (if checkB c (sumE (keccakInstanceWeights ch)) lp tv v then rest6 ch pt lp tv ts else none) →
      BeforeLocal m0 st.data.dmem m'.dmem →
      (∀ o n, o + n ≤ frameBytes → (o + n ≤ 2752 ∨ 3592 ≤ o) →
        NativeRustcVm.Layout.Same st.data.dmem m'.dmem (loc m0 o) n) →
      (∀ r ∈ ([.X25, .X27] : List XReg), m'.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) (Goal a s c m0) ⟨m', Host.addrOf (k + b46Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  have cx := ctx h
  have hF := bounds_frame.trans h.1.2.1
  have hfr := (Bus.frame_mapped h.1 bounds_frame).2
  refine block h hb (blk hp b42_in_code (by simp [b42])) e42 hpc rfl (by native_decide)
    fun st1 hb1 hm1 hc1 ↦ ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (wf_fr h hb) rfl
  have ho1 : st1.data.regs.X0.toBitVec = loc m0 2752 := hm1.regs .X0 (.ptr 0 2752) rfl
  have hl1 : st1.data.regs.X2.toNat = 72 := congrArg BitVec.toNat (hm1.regs .X2 (.lit 72) rfl)
  rw [NativeRustcVm.ewAt_iff] at hv
  have ld0 : (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 2832 8 = v.c0.toBitVec :=
    load_word hv.1
  have ld1 : (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 2840 8 = v.c1.toBitVec :=
    load_word (env := Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]) (r := 0) (off := 2840)
      ((NativeRustcVm.addr_add_add (base m0 frameBytes) 2832 8) ▸ hv.2.1)
  have ld2 : (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 2848 8 = v.c2.toBitVec :=
    load_word (env := Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]) (r := 0) (off := 2848)
      ((NativeRustcVm.addr_add_add (base m0 frameBytes) 2832 16) ▸ hv.2.2)
  have hv0 : st1.data.regs.getXReg .X21 = v.c0 := UInt64.toBitVec_inj.mp ((hm1.regs .X21 _ rfl).trans ld0)
  have hv1 : st1.data.regs.getXReg .X29 = v.c1 := UInt64.toBitVec_inj.mp ((hm1.regs .X29 _ rfl).trans ld1)
  have hv2 : st1.data.regs.getXReg .X22 = v.c2 := UInt64.toBitVec_inj.mp ((hm1.regs .X22 _ rfl).trans ld2)
  refine zero_call h hb1 hz (o := 2752) (n := 72) (by native_decide) (next := Host.addrOf (k + b43Offset))
    (by simpa only [PcOk, Nat.add_assoc, b42_next] using hc1) ho1 hl1 fun m2 hb2 hg hk hmem ↦ ?_
  have ht2 : TStateAt m2.dmem (tA m0) a s₁ := (hd1.symm ▸ ht).frame hk (fun _ hw ↦
    Bus.Gkr.frame_not_tstate cx (range_sub hfr (show 2752 + 72 ≤ frameBytes by native_decide) hw)) hmem
  refine block h hb2 (blk hp b43_in_code (by simp [b43])) e43 rfl rfl (by native_decide)
    fun st2 hb3 hm2 hc2 ↦ ?_
  have hdm2 : st2.data.dmem = m2.dmem := hm2.dmem_eq (wf_fr h hb2) rfl
  have hx2 : st2.data.regs.X0.toBitVec = tA m0 :=
    congrArg UInt64.toBitVec ((Bus.Gkr.reg_of hm2 (r := .X0) (r' := .X20) rfl).trans
      ((hg .X20 rfl).trans (Bus.Gkr.reg_of hm1 (r' := .X20) rfl))) |>.trans hx
  have ho2 : st2.data.regs.X1.toBitVec = loc m0 2752 := hm2.regs .X1 (.ptr 0 2752) rfl
  have hn2 : st2.data.regs.X2.toNat = 3 := congrArg BitVec.toNat (hm2.regs .X2 (.lit 3) rfl)
  refine read_call h hb3 (hdm2.symm ▸ ht2) hr (o := 2752) (n := 3) (by native_decide)
    (next := Host.addrOf (k + b44Offset)) (by simpa only [PcOk, Nat.add_assoc, b43_next] using hc2)
    hx2 ho2 hn2 fun m3 hb4 hret hout hg3 hmem3 ↦ ?_
  refine block h hb4 (blk hp b44_in_code (by simp [b44])) e44 rfl rfl (by native_decide)
    fun st3 hb5 hm3 hc3 ↦ ?_
  have hd3 : st3.data.dmem = m3.dmem := hm3.dmem_eq (wf_fr h hb4) rfl
  have hbr := branch_at hc3
  cases hR : (readScalars 3).run s₁ with
  | none =>
    have hz0 : m3.regs.getXReg .X0 = 0 := by rw [hR] at hret; exact hret
    have hpc' := hbr.1 (by simp only [Sym.eval, SBool.eval, Env.ofMachine, hz0]; native_decide)
    have he : Labels.label label_36 = Host.addrOf (k + b75Offset) := hp.label (j := b75Offset) label_36_at
    have hnil : runL s c m0 = none := by rw [hrun, rest5, hR]; rfl
    exact reject hp h (hpc'.trans he) hb5 hnil
  | some out =>
    obtain ⟨tv, ts⟩ := out
    have ho3 : m3.regs.getXReg .X0 = 1 := by rw [hR] at hret; exact hret
    have hpc' : st3.pc = Host.addrOf (k + b45Offset) := by
      have hh := hbr.2 (by simp only [Sym.eval, SBool.eval, Env.ofMachine, ho3]; native_decide)
      simpa only [Nat.add_assoc, b44_next] using hh
    obtain ⟨htv, hts⟩ := hout tv ts hR
    have hkeep {o n : Nat} (hon : o + n ≤ frameBytes) (hd : o + n ≤ 2752 ∨ 3592 ≤ o) :
        NativeRustcVm.Layout.Same st.data.dmem st3.data.dmem (loc m0 o) n := by
      have hh := local_same h hb3 (N := readScalarsStack) (o := o) (n := n) (p := 2752) (l := 72)
        (by native_decide) hon (by native_decide) (by omega) hmem3
      intro i hi
      rw [hd3, hh i hi, hdm2, ← hd1]
      apply hmem
      rw [NativeRustcVm.addr_add_add]
      exact Bus.Gkr.not_loc hF (show 2752 + 72 ≤ frameBytes by native_decide) (by omega) (by omega)
    have hs3 : WordAt st3.data.dmem (loc m0 72) m0.regs.X4 :=
      NativeRustcVm.Layout.WordAt.of_same hs (hkeep (o := 72) (n := 8) (by native_decide) (.inl (by native_decide))) (by native_decide)
    refine block h hb5 (blk hp b45_in_code (by simp [b45])) e45 hpc' rfl (by native_decide)
      fun st4 hb6 hm4 hc4 ↦ ?_
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq (wf_fr h hb5) rfl
    have hss : (Env.ofMachine st3.data [(base m0 frameBytes, frameBytes)]).load 0 72 8 = (sA m0) := load_word hs3
    have ho4 : st4.data.regs.X0.toBitVec = loc m0 2824 := hm4.regs .X0 (.ptr 0 2824) rfl
    have hn4 : st4.data.regs.X2.toNat = 768 := congrArg BitVec.toNat (hm4.regs .X2 (.lit 768) rfl)
    have hx28 : st4.data.regs.getXReg .X28 = m0.regs.X4 :=
      UInt64.toBitVec_inj.mp ((hm4.regs .X28 _ rfl).trans hss)
    have hx26 : (st4.data.regs.getXReg .X26).toBitVec = off (sA m0) eqOff := by
      have hh := hm4.regs .X26 _ rfl
      simp only [Sym.eval, hss, BinOp.apply, Sym.low_W64, Sym.ext_W64] at hh
      exact hh
    refine zero_call h hb6 hz (o := 2824) (n := 768) (by native_decide) (next := Host.addrOf (k + b46Offset))
      (by simpa only [PcOk, Nat.add_assoc, b45_next] using hc4) ho4 hn4 fun m4 hb7 hg4 hk4 hmem4 ↦ ?_
    have hreg (r : XReg) (hsv : calleeSaved r = true)
        (h_a : st4.data.regs.getXReg r = st3.data.regs.getXReg r)
        (h_b : st3.data.regs.getXReg r = m3.regs.getXReg r)
        (h_c : st2.data.regs.getXReg r = m2.regs.getXReg r) :
        m4.regs.getXReg r = st1.data.regs.getXReg r :=
      (hg4 r hsv).trans (h_a.trans (h_b.trans ((hg3 r hsv).trans (h_c.trans (hg r hsv)))))
    have hb19 := hreg .X19 rfl (Bus.Gkr.reg_of hm4 rfl) (Bus.Gkr.reg_of hm3 rfl) (Bus.Gkr.reg_of hm2 rfl)
    have hb21 := hreg .X21 rfl (Bus.Gkr.reg_of hm4 rfl) (Bus.Gkr.reg_of hm3 rfl) (Bus.Gkr.reg_of hm2 rfl)
    have hb29 := hreg .X29 rfl (Bus.Gkr.reg_of hm4 rfl) (Bus.Gkr.reg_of hm3 rfl) (Bus.Gkr.reg_of hm2 rfl)
    have hb22 := hreg .X22 rfl (Bus.Gkr.reg_of hm4 rfl) (Bus.Gkr.reg_of hm3 rfl) (Bus.Gkr.reg_of hm2 rfl)
    have hout : LocalArgs m0 m4 v := ⟨
      (congrArg UInt64.toBitVec (hb19.trans (Bus.Gkr.reg_of hm1 rfl))).trans h19,
      hb21.trans hv0, hb29.trans hv1, hb22.trans hv2,
      (congrArg UInt64.toBitVec (hg4 .X26 rfl)).trans hx26,
      congrArg UInt64.toBitVec ((hg4 .X28 rfl).trans hx28)⟩
    have hts4 : TStateAt m4.dmem (tA m0) a ts := (hd4.symm ▸ hd3.symm ▸ hts).frame hk4 (fun _ hw ↦
      Bus.Gkr.frame_not_tstate cx (range_sub hfr (show 2824 + 768 ≤ frameBytes by native_decide) hw)) hmem4
    have hsz := NativeRustcVm.Sumcheck.readScalars_size hR
    have htv4 : EWsAt m4.dmem (loc m0 2752) tv.toList :=
      NativeRustcVm.BytesAt.of_sameOutside (hd4.symm ▸ hd3.symm ▸ htv) hmem4 fun i hi hq ↦ by
        rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsz] at hi
        rw [NativeRustcVm.addr_add_add] at hq
        exact Bus.Gkr.not_loc hF (show 2824 + 768 ≤ frameBytes by native_decide) (by unfold frameBytes; omega) (by omega) hq
    have hrun' : runL s c m0 =
        (if checkB c (sumE (keccakInstanceWeights ch)) lp tv v then rest6 ch pt lp tv ts else none) := by
      rw [hrun, rest5, hR]
      rfl
    refine cont m4 tv ts hb7 hout hts4 htv4 hsz hrun' ?_ ?_ ?_
    · have h₀ : BeforeLocal m0 st.data.dmem st2.data.dmem := by
        rw [hdm2, ← hd1]
        exact NativeRustcVm.SameOutside.mono hmem fun _ hq ↦
          .inl (cx.inRange_frame (range_sub hfr (show 2752 + 72 ≤ frameBytes by native_decide) hq))
      have h₁ := before_call h hb3 (N := readScalarsStack) (o := 2752) (n := 72) (by native_decide) (by native_decide) hmem3
      have h₂ : BeforeLocal m0 m3.dmem m4.dmem := by
        rw [← hd3, ← hd4]
        exact NativeRustcVm.SameOutside.mono hmem4 fun _ hq ↦
          .inl (cx.inRange_frame (range_sub hfr (show 2824 + 768 ≤ frameBytes by native_decide) hq))
      exact h₀.trans (h₁.trans h₂)
    · intro o n hon hd
      refine (hkeep hon hd).trans ?_
      intro i hi
      rw [NativeRustcVm.addr_add_add, hmem4 _ (Bus.Gkr.not_loc hF (show 2824 + 768 ≤ frameBytes by native_decide)
        (by omega) (by omega)), hd4]
    · intro r hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;>
        exact (hreg _ rfl (Bus.Gkr.reg_of hm4 rfl) (Bus.Gkr.reg_of hm3 rfl) (Bus.Gkr.reg_of hm2 rfl)).trans
          (Bus.Gkr.reg_of hm1 rfl)

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
