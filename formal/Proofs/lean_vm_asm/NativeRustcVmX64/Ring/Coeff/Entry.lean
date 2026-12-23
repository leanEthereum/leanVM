module

public import NativeRustcVmX64.Ring.Coeff.Turn
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names

namespace NativeRustcVmX64.Ring.Coeff

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVm.Transcript (off off_add off_zero toNat_off)
open NativeRustcVm (EWAt EWsAt WordAt ewsOf ewOf)
open NativeRustcVm.Ring NativeRustcVmX64.Vm.RingCoefficients

set_option Elab.async false

public section

abbrev CopySpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost

variable [Host] {m : MachineData} {k : Nat}

omit [Host] in
private theorem initG {d : MachineData} (hg : EWsAt d.dmem (loc m 64) (ewsOf m.dmem (g m) 8)) : WorkG m 0 0 d := by
  intro i hi
  have hl : i < (ewsOf m.dmem (g m) 8).length := by simpa using hi
  have he : G m 0 i = (ewsOf m.dmem (g m) 8)[i] := by
    rw [G, rc, rcAt_zero]
    change ((ewsOf m.dmem (g m) 8).toArray.getD i 0) = _
    rw [Array.getD, dite_eq_left (by simpa using hl)]
    change (ewsOf m.dmem (g m) 8).toArray[i] = _
    exact List.getElem_toArray _
  have hh := hg.getElem hl
  rw [← he] at hh
  change EWAt d.dmem (loc m 64 + BitVec.ofNat 64 (24 * i)) (G m 0 i) at hh
  rw [off_add] at hh
  simpa only [ite_eq_right (Nat.not_lt_zero i), gOff] using hh

private theorem setupLoop (h : RingCoefficientsPre m) (hp : Placed code k) {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (hc : Ctx m 8 st.data)
    (hb : reg st.data .rbx = out m) (hf : WordAt st.data.dmem (loc m 56) (UInt64.ofBitVec (f m)))
    (hg : WorkG m 0 0 st.data)
    (cont : ∀ fin, fin.pc = Host.addrOf (k + b2Offset) → Ctx m 8 fin.data → Bases m 0 fin.data →
      WorkG m 0 0 fin.data → Rows m 0 0 fin.data → Eventually (step1 Host.exe) R fin) :
    Eventually (step1 Host.exe) R st := by
  have hwf := bareWF (ret := 0) h hc.frame.kept
  have hin : Match (frameEnv m st.data 304 []) plain st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf nofun hpc hin fun cs hm hcp ↦ ?_
  have hs : SameOutside st.data.dmem cs.data.dmem (fun _ ↦ False) := by
    intro q _
    exact hm.get?_mem0 hwf (by rintro ⟨w, hw, _⟩; cases hw)
  have hc' := hc.block (o' := 8) hwf hm (by native_decide) (fun p hp ↦ (slotBounds p hp).2)
    (NativeRustcVm.SameOutside.mono hs nofun)
  refine cont cs (hcp.trans (by rw [Nat.add_assoc]; rfl)) hc'
    ⟨(hm.regs _ (.reg .rbx) rfl).trans hb, hm.regs _ (.lit 0) rfl,
      (hm.regs _ (.ptr 0 8) rfl).trans (eval_ptr0 8), wordKeep hf hs nofun⟩
    (preserveG hg hs nofun) ⟨NativeRustcVm.ewsAt_nil _ _, nofun⟩

theorem enter (h : RingCoefficientsPre m) (hp : Placed code k) (hmcpy : CopySpec)
    {R : MachineState → Prop}
    (cont : ∀ fin, fin.pc = Host.addrOf (k + b2Offset) → Ctx m 8 fin.data → Bases m 0 fin.data →
      WorkG m 0 0 fin.data → Rows m 0 0 fin.data → Eventually (step1 Host.exe) R fin) :
    Eventually (step1 Host.exe) R ⟨m, Labels.label NativeRustcVmX64.Vm.RingCoefficients.entryLabel⟩ := by
  let ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let E := frameEnv m m 304 [(gotAddr "memcpy", 8)] (fun _ ↦ 0) ret
  have hgot := h.2.2.2.2.2.2
  have hG := hgot.1 "memcpy" (by simp)
  have hwf : E.WF := frameWF h (fun _ hp ↦ hp)
    (fun p hp ↦ by rw [List.mem_singleton] at hp; subst p; exact ⟨hgot.mapped (by simp), hG.2.1⟩)
    (List.pairwise_pair.mpr (apart_frame hG.2.2.1 h.1.1 frameLe).symm)
  have hin : Match E entry m := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨Frame.entry.rsp_eval, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simpa [E, Sym.eval, Env.base, frameEnv] using hgot.byte (by simp : "memcpy" ∈ _) hi
  rw [hp.label NativeRustcVmX64.Vm.RingCoefficients.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf (fun _ _ ↦ rfl) hin fun cs hm hcp ↦ ?_
  have hs := lowFrame hwf hm (by decide : 304 ≤ 312) (by native_decide)
  have hc : Ctx m 0 cs.data :=
    ⟨Frame.entry.of_prologue hwf hm (by native_decide) (fun p hp ↦ (slotBounds p hp).2) (by native_decide),
      NativeRustcVm.SameOutside.mono hs fun _ hq ↦ localOwn h (by decide : 0 + 304 ≤ 304)
        (by simpa only [FrameRange, off_zero] using hq)⟩
  have hspill : WordAt cs.data.dmem (loc m 56) (UInt64.ofBitVec (f m)) :=
    wordAt_write (r := 0) (o := 56) (b := B m) hm rfl (by native_decide) (v := .reg .rdi) (by native_decide)
  have eDi : reg cs.data .rdi = loc m 64 := (hm.regs _ (.ptr 0 64) rfl).trans (eval_ptr0 64)
  have eSi : reg cs.data .rsi = g m := hm.regs _ (.reg .rsi) rfl
  have eDx : reg cs.data .rdx = 192#64 := hm.regs _ (.lit 192) rfl
  have sp := hc.frame.sp.trans (off_zero _)
  have hle : 304 + 0 ≤ N := frameLe
  have dst := localArg (o := 64) (k := 192) h.1 hle hc.frame (by native_decide) (by native_decide)
  have src : Readable cs.data (g m) 192 ∧ OffStack cs.data (g m) 192 0 := by
    simpa only [off_zero] using exteriorArg (o := 0) (k := 192) h.1 hle hc.frame h.2.2.1.1.1
      h.2.2.1.1.2 h.2.2.1.2 (by native_decide) (by native_decide)
  have hap : Apart (loc m 64) 192 (g m) 192 := by
    have hb : (B m).toNat + 312 ≤ 2 ^ 64 := frame_noWrap h.1 frameLe
    have ha := apart_frame h.2.2.1.2 h.1.1 frameLe
    change Apart (g m) 192 (B m) 312 at ha
    apply NativeRustcVmX64.Transcript.Apart.symm'
    unfold Apart NativeRustcVm.Apart at *
    rw [toNat_off (by omega : (B m).toNat + 64 < 2 ^ 64)]
    omega
  have hpre : MemcpyPre cs.data := by
    unfold MemcpyPre
    rw [eDi, eSi, eDx]
    exact ⟨stackOk_callee h.1 hc.frame.kept sp hle, dst.1.1, src.1.1, dst.1.2, src.1.2, hap,
      by
        right
        have hw : (B m).toNat + 312 ≤ 2 ^ 64 := frame_noWrap h.1 frameLe
        change (rspOf cs.data).toNat + 8 ≤ (off (B m) 64).toNat
        rw [show rspOf cs.data = B m from sp, toNat_off (by omega : (B m).toNat + 64 < 2 ^ 64)]
        omega⟩
  refine call_then hcp hmcpy hpre fun fin hf hp' ⟨_, hbytes, hso, hsv⟩ ↦ ?_
  rw [eDi, eSi, eDx] at hbytes
  rw [eDi, eDx] at hso
  have harea : CallArea m 304 N 256 (W m) (FrameRange m 64 192) :=
    localArea h.1 frameLe (by native_decide) (by native_decide)
  have hc' := hc.call harea (by native_decide) hsv hp' hso slotBounds
  have hf' := wordKeep hspill hso (fun i hi ↦ by
    change ¬ FrameRange m 64 192 (loc m 56 + BitVec.ofNat 64 i)
    rw [off_add]
    exact missLow h (by decide : 64 + 192 ≤ 312) (by omega) (.inl (by omega)))
  have hsrc : EWsAt cs.data.dmem (g m) (ewsOf m.dmem (g m) 8) := by
    refine NativeRustcVm.BytesAt.of_sameOutside (NativeRustcVm.ewsAt_of_mapped h.2.2.1.1.1) hs (fun i hi hq ↦ ?_)
    rw [NativeRustcVm.length_ewsBytes, NativeRustcVm.length_ewsOf] at hi
    exact offFrame h h.2.2.1.2 h.2.2.1.1.2 hi (inRange_mono hq (by native_decide))
  have hlen : ((ewsOf m.dmem (g m) 8).flatMap NativeRustcVm.ewBytes).length = 192 := by
    rw [NativeRustcVm.length_ewsBytes, NativeRustcVm.length_ewsOf]
  have hcopied := bytesOf_eq hsrc
  rw [hlen] at hcopied
  change NativeRustcVm.BytesAt fin.data.dmem (loc m 64) (bytesOf cs.data.dmem (g m) 192) at hbytes
  rw [hcopied] at hbytes
  exact setupLoop h hp (hf.trans (by rw [Nat.add_assoc]; rfl)) hc'
    ((hsv.1 .rbx rfl).trans (hm.regs _ (.reg .rdx) rfl)) hf' (initG hbytes) cont

end
end NativeRustcVmX64.Ring.Coeff
