module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Pre
import NativeRustcVm.Arrays.ReadLemmas

/-! The prologue computes the two segment weights and records the successful result. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.SlotWeights
open NativeRustcVm (WordAt EWAt EWsAt)
open NativeRustcVm.Transcript (off off_off off_zero toNat_off Mapped.keeps inRange_off_self
  inRange_iff' inRange_off_iff not_inRange_of_apart)

local notation "InRange" => NativeRustcVm.InRange
local notation "NoWrap" => NativeRustcVm.NoWrap

@[expose] public section

structure ProDone (m0 : MachineData) (segment weights slots : Array EW) (d : MachineData) : Prop where
  ctx : Ctx m0 8 d
  rowReg : reg d .rbx = rowA m0
  weightsReg : reg d .r15 = wA m0
  countReg : reg d .r14 = BitVec.ofNat 64 slots.size
  slotBase : FWord m0 d 16 (slA m0)
  accepted : FWord m0 d 56 1#64
  kernel : EWsAt d.dmem (off (fb m0) 24) (eqKernel segment).toList

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}

theorem prologue (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b2Offset) ∧
      ProDone m0 segment weights slots s.data) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hF : frameBytes = 192 := rfl
  let ret0 := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hwf0 := wf_frame h (d := m0) (ret := ret0) (fun _ hx ↦ hx)
  have hm0 : Match (frameEnv m0 m0 frameBytes [] (fun _ ↦ 0) ret0) entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0
    (fun _ _ ↦ rfl) hm0 fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, hmem1, hs16, hbx, h14, h15, hdi, hsi, hdx, hcx⟩ := ok_b0
  have hf1 : Frame m0 frameBytes savedSlots 0 st1.data :=
    Frame.of_prologue Frame.entry hwf0 hm1 hpro slots_le (by decide)
  have hsp1 : rspOf st1.data = fb m0 := by rw [hf1.sp, off_zero]
  have hs1 := sameOutside_low hwf0 hm1 (r := 0) rfl (show frameBytes ≤ 200 by decide) hmem1
  have hctx1 : Ctx m0 0 st1.data :=
    ⟨hf1, fun q hq ↦ hs1 q (fun hw ↦ hq (Or.inr (frame_in_stack h hw)))⟩
  have hl16 : FWord m0 st1.data 16 (slA m0) :=
    fw_write (o := 16) (v := .reg .rcx) hm1 (by decide) hs16
  have hrow1 : reg st1.data .rbx = rowA m0 := hm1.regs _ _ hbx
  have hweights1 : reg st1.data .r15 = wA m0 := hm1.regs _ _ h15
  have hcount1 : reg st1.data .r14 = BitVec.ofNat 64 slots.size :=
    (hm1.regs _ _ h14).trans (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; exact h.slotArg
      exact h.slotArg ▸ (reg m0 .r8).isLt))
  have hdi1 : reg st1.data .rdi = ptA m0 := hm1.regs _ _ hdi
  have hsi1 : (reg st1.data .rsi).toNat = 1 := by
    rw [show reg st1.data .rsi = reg m0 .rsi from hm1.regs _ _ hsi, h.segArg, h.segSize]
  have hdx1 : reg st1.data .rdx = off (fb m0) 24 :=
    (hm1.regs _ _ hdx).trans (eval_ptr0 24)
  have hcx1 : (reg st1.data .rcx).toNat = 2 := by
    rw [show reg st1.data .rcx = 2#64 from hm1.regs _ _ hcx]
    rfl
  have hbudget : frameBytes + eqKernelStack ≤ slotWeightsStack := by decide
  have hfnw := (frame_ok h hf1.kept).2
  have hspn := stackBelow_toNat (m := m0) (n := slotWeightsStack) h.st.1
  have hfbn := stackBelow_toNat (m := m0) (n := frameBytes) (by have := h.st.1; omega)
  have hkn := stackBelow_toNat (m := st1.data) (n := eqKernelStack) (by
    rw [hsp1, hfbn]
    have := h.st.1
    omega)
  have hop : (off (fb m0) 24).toNat = (fb m0).toNat + 24 := toNat_off (by
    unfold NativeRustcVm.NoWrap at hfnw; omega)
  have hpa := h.pointStack
  unfold NativeRustcVm.Apart at hpa
  rw [h.segSize, hspn] at hpa
  have hpre1 : EqKernelPre st1.data := by
    unfold EqKernelPre SliceOk Readable OffStack
    rw [hdi1, hsi1, hdx1, hcx1]
    have hpok := h.pointOk
    rw [h.segSize] at hpok
    refine ⟨stackOk_callee h.st hf1.kept hsp1 hbudget, by decide,
      ⟨⟨Mapped.keeps hpok.1 hf1.kept, hpok.2⟩, ?_⟩,
      ⟨⟨mapped_off (frame_ok h hf1.kept).1 (by decide), ?_⟩, ?_⟩, ?_⟩
    · unfold NativeRustcX64.Apart
      rw [hkn, hsp1, hfbn]
      omega
    · unfold NativeRustcVm.NoWrap at hfnw
      unfold NativeRustcX64.NoWrap
      rw [hop]
      omega
    · unfold NativeRustcX64.Apart
      rw [hkn, hsp1, hop]
      have hkb : eqKernelStack ≤ (fb m0).toNat := by
        rw [hfbn]
        have := h.st.1
        omega
      omega
    · unfold NativeRustcX64.Apart
      rw [hop, hfbn]
      omega
  have hp1 : EWsAt st1.data.dmem (ptA m0) segment.toList :=
    NativeRustcVm.Transcript.bytesAt_congr h.point fun j hj ↦ hs1 _ fun hq ↦ by
      rw [NativeRustcVm.Transcript.length_flatMap_ewBytes, Array.length_toList] at hj
      have hpN := h.pointOk.2
      have hpR : InRange (ptA m0) (16 * segment.size) (off (ptA m0) j) := by
        exact inRange_off_self hj (by have := h.segSize; omega)
      exact not_inRange_of_apart h.pointStack (noWrap_stackBelow h.st) hpN
        (inRange_mono (frame_in_stack h hq) (by omega)) hpR
  refine call_then hpc1 heq hpre1 fun st2 hpc2 hrsp2 ⟨hpost, hchg, hsv2⟩ ↦ ?_
  simp only [hsi1, hcx1, show 2 ^ 1 ≤ 2 by decide, ite_true] at hpost
  obtain ⟨hok, _, hker⟩ := hpost
  have hs : slice st1.data (reg st1.data .rdi) (reg st1.data .rsi) = segment := by
    unfold slice
    rw [hdi1, hsi1, ← h.segSize]
    have he := NativeRustcVm.ewsOf_of_ewsAt hp1
    rw [Array.length_toList] at he
    exact congrArg List.toArray he
  rw [hs, hdx1] at hker
  unfold Changes at hchg
  rw [hdx1, hcx1] at hchg
  have hcal : ∀ q, InRange (stackBelow st1.data eqKernelStack) eqKernelStack q →
      InRange (stackBelow m0 slotWeightsStack) slotWeightsStack q ∧ ¬ InRange (fb m0) 200 q :=
    fun _ hq ↦ inRange_callee hsp1 h.st.2.1 h.st.1 hbudget hq
  have hsafe (j : Nat) (hj : j < 200) (ha : j < 24 ∨ 56 ≤ j) :
      ¬ (InRange (off (fb m0) 24) 32 (off (fb m0) j) ∨
        InRange (stackBelow st1.data eqKernelStack) eqKernelStack (off (fb m0) j)) := by
    unfold NativeRustcVm.NoWrap at hfnw
    rintro (hc | hc)
    · rw [inRange_off_iff (by omega) (by omega)] at hc
      omega
    · exact (hcal _ hc).2 (inRange_off_self hj (by omega))
  have hf2 : Frame m0 frameBytes savedSlots 8 st2.data :=
    Frame.call_at hf1 hsv2 hrsp2 hchg (fun p hp j hj ↦
      hsafe _ (by have := slots_le p hp; omega) (by have := slots_ge p hp; omega))
      (fun j hj ↦ hsafe _ (by omega) (by omega))
  have hctx2 : Ctx m0 8 st2.data := hctx1.step hf2 hchg fun q hq ↦ Or.inr (by
    rcases hq with hq | hq
    · exact frame_in_stack h (off_in (hfnw.mono (by decide)) (by decide) hq)
    · exact (hcal _ hq).1)
  have hl16₂ : FWord m0 st2.data 16 (slA m0) :=
    NativeRustcVm.Transcript.bytesAt_congr hl16 fun j hj ↦ by
      rw [NativeRustcVm.length_wordBytes] at hj
      rw [NativeRustcVm.Transcript.off_add]
      exact hchg _ (hsafe _ (by omega) (by omega))
  have hwf2 := wf_frame h hf2.kept (ret := 0)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf2 nofun
    (hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b0_next))
    (match_body hf2) fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hw56, hrbx, hr14, hr15⟩ := ok_b1
  have hctx3 := hctx2.of_block h hwf2 hm3 hmid3 fun w hw ↦ by
    obtain ⟨hr, ho, hn⟩ := hmem3 w hw
    exact ⟨hr, by omega⟩
  have hl56 : FWord m0 st3.data 56 1#64 := by
    simpa only [Sym.eval, show (frameEnv m0 st2.data frameBytes []).regs .rax = 1#64 from hok]
      using fw_write (o := 56) (v := .reg .rax) hm3 (by decide) hw56
  have hker3 : EWsAt st3.data.dmem (off (fb m0) 24) (eqKernel segment).toList :=
    NativeRustcVm.Transcript.bytesAt_congr hker fun j hj ↦ by
      rw [NativeRustcVm.Transcript.length_flatMap_ewBytes, Array.length_toList,
        NativeVm.Math.Keccak.eqKernel_size, h.segSize] at hj
      rw [NativeRustcVm.Transcript.off_add]
      exact hm3.get?_mem0 hwf2 (not_written0 hwf2 hm3 (by decide) (by omega) fun w hw _ ↦
        Or.inr (by have := (hmem3 w hw).2.1; omega))
  have hcond : ((SBool.cmp .eq .W64 (.reg .rax) (.lit 1)).not).eval
      (frameEnv m0 st2.data frameBytes [] (fun _ ↦ 0) 0) = false := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64]
    rw [show (frameEnv m0 st2.data frameBytes []).regs .rax = 1#64 from hok]
    rfl
  simp only [PcOk, hcond, Bool.false_eq_true, ite_false] at hpc3
  refine .done _ ⟨hpc3.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b1_next),
    ⟨hctx3, (hm3.regs _ _ hrbx).trans ((hsv2.1 .rbx rfl).trans hrow1),
      (hm3.regs _ _ hr15).trans ((hsv2.1 .r15 rfl).trans hweights1),
      (hm3.regs _ _ hr14).trans ((hsv2.1 .r14 rfl).trans hcount1), ?_, hl56, hker3⟩⟩
  exact fw_keep hwf2 hm3 (by decide) (by decide) hl16₂ fun w hw _ ↦
    Or.inr (by have := (hmem3 w hw).2.1; omega)

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
