module

public import NativeRustcVmX64.Ring.Weight.Basic
public meta import NativeRustcVmX64.Ring.Weight.Basic

/-! `ring_weight` clears its local powers array, then dispatches by the length of `r`.
The prologue and the call only write to the stack; the final result slot is not touched. -/
namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Ring.LeafFrame NativeRustcVmX64.Vm.RingWeight
open NativeRustcVm.Transcript (off off_add off_zero toNat_off)
open NativeRustcVm (WordAt)

public section

set_option linter.concreteInstances false
section

variable [Labels] {m d : MachineData}

/-- The prologue's full symbolic frame includes the saved return address but is disjoint from
both the structure return slot and the loader slot used to call `memset`. -/
theorem entry_disjoint (h : RingWeightPre m) :
    Apart (out m) 32 (fb m) 1112 ∧ Apart (gotAddr "memset") 8 (fb m) 1112 ∧
      Apart (gotAddr "memset") 8 (out m) 32 := by
  have hg := h.2.2.2.2.2.2.1 "memset" (by simp)
  exact ⟨apart_frame h.2.2.2.2.2.1.2.1 h.1.1 frameLe,
    apart_frame hg.2.2.1 h.1.1 frameLe, hg.2.2.2 (out m, 32) (by simp [out])⟩

private theorem entry_match (h : RingWeightPre m) (ret : BitVec 64) :
    (E m m [(gotAddr "memset", 8)] ret).WF ∧ Match (E m m [(gotAddr "memset", 8)] ret) entry m := by
  have hg := h.2.2.2.2.2.2
  refine ⟨frame_wf ⟨frame_mapped h.1 frameLe, frameNW h⟩ ?_
    (List.pairwise_pair.mpr (entry_disjoint h).2.1.symm), ?_⟩
  · intro a ha
    rw [List.mem_singleton] at ha
    subst a
    exact ⟨hg.mapped (by simp), (hg.1 "memset" (by simp)).2.1⟩
  · apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simpa [Sym.eval, Env.base, frameEnv] using hg.byte (by simp : "memset" ∈ _) hi

private theorem memset_pre (h : RingWeightPre m) (hc : Ctx m 0 d)
    (hd : reg d .rdi = off (fb m) 192) (hn : reg d .rdx = 864#64) : MemsetPre d := by
  have hc' : F + 0 ≤ N := by native_decide
  have hd' := localArg h.1 hc' hc.frame (o := 192) (k := 864) (by native_decide) (by native_decide)
  have hs : rspOf d = fb m := hc.frame.sp.trans (off_zero _)
  unfold MemsetPre
  rw [hd, hn]
  exact ⟨stackOk_callee h.1 hc.frame.kept hs hc', hd'.1.1, hd'.1.2,
    by simpa [OffStack, stackBelow] using hd'.2⟩

private theorem memset_after (h : RingWeightPre m) (hc : Ctx m 0 d) {d' : MachineData}
    (hd : reg d .rdi = off (fb m) 192) (hn : reg d .rdx = 864#64)
    (hsp : rspOf d' = rspOf d + 8#64) (hq : MemsetPost d d')
    (hqptr : localWord m d 144 (qPtr m)) :
    Ctx m 8 d' ∧ localWord m d' 144 (qPtr m) := by
  obtain ⟨_, _, hs, hsv⟩ := hq
  rw [hd, hn] at hs
  have ha := localArea (W := fun _ ↦ False) h.1 frameLe (L := 1056) (o := 192) (n := 864)
    (by native_decide) (by native_decide)
  refine ⟨hc.call ha (by native_decide) hsv hsp hs slotsBounds, keepWord hqptr fun i hlo hhi ↦ ?_⟩
  exact hs _ (notLocal h (by decide : 192+864 ≤ 1112) (by omega) (.inl (by omega)))

end

variable [Host] {k : Nat} {m d : MachineData}
abbrev EntryResult (k : Nat) (m : MachineData) (fin : MachineState) : Prop :=
  (fin.pc = Host.addrOf (k + b4Offset) ∧ nR m = 0 ∧ Ctx m 8 fin.data ∧
    localWord m fin.data 128 (out m) ∧ reg fin.data .r12 = cPtr m) ∨
  (Ctx m 8 fin.data ∧ CopyLive m fin.data ∧
    ((fin.pc = Host.addrOf (k + b7Offset) ∧ 2 ≤ nR m) ∨
      (fin.pc = Host.addrOf (k + b10Offset) ∧ reg fin.data .rcx = 0 ∧ nR m = 1)))

private theorem dispatch (hp : Placed code k) (h : RingWeightPre m) (hc : Ctx m 8 d)
    (h13 : reg d .r13 = reg m .rdx) (h15 : reg d .r15 = rPtr m)
    (h12 : reg d .r12 = cPtr m) (hbx : reg d .rbx = reg m .r8)
    (h14 : reg d .r14 = out m) (hqptr : localWord m d 144 (qPtr m)) :
    Eventually (step1 Host.exe) (EntryResult k m) ⟨d, Host.addrOf (k + b1Offset)⟩ := by
  have hwf : (E m d [] 0).WF := wfBare h hc
  refine exec_then (placed hp b1_in_code) run_b1 hwf (by intro l he; cases he) (stkMatch hc)
    fun st hm hpc ↦ ?_
  have hc₁ : Ctx m 8 st.data := blockLow h hc hwf hm (by native_decide) (by unfold Writes; native_decide)
  have ho : localWord m st.data 128 (out m) := by
    have he := storedWord hm (o := 128) (a := .reg .r14) (by native_decide) (by intro i hi; interval_cases i <;> rfl)
    exact h14 ▸ he
  have hq₁ := keepWord hqptr fun i hlo hhi ↦ blockKeep h hwf hm (by omega) fun w hw ↦ by
    simp only [List.mem_singleton] at hw
    subst w
    exact ⟨rfl, .inr (show 128 + 8 ≤ i by omega)⟩
  have r13 : reg st.data .r13 = reg m .rdx := (hm.regs .r13 (.reg .r13) rfl).trans h13
  have r15 : reg st.data .r15 = rPtr m := (hm.regs .r15 (.reg .r15) rfl).trans h15
  have r12 : reg st.data .r12 = cPtr m := (hm.regs .r12 (.reg .r12) rfl).trans h12
  have rbx : reg st.data .rbx = reg m .r8 := (hm.regs .rbx (.reg .rbx) rfl).trans hbx
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r13) (.reg .r13)) (.lit 0)).eval (E m d [] 0) =
      decide (nR m = 0) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, BitVec.and_self]
    change (reg d .r13 == 0#64) = decide (nR m = 0)
    rw [h13]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun e ↦ congrArg BitVec.toNat e, fun e ↦ BitVec.eq_of_toNat_eq e⟩
  change st.pc = (if _ then Labels.label label_13 else Host.addrOf (k + b1Offset + b1.length)) at hpc
  rw [hz] at hpc
  by_cases h0 : nR m = 0
  · have hl : Labels.label label_13 = Host.addrOf (k + b4Offset) := hp.label label_13_at
    exact .done _ (.inl ⟨by simpa [h0, hl] using hpc, h0, hc₁, ho, r12⟩)
  have hpc₁ : st.pc = Host.addrOf (k + b2Offset) := by simpa [h0, Nat.add_assoc, b1_next] using hpc
  have hwf₁ : (E m st.data [] 0).WF := wfBare h hc₁
  refine exec_at (placed hp b2_in_code) run_b2 hwf₁ (by intro l he; cases he) hpc₁ (stkMatch hc₁)
    fun st₂ hm₂ hpc₂ ↦ ?_
  have hc₂ : Ctx m 8 st₂.data := blockLow h hc₁ hwf₁ hm₂ (by native_decide) (by unfold Writes; native_decide)
  have hd₂ : st₂.data.dmem = st.data.dmem := hm₂.dmem_eq hwf₁ rfl
  have hax : reg st₂.data .rax = BitVec.ofNat 64 (8 * nR m) := by
    refine (hm₂.regs .rax (.bin .mul .W64 (.reg .r13) (.lit 8)) rfl).trans ?_
    change reg st.data .r13 * 8#64 = BitVec.ofNat 64 (8 * nR m)
    rw [r13, BitVec.ofNat_mul]
    change _ = 8#64 * BitVec.ofNat 64 (reg m .rdx).toNat
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]
  have hl₂ : CopyLive m st₂.data := ⟨(hm₂.regs .r13 (.reg .r13) rfl).trans r13,
    (hm₂.regs .r15 (.reg .r15) rfl).trans r15, (hm₂.regs .r12 (.reg .r12) rfl).trans r12,
    (hm₂.regs .rbx (.reg .rbx) rfl).trans rbx, hax,
    by simpa only [localWord, hd₂] using ho, by simpa only [localWord, hd₂] using hq₁⟩
  have hne : (SBool.cmp .eq .W64 (.reg .r13) (.lit 1)).not.eval (E m st.data [] 0) =
      decide (nR m ≠ 1) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval]
    change (!(reg st.data .r13 == 1#64)) = decide (nR m ≠ 1)
    rw [r13]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
    exact not_congr ⟨fun e ↦ congrArg BitVec.toNat e, fun e ↦ BitVec.eq_of_toNat_eq e⟩
  change st₂.pc = (if _ then Labels.label label_19 else Host.addrOf (k + b2Offset + b2.length)) at hpc₂
  rw [hne] at hpc₂
  by_cases h1 : nR m = 1
  · have hpc₃ : st₂.pc = Host.addrOf (k + b3Offset) := by simpa [h1, Nat.add_assoc, b2_next] using hpc₂
    have hwf₂ : (E m st₂.data [] 0).WF := wfBare h hc₂
    refine exec_at (placed hp b3_in_code) run_b3 hwf₂ (by intro l he; cases he) hpc₃ (stkMatch hc₂)
      fun st₃ hm₃ hpc₄ ↦ ?_
    have hc₃ : Ctx m 8 st₃.data := blockLow h hc₂ hwf₂ hm₃ (by native_decide) (by unfold Writes; native_decide)
    have hd₃ : st₃.data.dmem = st₂.data.dmem := hm₃.dmem_eq hwf₂ rfl
    have hl₃ : CopyLive m st₃.data := ⟨(hm₃.regs .r13 (.reg .r13) rfl).trans hl₂.r13,
      (hm₃.regs .r15 (.reg .r15) rfl).trans hl₂.r15, (hm₃.regs .r12 (.reg .r12) rfl).trans hl₂.r12,
      (hm₃.regs .rbx (.reg .rbx) rfl).trans hl₂.rbx, (hm₃.regs .rax (.reg .rax) rfl).trans hl₂.rax,
      by simpa only [localWord, hd₃] using hl₂.out, by simpa only [localWord, hd₃] using hl₂.qPtr⟩
    have hl : Labels.label label_4 = Host.addrOf (k + b10Offset) := hp.label label_4_at
    exact .done _ (.inr ⟨hc₃, hl₃, .inr ⟨hpc₄.trans hl, hm₃.regs .rcx (.lit 0) rfl, h1⟩⟩)
  · have hl : Labels.label label_19 = Host.addrOf (k + b7Offset) := hp.label label_19_at
    exact .done _ (.inr ⟨hc₂, hl₂, .inl ⟨by simpa [h1, hl] using hpc₂, by omega⟩⟩)

/-- The exact prologue, GOT call and three-way dispatch to the sum or powers-copy paths. -/
theorem enterW (hp : Placed code k) (hmset : Spec (Labels.label "memset") MemsetPre MemsetPost) :
    ∀ m, RingWeightPre m → Eventually (step1 Host.exe) (EntryResult k m) ⟨m, Labels.label entryLabel⟩ := by
  intro m h
  let ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  obtain ⟨hwf, hm⟩ := entry_match h ret
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine exec_then (placed hp b0_in_code) run_b0 hwf (fun _ _ ↦ rfl) hm fun st hm₀ hpc ↦ ?_
  have hs₀ := sameOutside_low hwf hm₀ (r := 0) rfl (show 1104 ≤ 1112 by native_decide) (by native_decide)
  have hc : Ctx m 0 st.data :=
    ⟨Frame.of_prologue Frame.entry hwf hm₀ (by native_decide) (fun p hp ↦ (slotsBounds p hp).2) slotsCs,
      hs₀.mono (fun q hq ↦ (localArea (W := fun _ ↦ False) h.1 frameLe
        (L := 1104) (o := 0) (n := 1104) (by native_decide) (by native_decide)).own q
          (by change NativeRustcVm.InRange (off (fb m) 0) 1104 q
              simpa only [off_zero] using hq))⟩
  have hd := (hm₀.regs .rdi (.ptr 0 192) rfl).trans (eval_ptr0 192)
  have hn : reg st.data .rdx = 864#64 := hm₀.regs .rdx (.lit 864) rfl
  have hq₀ : localWord m st.data 144 (qPtr m) := storedWord hm₀ (o := 144) (a := .reg .rcx)
    (by native_decide) (by intro i hi; interval_cases i <;> rfl)
  refine call_then hpc hmset (memset_pre h hc hd hn) fun st₁ hpc₁ hsp₁ hpost ↦ ?_
  obtain ⟨hc₁, hq₁⟩ := memset_after h hc hd hn hsp₁ hpost hq₀
  have hs := hpost.2.2.2
  have hpc' : st₁.pc = Host.addrOf (k + b1Offset) := by rwa [Nat.add_assoc, b0_next] at hpc₁
  have he := dispatch hp h hc₁ ((hs.1 .r13 rfl).trans (hm₀.regs .r13 (.reg .rdx) rfl))
    ((hs.1 .r15 rfl).trans (hm₀.regs .r15 (.reg .rsi) rfl))
    ((hs.1 .r12 rfl).trans (hm₀.regs .r12 (.reg .r9) rfl))
    ((hs.1 .rbx rfl).trans (hm₀.regs .rbx (.reg .r8) rfl))
    ((hs.1 .r14 rfl).trans (hm₀.regs .r14 (.reg .rdi) rfl)) hq₁
  cases st₁ with | mk d pc => cases hpc'; exact he

end
end NativeRustcVmX64.Ring.Weight
