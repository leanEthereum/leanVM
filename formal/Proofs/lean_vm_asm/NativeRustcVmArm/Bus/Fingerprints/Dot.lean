module

public import NativeRustcVmArm.Bus.Fingerprints.Frame
public meta import NativeRustcVmArm.Bus.Fingerprints.Frame

namespace NativeRustcVmArm.Bus.Fingerprints

open NativeRustcArm NativeRustcArm.Sym
open NativeVm.Model NativeRustcVmArm.Ring
open NativeRustcVm (EWAt EWsAt)

public section

abbrev DotSpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost

variable [Host] {m0 : MachineData}

structure DotArgs (m0 : MachineData) (o n : Nat) (m : MachineData) : Prop where
  x1 : m.regs.X1 = m0.regs.X1
  x2 : m.regs.X2.toNat = n
  x3 : m.regs.X3.toBitVec = loc m0 o
  x4 : m.regs.X4.toNat = n

omit [Host] in
private theorem weightApart (h : Pre m0) {n : Nat} (hn : n ≤ 6) : EWsOk m0 m0.regs.X1.toBitVec n N := by
  obtain ⟨hr, ho⟩ := h.weights.1
  exact ⟨⟨NativeRustcVm.Mapped.mono hr.1 (by omega), NativeRustcVm.NoWrap.mono hr.2 (by omega)⟩,
    by unfold OffStack Apart at ho ⊢; omega⟩

omit [Host] in
private theorem dotPre (h : Pre m0) {m : MachineData} {o n : Nat} (hf : Frame m0 m)
    (hr : DotArgs m0 o n m) (hn : n ≤ 6) (hn0 : 0 < n) (ho : o + 24 * n ≤ 400)
    (hout : Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 dotStack) : DotPre m := by
  obtain ⟨hW, ha⟩ := weightApart h hn
  unfold DotPre SliceOk
  rw [hr.x1, hr.x2, hr.x3, hr.x4]
  exact ⟨hf.stackOk h.stack rfl (Nat.le_refl _),
    ⟨Bus.Fr.readable hf hW, Bus.Fr.offStack hf h.stack ha (Nat.le_refl _)⟩,
    Bus.local_ok h.stack (Nat.le_refl _) ho hf.kept hf.sp, hout.1, hout.2, by simpa using hn0⟩

omit [Host] in
private theorem dotPost (h : Pre m0) {m m' : MachineData} {o n : Nat} {xs : List EW}
    (hf : Frame m0 m) (hr : DotArgs m0 o n m) (hn : n ≤ 6)
    (hx : EWsAt m.dmem (loc m0 o) xs) (hl : xs.length = n) (hq : DotPost m m') :
    EWAt m'.dmem m.regs.X0.toBitVec (dot (wt m0 n) xs.toArray) := by
  obtain ⟨hW, ha⟩ := weightApart h hn
  have hw : slice m m.regs.X1 m.regs.X2 = wt m0 n := by
    unfold slice wt
    rw [hr.x1, hr.x2, Bus.Fr.ewsOf_eq hf h.stack hW.2 ha]
    exact fun j hj ↦ Bus.not_inRange_of_apart h.weights.2.symm h.weights.1.1.2 h.output.1.2 (by omega)
  have he : slice m m.regs.X3 m.regs.X4 = xs.toArray := by
    unfold slice
    rw [hr.x3, hr.x4, ← hl, NativeRustcVm.ewsOf_of_ewsAt hx]
  simpa only [hw, he] using hq.1

omit [Host] in
theorem outputApart (h : Pre m0) {q : BitVec 64}
    (hq : InRange m0.regs.X0.toBitVec 72 q) : ¬ InRange (fb m0) 400 q :=
  fun hs ↦ NativeRustcVm.Apart.not_inRange h.output.2 h.output.1.2 (Bus.stack_noWrap h.stack)
    hq (Bus.frame_inRange h.stack.2.1 frame_le hs)

/-- The state and memory fingerprints go directly to their respective output slots. -/
theorem dotOut (h : Pre m0) (hd : DotSpec) {st : MachineState} {next : Int64}
    {R : MachineState → Prop} {o n i : Nat} {xs : List EW}
    (hf : Frame m0 st.data) (hr : DotArgs m0 o n st.data) (hn : n ≤ 6) (hn0 : 0 < n) (ho : o + 24 * n ≤ 400)
    (hx : EWsAt st.data.dmem (loc m0 o) xs) (hl : xs.length = n)
    (h0 : st.data.regs.X0.toBitVec = out m0 i) (hi : i + 24 ≤ 72)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Dot.entryLabel ∧ retOf st.data = next)
    (cont : ∀ m', Frame m0 m' → EWAt m'.dmem (out m0 i) (dot (wt m0 n) xs.toArray) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Changes st.data m' dotStack (out m0 i) 24 → Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hon := h.output.1.2
  have ha := h.output.2
  have e : (out m0 i).toNat = m0.regs.X0.toBitVec.toNat + i :=
    NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hon; omega)
  have hs : Readable m0 (out m0 i) 24 ∧ OffStack m0 (out m0 i) 24 N := by
    refine ⟨⟨fun j hj ↦ ?_, ?_⟩, ?_⟩
    · rw [NativeRustcVm.addr_add_add]; exact h.output.1.1 _ (by omega)
    · unfold NoWrap at hon ⊢; rw [e]; omega
    · unfold OffStack Apart at ha ⊢; rw [e]; omega
  have hpre := dotPre h hf hr hn hn0 ho (by rw [h0]; exact
    ⟨Bus.Fr.readable hf hs.1, Bus.Fr.offStack hf h.stack hs.2 (Nat.le_refl _)⟩)
  refine Fr.leafAt hf h.stack.2.1 (Nat.le_refl _) hcallee slots_le
    (fun _ hq ↦ outputApart h hq) hd hpc hpre (fun m' hq ↦ ?_) fun m' hf' hq cs ↦ ?_
  · refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq ↦ ?_, hq.2.2⟩
    rw [h0] at hq
    rcases hq with hq | hq
    · right
      obtain ⟨j, hj, rfl⟩ := NativeRustcVm.InRange.exists hq
      rw [NativeRustcVm.addr_add_add]
      exact NativeRustcVm.inRange_add (by omega) (by native_decide)
    · exact .inl hq
  · have ans := dotPost h hf hr hn hx hl hq
    rw [h0] at ans
    exact cont m' hf' ans cs (by have he := hq.2.1; rwa [h0] at he)

/-- The bytecode fingerprint first goes to a local slot, before xor with the share. -/
theorem dotLocal (h : Pre m0) (hd : DotSpec) {st : MachineState} {next : Int64}
    {R : MachineState → Prop} {xs : List EW}
    (hf : Frame m0 st.data) (hr : DotArgs m0 248 3 st.data)
    (hx : EWsAt st.data.dmem (loc m0 248) xs) (hl : xs.length = 3)
    (h0 : st.data.regs.X0.toBitVec = loc m0 224)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Dot.entryLabel ∧ retOf st.data = next)
    (cont : ∀ m', Frame m0 m' → EWAt m'.dmem (loc m0 224) (dot (wt m0 3) xs.toArray) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Changes st.data m' dotStack (loc m0 224) 24 → Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hpre := dotPre h hf hr (by native_decide) (by native_decide) (by native_decide) (by
    rw [h0]
    exact Bus.local_ok h.stack (Nat.le_refl _) (by decide : 224 + 24 ≤ 400) hf.kept hf.sp)
  refine Fr.leafIn hf h.stack.2.1 (Nat.le_refl _) (lo := 224) (n := 24) (by native_decide)
    hcallee (by native_decide) (fun _ hq ↦ outputApart h hq) hd hpc hpre (fun m' hq ↦ ?_)
    fun m' hf' hq cs ↦ ?_
  · refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq ↦ ?_, hq.2.2⟩
    rw [h0] at hq; exact hq.elim (.inr ∘ .inl) .inl
  · have ans := dotPost h hf hr (by native_decide) hx hl hq
    rw [h0] at ans
    exact cont m' hf' ans cs (by have he := hq.2.1; rwa [h0] at he)

omit [Host] in
/-- A dot's scratch stack is below the frame and apart from the output. -/
theorem keepDot {m m' : MachineData} {o : Nat} {x : EW} {a : BitVec 64}
    (h : Pre m0) (hf : Frame m0 m) (hs : Changes m m' dotStack a 24)
    (hx : EWAt m.dmem (out m0 o) x) (ho : o + 24 ≤ 72)
    (ha : ∀ i < 24, ¬ InRange a 24 (out m0 o + BitVec.ofNat 64 i)) : EWAt m'.dmem (out m0 o) x := by
  have hn := h.stack.2.1
  refine NativeRustcVm.BytesAt.of_sameOutside hx hs fun i hi hq ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  rcases hq with hq | hq
  · exact ha i hi hq
  · rw [stackBelow_eq hf.sp hn] at hq
    obtain ⟨j, hj, hq⟩ := NativeRustcVm.InRange.exists hq
    have hin : InRange (stackBelow m0 N) N (out m0 o + BitVec.ofNat 64 i) := by
      rw [hq]; exact NativeRustcVm.inRange_add (by unfold N fingerprintsStack; omega)
        (by have := m0.regs.SP.toNat_lt; omega)
    rw [NativeRustcVm.addr_add_add] at hin
    exact Bus.not_inRange_of_apart h.output.2 h.output.1.2 (Bus.stack_noWrap h.stack) (by omega) hin

end
end NativeRustcVmArm.Bus.Fingerprints
