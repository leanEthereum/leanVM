module

public import NativeRustcVmArm.Bus.GkrStep.Frame

/-! Preservation of the GKR step's local arrays across blocks and calls. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVm (EWAt EWsAt)

public section

/-- The frame's bytes outside the written interval. -/
@[expose] def LocalKept (m0 m m' : MachineData) (o n : Nat) : Prop :=
  ∀ j (bs : List UInt8), j + bs.length ≤ 2096 → (j + bs.length ≤ o ∨ o + n ≤ j) →
    NativeRustcVm.BytesAt m.dmem (loc m0 j) bs → NativeRustcVm.BytesAt m'.dmem (loc m0 j) bs

variable {m0 m m' : MachineData} {o n : Nat}

theorem LocalKept.ews (h : LocalKept m0 m m' o n) {j : Nat} {xs : List EW}
    (hle : j + 24 * xs.length ≤ 2096) (hd : j + 24 * xs.length ≤ o ∨ o + n ≤ j)
    (hx : EWsAt m.dmem (loc m0 j) xs) : EWsAt m'.dmem (loc m0 j) xs := by
  exact h j _ (by rwa [NativeRustcVm.length_ewsBytes]) (by rwa [NativeRustcVm.length_ewsBytes]) hx

theorem LocalKept.ew (h : LocalKept m0 m m' o n) {j : Nat} {x : EW}
    (hle : j + 24 ≤ 2096) (hd : j + 24 ≤ o ∨ o + n ≤ j)
    (hx : EWAt m.dmem (loc m0 j) x) : EWAt m'.dmem (loc m0 j) x := by
  exact h j _ (by rwa [NativeRustcVm.length_ewBytes]) (by rwa [NativeRustcVm.length_ewBytes]) hx

theorem slice_loc {o : Nat} {xs : Array EW} (hx : EWsAt m.dmem (loc m0 o) xs.toList)
    {p n : UInt64} (hp : p.toBitVec = loc m0 o) (hn : n.toNat = xs.size) : slice m p n = xs := by
  unfold slice
  rw [hp, hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hx, Array.toArray_toList]

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW}

/-- Local arrays apart from a callee's output, optionally also apart from the transcript. -/
theorem kept_call (h : GkrStepPre a s0 g0 m0) (hf : SFr m0 m) {N o n : Nat}
    (hle : 2096 + N ≤ gkrStepStack) (hon : o + n ≤ 2096)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange (stackBelow m N) N q ∨
        InRange (loc m0 o) n q ∨ InRange m0.regs.X0.toBitVec tstateBytes q) :
    LocalKept m0 m m' o n := by
  intro j bs hj hd hb
  refine keep_frame hf.sp (hle.trans h.1.2.1) hs hj (fun i hi hq ↦ ?_) hb
  rcases hq with hq | hq
  · exact not_loc (N_ge.trans h.1.2.1) hon (by omega) (by omega) hq
  · exact outs_not_frame h _ (.inl hq) (NativeRustcVm.inRange_add (by omega) (by omega))

/-- Call a leaf writing just one local array. -/
theorem local_call (h : GkrStepPre a s0 g0 m0) {l : Label} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {N o n : Nat} (hle : 2096 + N ≤ gkrStepStack)
    (hon : o + n ≤ 2000) (hspec : Spec (Kraken.Labels.label! l) P Q)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hf : SFr m0 st.data) (hpc : st.pc = Kraken.Labels.label! l ∧ retOf st.data = next) (hP : P st.data)
    (hQ : ∀ m', Q st.data m' → Changes st.data m' N (loc m0 o) n ∧ Saved st.data m')
    (cont : ∀ m', SFr m0 m' → Q st.data m' →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      LocalKept m0 st.data m' o n →
      (∀ s, TStateAt st.data.dmem m0.regs.X0.toBitVec a s → TStateAt m'.dmem m0.regs.X0.toBitVec a s) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  refine Fr.callLocal (o := o) (n := n) (X := InRange (loc m0 o) n) hf h.1.2.1 hle keep_callee
    (slots_lo hon) (by omega) (outs_not_frame h) (fun _ ↦ .inr) hspec hpc hP
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono (hQ m' hq).1 (fun _ hq' ↦ hq'.symm), (hQ m' hq).2⟩)
    fun m' hf' hq hr hs ↦ ?_
  exact cont m' hf' hq hr (kept_call h hf hle (by omega)
    (NativeRustcVm.SameOutside.mono hs (fun _ hq' ↦ hq'.elim .inl (.inr ∘ .inl))))
    (fun _ ht ↦ keep_ts h hf hle (by omega) (hQ m' hq).2.2.2 hs ht)

/-- Run a block that writes only its certified interval in the frame. -/
theorem run_local (h : GkrStepPre a s0 g0 m0) (hf : SFr m0 m)
    {D : List Directive} {j o n : Nat} {S : SState} {x : Exit} {R : MachineState → Prop}
    (hin : D.IsInfixAt Host.prog j) (hr : exec D frS = some (S, x)) (hsp : S.sp = .ptr 0 0)
    (hon : o + n ≤ 2000) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n)
    (cont : ∀ st, SFr m0 st.data → Match (envF m0 m) S st.data →
      LocalKept m0 m st.data o n →
      (∀ s, TStateAt m.dmem m0.regs.X0.toBitVec a s → TStateAt st.data.dmem m0.regs.X0.toBitVec a s) →
      PcOk (envF m0 m) x (Host.addrOf (j + D.length)) st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf j⟩ := by
  have hwf := Bus.wf_frame h.1 N_ge hf.kept
  have hm := Bus.match_frame h.1 N_ge rfl hf.sp
  refine exec_then hin hr hwf hm fun st hm' hpc ↦ ?_
  have hs : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 2096 := fun w hmem ↦
    ⟨(hw w hmem).1, by have := (hw w hmem).2.2; omega⟩
  refine cont st (Bus.Fr.block hf h.1.2.1 N_ge hm' hwf hsp (fun w hmem ↦ ?_)
      (fun _ hmem ↦ absurd hmem List.not_mem_nil) slots_le) hm' ?_ ?_ hpc
  · exact ⟨(hs w hmem).1, (hs w hmem).2,
      fun p hp ↦ .inl (by have := (hw w hmem).2.2; have := (slots_ge p hp).1; omega)⟩
  · intro l bs hl hd hb
    refine keep_block hm' hwf (sizes := [2096]) rfl (r := 0) rfl hl (fun w hmem ↦ .inl ?_)
      (Nat.le_refl _) hb
    obtain ⟨h0, hlo, hhi⟩ := hw w hmem
    exact ⟨h0, hd.elim (fun h' ↦ .inr (h'.trans hlo)) (fun h' ↦ .inl (hhi.trans h'))⟩
  · intro s ht
    exact ht.frame (hm'.kept hwf) (fun q hq ↦ frame_not_tstate (ctx h)
      (Written.inRange (r := 0) rfl (Bus.frame_mapped h.1 N_ge).2 hs hq)) (hm'.sameOutside hwf)

end
end NativeRustcVmArm.Bus.GkrStep
