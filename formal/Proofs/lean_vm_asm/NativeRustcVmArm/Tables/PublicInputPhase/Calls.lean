module

public import Bridge.NativeRustcVmArm.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PushClaim.Names
public import NativeRustcVmArm.Tables.PublicInputPhase.Facts
public import NativeRustcVmArm.Tables.Common
public import NativeRustcVm.Transcript.Bytes

/-! The cubic point representation and the two call ABIs. -/

namespace NativeRustcVmArm.Tables.PublicInputPhase
set_option linter.concreteInstances false

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVm.Layout (claimsBytes ClaimsWAt claimCap pointCap)
open LeanVM.Protocol.Verifier (memory0 memory1 memory2)

@[expose] public section

abbrev vcOf (L : LayoutW) : Nat := (L.placement memory0).variableCount

def pt (ch : EW) (n : Nat) : Array EW := #[ch] ++ Array.replicate (n - 1) 0

def ptTail : List (Nat × UInt64) := (List.range 90).map fun j ↦ (56 + 8 * j, 0)

def ptWords (ch : EW) : List (Nat × UInt64) :=
  (32, ch.c0) :: (40, ch.c1) :: (48, ch.c2) :: ptTail

def limbValue (pub : Vector UInt64 4) (ch : EW) (i : Nat) : EW :=
  multilinearEval #[EW.ofK pub[i]!, EW.ofK pub[2 + i]!] #[ch]

def claims (L : LayoutW) (pub : Vector UInt64 4) (ch : EW) : Array ColumnClaimW :=
  #[⟨memory0, pt ch (vcOf L), limbValue pub ch 0⟩,
    ⟨memory1, pt ch (vcOf L), limbValue pub ch 1⟩, ⟨memory2, pt ch (vcOf L), 0⟩]

end

public section

theorem run_eq (L : LayoutW) (pub : Vector UInt64 4) (s : TState) :
    (publicInputPhase L pub).run s = some (claims L pub s.sponge.squeeze.1,
      { s with sponge := s.sponge.squeeze.2 }) := by
  simp [publicInputPhase, sampleChallenge, pt, claims, limbValue]

theorem size_pt (ch : EW) (n : Nat) : (pt ch n).size = max n 1 := by
  simp [pt]; omega

theorem ptWords_off (ch : EW) : ∀ p ∈ ptWords ch, ∃ j < 93, p.1 = 32 + 8 * j := by
  intro p hp
  simp only [ptWords, ptTail, List.mem_cons, List.mem_map, List.mem_range] at hp
  rcases hp with rfl | rfl | rfl | ⟨j, hj, rfl⟩
  · exact ⟨0, by native_decide, rfl⟩
  · exact ⟨1, by native_decide, rfl⟩
  · exact ⟨2, by native_decide, rfl⟩
  · exact ⟨j + 3, by omega, by simp only; omega⟩

/-- The frame holds the challenge followed by the necessary zero coordinates. -/
theorem ewsAt_pt {d : DataMem} {b : BitVec 64} {ch : EW} (h : Bus.FrameWords d b (ptWords ch))
    {n : Nat} (hn : n ≤ 31) : NativeRustcVm.EWsAt d (b + 32#64) (pt ch n).toList := by
  refine Bus.ewsAt_of_words _ fun i hi ↦ ?_
  rw [Array.length_toList, size_pt] at hi
  have hw (j : Nat) (hj : j < 90) : NativeRustcVm.WordAt d (b + BitVec.ofNat 64 (56 + 8 * j)) 0 :=
    h (56 + 8 * j, 0) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
  change _ ∧ _ ∧ _
  cases i with
  | zero =>
    have he : (pt ch n).toList[0] = ch := by simp [pt]
    rw [he]
    change NativeRustcVm.WordAt d (b + BitVec.ofNat 64 32 + BitVec.ofNat 64 0) ch.c0 ∧
      NativeRustcVm.WordAt d (b + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) ch.c1 ∧
      NativeRustcVm.WordAt d (b + BitVec.ofNat 64 32 + BitVec.ofNat 64 16) ch.c2
    rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
    exact ⟨h (32, ch.c0) (List.mem_cons_self ..), h (40, ch.c1) (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      h (48, ch.c2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
  | succ i =>
    have he : (pt ch n).toList[i + 1] = 0 := by simp [pt]
    rw [he]
    have word (o j : Nat) (hj : j < 90) (e : 32 + o = 56 + 8 * j) :
        NativeRustcVm.WordAt d (b + 32#64 + BitVec.ofNat 64 o) 0 := by
      rw [NativeRustcVm.addr_add_add, e]
      exact hw j hj
    exact ⟨word _ (3 * i) (by omega) (by omega), word _ (3 * i + 1) (by omega) (by omega),
      word _ (3 * i + 2) (by omega) (by omega)⟩

theorem le_squeeze : 896 + squeezeStack ≤ publicInputPhaseStack := by native_decide
theorem le_mle : 896 + mleStack ≤ publicInputPhaseStack := by native_decide
theorem le_push : 896 + pushClaimStack ≤ publicInputPhaseStack := by native_decide
theorem le_place : 896 + layoutWPlacementStack ≤ publicInputPhaseStack := by native_decide
theorem le_N : 896 ≤ publicInputPhaseStack := by native_decide

/-- Two disjoint subranges of the frame have disjoint addresses. -/
theorem local_apart {m : MachineData} (h : 896 ≤ m.regs.SP.toNat) {o n p l : Nat}
    (ho : o + n ≤ 896) (hp : p + l ≤ 896) (hd : o + n ≤ p ∨ p + l ≤ o) :
    Apart (base m 896 + BitVec.ofNat 64 o) n (base m 896 + BitVec.ofNat 64 p) l := by
  have hb := base_toNat (m0 := m) (F := 896) h
  have hl := m.regs.SP.toNat_lt
  unfold Apart
  rw [NativeRustcVm.toNat_add_ofNat (by omega), NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

section
variable [Host]

/-- Interpolate the two digest limbs at the challenge, leaving the result at frame offset 776. -/
theorem mle_call
    (hmle : Spec (Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    {m1 : MachineData} (hS : StackOk m1 publicInputPhaseStack) {st : MachineState}
    {next : Int64} {R : MachineState → Prop}
    (hfr : Fr m1 896 publicInputPhaseStack slots keep (fun _ ↦ False) st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel ∧ retOf st.data = next)
    (h0 : st.data.regs.X0.toBitVec = base m1 896 + 776#64) (h1 : st.data.regs.X1.toNat = 2)
    (h2 : st.data.regs.X2.toBitVec = base m1 896 + 800#64) (h3 : st.data.regs.X3.toNat = 2)
    (h4 : st.data.regs.X4.toBitVec = base m1 896 + 8#64) (h5 : st.data.regs.X5.toNat = 1) {x y ch : EW}
    (hxy : NativeRustcVm.EWsAt st.data.dmem (base m1 896 + 800#64) [x, y])
    (hch : NativeRustcVm.EWAt st.data.dmem (base m1 896 + 8#64) ch)
    (cont : ∀ m2, Fr m1 896 publicInputPhaseStack slots keep (fun _ ↦ False) m2 →
      NativeRustcVm.EWAt m2.dmem (base m1 896 + 776#64) (multilinearEval #[x, y] #[ch]) →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m2.dmem
        (fun q ↦ InRange (stackBelow st.data mleStack) mleStack q ∨ InRange (base m1 896 + 776#64) 24 q) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hl0 := Bus.local_ok (o := 776) (n := 24) hS le_mle (by native_decide) hfr.kept hfr.sp
  have hl2 := Bus.local_ok (o := 800) (n := 48) hS le_mle (by native_decide) hfr.kept hfr.sp
  have hl4 := Bus.local_ok (o := 8) (n := 24) hS le_mle (by native_decide) hfr.kept hfr.sp
  have hN : 896 ≤ m1.regs.SP.toNat := le_trans le_N hS.2.1
  have hpre : MleOfMultilinearEvalPre st.data := by
    refine ⟨hfr.stackOk hS rfl le_mle, UInt64.toNat_inj.mp (h1.trans h3.symm), by rw [h5]; native_decide,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold SliceOk; rw [h2, h3]; exact hl2
    · unfold SliceOk; rw [h4, h5]; exact hl4
    · rw [h0]; exact hl0.1
    · rw [h0]; exact hl0.2
    · rw [h0, h2, h3]; exact local_apart hN (by native_decide) (by native_decide) (.inl (by native_decide))
    · rw [h0, h4, h5]; exact local_apart hN (by native_decide) (by native_decide) (.inr (by native_decide))
  refine Bus.Gkr.Fr.callLocal (o := 776) (n := 24) hfr hS.2.1 le_mle keep_callee
    (by native_decide) (by native_decide) (fun _ h ↦ h.elim) (fun _ h ↦ .inr h) hmle hpc hpre ?_
    fun m2 hfr2 hq hcs hs ↦ ?_
  · intro m' hq
    have hs := hq.2.1
    rw [h0] at hs
    exact ⟨NativeRustcVm.SameOutside.mono hs (fun _ h ↦ h.elim .inr .inl), hq.2.2⟩
  · refine cont m2 hfr2 ?_ hcs hs
    have hout := hq.1
    have ech : NativeRustcVm.EWsAt st.data.dmem (base m1 896 + 8#64) [ch] := by
      rw [NativeRustcVm.ewsAt_iff]
      intro i hi
      have : i = 0 := by simp at hi; omega
      subst i
      simpa only [List.getElem_cons_zero, Nat.mul_zero, NativeRustcVm.addr_add_zero] using hch
    unfold slice at hout
    have exy : NativeRustcVm.ewsOf st.data.dmem (base m1 896 + 800#64) 2 = [x, y] :=
      NativeRustcVm.ewsOf_of_ewsAt hxy
    have ec : NativeRustcVm.ewsOf st.data.dmem (base m1 896 + 8#64) 1 = [ch] :=
      NativeRustcVm.ewsOf_of_ewsAt ech
    rw [h0, h2, h3, h4, h5, exy, ec] at hout
    exact hout

/-- Append a claim at the assembled point, returning the callee's capacity decision. -/
theorem push_call
    (hpush : ∀ cs, Spec (Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel) (PushClaimPre cs) (PushClaimPost cs))
    {m1 : MachineData} (hS : StackOk m1 publicInputPhaseStack) {cA vA : BitVec 64}
    (hcR : Readable m1 cA claimsBytes) (hcO : OffStack m1 cA claimsBytes publicInputPhaseStack)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hfr : Fr m1 896 publicInputPhaseStack slots keep (fun _ ↦ False) st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel ∧ retOf st.data = next)
    (h0 : st.data.regs.X0.toBitVec = cA) {col : Nat} (h1 : st.data.regs.X1.toNat = col)
    (h2 : st.data.regs.X2.toBitVec = base m1 896 + 32#64) {L : LayoutW}
    (h3 : st.data.regs.X3.toNat = max (vcOf L) 1) (hn : vcOf L ≤ 31)
    (h4 : st.data.regs.X4.toBitVec = vA) (hvR : Readable st.data vA 24)
    (hvS : OffStack st.data vA 24 pushClaimStack) (hvA : Apart cA claimsBytes vA 24)
    {cs : Array ColumnClaimW} {v ch : EW} (hcs : ClaimsWAt st.data.dmem cA cs)
    (hv : NativeRustcVm.EWAt st.data.dmem vA v) (hpt : Bus.FrameWords st.data.dmem (base m1 896) (ptWords ch))
    (cont : ∀ m2, Fr m1 896 publicInputPhaseStack slots keep (fun q ↦ InRange cA claimsBytes q) m2 →
      (if cs.size < claimCap then m2.regs.X0 = 1 ∧ ClaimsWAt m2.dmem cA (cs.push ⟨col, pt ch (vcOf L), v⟩)
        else m2.regs.X0 = 0) →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      Bus.FrameWords m2.dmem (base m1 896) (ptWords ch) →
      SameOutside st.data.dmem m2.dmem (fun q ↦ InRange (stackBelow st.data pushClaimStack) pushClaimStack q ∨
        InRange cA claimsBytes q) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hN := hS.2.1
  have hap : Apart cA claimsBytes (base m1 896) 896 := apart_frame hN le_N hcO
  have hfrO : ∀ q, InRange cA claimsBytes q → ¬InRange (base m1 896) 896 q := fun q hq ↦
    NativeRustcVm.Apart.not_inRange hap hcR.2 (base_noWrap (le_trans le_N hN)) hq
  have hmax : max (vcOf L) 1 ≤ 31 := Nat.max_le.mpr ⟨hn, by decide⟩
  have hlp := Bus.local_ok (o := 32) (n := 24 * max (vcOf L) 1) hS le_push (by omega) hfr.kept hfr.sp
  have hpre : PushClaimPre cs st.data := by
    refine ⟨hfr.stackOk hS rfl le_push, by rw [h0]; exact hcs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0]; exact Bus.Fr.readable hfr hcR
    · rw [h0]; exact Bus.Fr.offStack hfr hS hcO le_push
    · unfold SliceOk; rw [h2, h3]; exact hlp
    · rw [h0, h2, h3]
      have hb := base_toNat (m0 := m1) (F := 896) (le_trans le_N hN)
      have hl := m1.regs.SP.toNat_lt
      have hb32 : (base m1 896 + 32#64).toNat = (base m1 896).toNat + 32 :=
        NativeRustcVm.toNat_add_ofNat (by omega)
      exact NativeRustcVm.Apart.mono hap (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
    · rw [h4]; exact hvR
    · rw [h4]; exact hvS
    · rw [h0, h4]; exact hvA
  have hs (m' : MachineData) (hq : PushClaimPost cs st.data m') :
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data pushClaimStack) pushClaimStack q ∨
        InRange cA claimsBytes q) :=
    NativeRustcVm.SameOutside.mono hq.2.1 fun _ h ↦ h.elim (fun h ↦ .inr (by rwa [h0] at h)) .inl
  refine Bus.Gkr.Fr.callSpec (Bus.Fr.mono hfr fun _ h ↦ h.elim) hN le_push keep_callee slots_le
    hfrO (hpush cs) hpc hpre (fun m' hq ↦ ⟨hs m' hq, hq.2.2⟩) fun m2 hf hq hcs' ↦ ?_
  refine cont m2 hf ?_ hcs' (Bus.FrameWords.call hpt hfr.sp (le_trans le_push hN) (fun p hp ↦ ?_)
    hfrO (hs m2 hq)) (hs m2 hq)
  · have hresult := hq.1
    have he := NativeRustcVm.ewsOf_of_ewsAt (ewsAt_pt hpt hn)
    rw [Array.length_toList, size_pt] at he
    have hcap : max (vcOf L) 1 ≤ pointCap := by unfold pointCap; omega
    unfold slice at hresult
    simpa only [h0, h1, h2, h3, h4, hcap, and_true, he, Array.toArray_toList,
      NativeRustcVm.ewOf_of_ewAt hv] using hresult
  · obtain ⟨j, hj, e⟩ := ptWords_off _ p hp
    omega

end
end

end NativeRustcVmArm.Tables.PublicInputPhase
