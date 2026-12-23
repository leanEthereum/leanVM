module

public import NativeRustcVmArm.Sumcheck.Leaf.Base

/-! Save the leaf hash's registers, then clear the 25 lanes with `memset`. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model

@[expose] public section

/-- The prologue's five arguments in callee-saved registers. -/
structure Args (m d : MachineData) : Prop where
  x20 : d.regs.X20 = m.regs.X0
  x21 : d.regs.X21 = m.regs.X1
  x22 : d.regs.X22 = m.regs.X4
  x23 : d.regs.X23 = m.regs.X3
  x29 : d.regs.X29 = m.regs.X2

end

public section

variable [Host] {c : Nat} {m : MachineData}

/-- The prologue returns from `memset` at the dimensions block, with zero lanes. -/
theorem entry (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (c + b1Offset) → Body m st.data → Args m st.data →
      LanesAt st.data.dmem m (fun _ ↦ 0) → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Labels.label entryLabel⟩ := by
  let e := frameEnv m m 352 []
  have hf : e.WF := Env.wf_of ⟨⟨frame_mapped h (by native_decide), frame_nw h⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match e entryS m := match_ofMachine
    ⟨rfl, fun _ ↦ frame_al h, trivial⟩ (frameBase_add (m := m) (F := 352)).symm
    trivial trivial trivial trivial
  have hpc : (⟨m, Labels.label entryLabel⟩ : MachineState).pc = Host.addrOf (c + b0Offset) :=
    hp.label entry_at
  refine exec_at (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hf hpc hm fun st hm' hpc' ↦ ?_
  obtain ⟨hok, hW, h0, h1, h2, h20, h21, h22, h23, h29⟩ := ok_b0
  have fr := Frame.of_prologue hf hm' hok slots_le
  have hout : st.data.regs.X0.toBitVec = lb m := by
    have he := hm'.regs .X0 _ h0
    change st.data.regs.X0.toBitVec = fb m + BitVec.ofInt 64 56 at he
    exact he
  have hz : st.data.regs.X1 = 0 := UInt64.toBitVec_inj.mp (hm'.regs .X1 _ h1)
  have hn : st.data.regs.X2.toNat = 200 := by
    rw [← UInt64.toNat_toBitVec, show st.data.regs.X2.toBitVec = BitVec.ofNat 64 200 from hm'.regs .X2 _ h2]
    rfl
  have hpre : MemsetPre st.data := by
    unfold MemsetPre
    rw [hout, hn]
    have hb : (lb m).toNat = (fb m).toNat + 56 :=
      toNat_off (by have := frame_nw h; unfold NativeRustcVm.NoWrap at this; omega)
    exact ⟨mapped_off (frame_map h fr.kept) (by native_decide), by
      have hN : (fb m).toNat + 352 ≤ 2 ^ 64 := frame_nw h
      change (lb m).toNat + 200 ≤ 2 ^ 64
      omega⟩
  have hs := sameOutside_region hf hm' (r := 0) rfl fun w hw ↦
    ⟨(hW w hw).1, Nat.zero_le _, (hW w hw).2.2⟩
  refine call_then hpc' hms hpre fun st' hpc'' hpost ↦ ?_
  obtain ⟨-, hb, hso, hsv⟩ := hpost
  have hb' : NativeRustcVm.BytesAt st'.data.dmem (lb m) (List.replicate 200 0) := by
    rw [hout, hn, hz] at hb
    exact hb
  rw [hout, hn] at hso
  have hbdy : Body m st'.data :=
    ⟨fr.call_slots hsv hso (not_slot_out (frame_nw h) (by native_decide) slots_le fun p hp ↦
      Or.inl (slots_hi p hp)), fun p hp ↦
      (hso p (fun hq ↦ hp (stk_lanes h hq))).trans (hs p (fun hq ↦ hp (stk_frame h hq)))⟩
  have args : Args m st'.data :=
    ⟨(hsv.1 .X20 rfl).trans (UInt64.toBitVec_inj.mp (hm'.regs .X20 _ h20)),
      (hsv.1 .X21 rfl).trans (UInt64.toBitVec_inj.mp (hm'.regs .X21 _ h21)),
      (hsv.1 .X22 rfl).trans (UInt64.toBitVec_inj.mp (hm'.regs .X22 _ h22)),
      (hsv.1 .X23 rfl).trans (UInt64.toBitVec_inj.mp (hm'.regs .X23 _ h23)),
      (hsv.1 .X29 rfl).trans (UInt64.toBitVec_inj.mp (hm'.regs .X29 _ h29))⟩
  refine cont st' (by rw [hpc'', Nat.add_assoc, b0_next]) hbdy args ?_
  intro j hj
  change NativeRustcVm.BytesAt st'.data.dmem (off (lb m) (8 * j)) (NativeRustcVm.wordBytes 0)
  rw [show NativeRustcVm.wordBytes 0 = List.replicate 8 0 from by native_decide]
  intro i hi
  have hi' : i < 8 := by simpa only [List.length_replicate] using hi
  rw [off_add]
  have hw := hb' (8 * j + i) (by rw [List.length_replicate]; omega)
  simpa only [List.getElem_replicate] using hw

end
end NativeRustcVmArm.Sumcheck.Leaf
