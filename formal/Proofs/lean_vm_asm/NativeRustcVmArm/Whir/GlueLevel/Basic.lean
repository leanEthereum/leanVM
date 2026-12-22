module

public import NativeRustcVmArm.Whir.GlueLevel.Exec
public import NativeRustcVmArm.Whir.State
public import NativeRustcVmArm.Whir.MathFrame
public meta import NativeRustcVmArm.Spec.Whir

set_option linter.concreteInstances false

namespace NativeRustcVmArm.Whir.GlueLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (EWAt InAny Region)
open NativeRustcVm.Transcript (off Agree)

@[expose] public section

/-- The prologue's register saves, above the two 24-byte field scratch slots. -/
def slots : List (Nat × XReg) :=
  [(48, .X30), (56, .X25), (64, .X24), (72, .X23), (80, .X22), (88, .X21),
    (96, .X20), (104, .X19)]

abbrev ptr (m : MachineData) := m.regs.X0.toBitVec
abbrev fb (m : MachineData) := m.regs.SP.toBitVec - 112#64
abbrev atFrame (m : MachineData) (o : Nat) := off (fb m) o
abbrev slotOff (s : WhirStateW) := gluedOff + 8 + gluedBytes * s.glued.size
abbrev slot (m : MachineData) (s : WhirStateW) := off (ptr m) (slotOff s)
abbrev GF (m : MachineData) := Frame m 112 glueLevelStack slots [⟨ptr m, stateBytes⟩]

/-- Position of the only slot that `glue_level` initializes. -/
def HeaderBytes (s : WhirStateW) (j : Nat) : Prop :=
  (752 ≤ j ∧ j < 760) ∨ (slotOff s ≤ j ∧ j < slotOff s + 32)

end

public section

variable {m0 m m' : MachineData}

theorem slot_end {s : WhirStateW} (h : s.glued.size < gluedCap) :
    slotOff s + gluedBytes ≤ stateBytes := by
  change s.glued.size < 5 at h
  change 760 + 2576 * s.glued.size + 2576 ≤ 13640
  omega

theorem readable_scratch (h : GF m0 m) (hs : StackOk m0 glueLevelStack)
    {o : Nat} (ho : o + 24 ≤ 112) : Readable m (atFrame m0 o) 24 := by
  obtain ⟨hm, hn, _⟩ := frame_ok hs (by decide : 112 ≤ glueLevelStack)
  exact h.readable (Readable.sub (show Readable m0 (fb m0) 112 from ⟨hm, hn⟩) ho)

theorem offStack_scratch (h : GF m0 m) (hs : StackOk m0 glueLevelStack)
    {o n N : Nat} (ho : o + n ≤ 112) (hn : 112 + N ≤ glueLevelStack) :
    OffStack m (atFrame m0 o) n N := by
  have hw := (frame_ok hs (by decide : 112 ≤ glueLevelStack)).2.1
  have hN := hs.2.1
  have hsp := toNat_sp_sub h.sp (by omega)
  have hf : (fb m0).toNat = m0.regs.SP.toNat - 112 :=
    (frame_ok hs (by decide : 112 ≤ glueLevelStack)).2.2
  have hsp' : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  unfold NoWrap at hw
  unfold OffStack Apart
  right
  rw [toNat_stackBelow (by omega), hsp, NativeRustcVm.Transcript.toNat_off (by omega), hf]
  omega

theorem frame_scratch_call (h : GF m0 m) (hs : StackOk m0 glueLevelStack)
    {o N : Nat} (ho : o + 24 ≤ 48) (hn : 112 + N ≤ glueLevelStack)
    (hc : Changes m m' N (atFrame m0 o) 24) (hS : Saved m m') : GF m0 m' :=
  h.call_out hs hn (o := o) (n := 24) (by omega) (fun q hq ↦ by
    have hcheck : ∀ q ∈ slots, (decide (48 ≤ q.1) && decide (q.1 + 8 ≤ 112)) = true :=
      List.all_eq_true.mp (by native_decide)
    have hb := hcheck q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    omega) (fun p hp ↦ hc p fun h' ↦ hp (h'.elim
      (fun ha ↦ .inl ⟨⟨atFrame m0 o, 24⟩, List.mem_singleton_self _, ha⟩) .inr)) hS

/-- Inputs of the field calls other than the two scratches are unchanged by glue. -/
theorem keep_input (h : GF m0 m) (hs : StackOk m0 glueLevelStack)
    {a : BitVec 64} (hi : WhirIn m0 a 24 glueLevelStack)
    (hw : NoWrap (ptr m0) stateBytes) (hap : Apart (ptr m0) stateBytes a 24) :
    EWAt m.dmem a (NativeRustcVm.ewOf m0.dmem a) := by
  have ha := h.get?_arg hs hi (fun r hr ↦ by
    have hr' : r = (⟨ptr m0, stateBytes⟩ : Region) := List.mem_singleton.mp hr
    subst r
    exact ⟨NativeRustcVm.Apart.symm hap, hw⟩)
  have he := NativeRustcVm.ewAt_of_mapped hi.1.1
  intro i hi'
  rw [ha i (by rwa [NativeRustcVm.length_ewBytes] at hi')]
  exact he i hi'

/-- A field call's writes are entirely in the caller's stack. -/
theorem scratch_agree (h : GF m0 m) (hs : StackOk m0 glueLevelStack)
    (hw : WhirIn m0 (ptr m0) stateBytes glueLevelStack) {o N : Nat}
    (ho : o + 24 ≤ 112) (hn : 112 + N ≤ glueLevelStack)
    (hc : Changes m m' N (atFrame m0 o) 24) :
    Agree m.dmem m'.dmem (ptr m0) stateBytes (fun _ ↦ False) := by
  intro j hj _
  have hs' : NoWrap (stackBelow m0 glueLevelStack) glueLevelStack := stack_noWrap hs
  refine hc _ fun hx ↦ not_inRange_apart hw.1.2 hs' hw.2 hj ?_
  rcases hx with hx | hx
  · exact inRange_frame_sub hs (F := 112) (by native_decide) ho hx
  · exact inRange_stack_sub hx h.sp hn hs.2.1

theorem wf_frame (h : GF m0 m) (hs : StackOk m0 glueLevelStack) :
    (Env.ofMachine m [(fb m0, 112)]).WF := by
  obtain ⟨hm, hn, _⟩ := frame_ok hs (by decide : 112 ≤ glueLevelStack)
  exact wf_one (fun i hi ↦ h.kept _ (hm i hi)) hn

variable [Labels]

theorem match_frame (h : GF m0 m) (hs : StackOk m0 glueLevelStack) :
    Match (Env.ofMachine m [(fb m0, 112)]) frameS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs (by native_decide) rfl, trivial⟩
    (by rw [h.sp]; simp [Sym.eval]) trivial trivial trivial trivial

/-- A state-writing block cannot touch the caller frame. -/
theorem state_block (h : GF m0 m) (hs : StackOk m0 glueLevelStack)
    (hw : WhirIn m0 (ptr m0) stateBytes glueLevelStack) {env : Env} {S T : SState} {W : Nat → Prop}
    (hm : Match env S m) (hm' : Match env T m') (hwf : env.WF) (hd : env.mem0 = m.dmem)
    (hk : keepsRegs S T (freeRegs slots) = true) (hf : Foot env T (ptr m0) stateBytes W) :
    GF m0 m' ∧ Agree m.dmem m'.dmem (ptr m0) stateBytes W := by
  have hwr {p} : Written env T p → InRange (ptr m0) stateBytes p :=
    written_of_foot hw.1.2 hf
  have hap := NativeRustcVm.Apart.symm (apart_frame hw.2 (f := 112) (by native_decide) hs.2.1)
  have hn := (frame_ok hs (by decide : 112 ≤ glueLevelStack)).2.1
  simp only [keepsRegs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  refine ⟨h.change (R := Written env T) (fun p hp ↦ by rw [hm'.get?_mem0 hwf hp, hd])
    (fun p hp ↦ .inl ⟨_, List.mem_singleton_self _, hwr hp⟩) (fun q hq i hi hp ↦ ?_)
    (fun r hr hns ↦ ?_) (Match.sp_eq hm hm' hk.2) (hd ▸ hm'.kept hwf),
    hd ▸ agree_of_foot hm' hwf hw.1.2 hf⟩
  · have hq' : q.1 + 8 ≤ 112 := List.all_eq_true.mp (show slots.all (fun q ↦
        decide (q.1 + 8 ≤ 112)) = true by native_decide) q hq |> of_decide_eq_true
    rw [NativeRustcVm.addr_add_add] at hp
    exact not_inRange_apart hn hw.1.2 hap (by omega) (hwr hp)
  · obtain ⟨hv, he⟩ := hk.1 r (mem_freeRegs hr hns)
    obtain ⟨v, hV⟩ := Option.isSome_iff_exists.mp hv
    exact Match.reg_eq hm hm' hV (he.trans hV)

end

end NativeRustcVmArm.Whir.GlueLevel
