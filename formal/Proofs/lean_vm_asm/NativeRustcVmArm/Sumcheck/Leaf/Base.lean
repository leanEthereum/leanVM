module

public import NativeRustcVmArm.Sumcheck.Leaf.Exec
public import NativeRustcVmArm.Spec.Sumcheck
public import NativeRustcVmArm.Mem
public import NativeRustcVm.Keccak.Leaf
public import NativeRustcVm.Transcript.RowsLeaf
public meta import NativeRustcVmArm.Spec.Sumcheck
public meta import NativeRustcVmArm.Sumcheck.Leaf.Exec

/-! The leaf hash's frame, its 25 lanes, and the inputs that the frame cannot change. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeVm.Model LeanVM.Semantics

@[expose] public section

abbrev fb (m : MachineData) := frameBase m 352
abbrev lb (m : MachineData) := off (fb m) 56
abbrev out (m : MachineData) := m.regs.X0.toBitVec
abbrev rowsPtr (m : MachineData) := m.regs.X3.toBitVec
abbrev Stk (m : MachineData) := NativeRustcVm.InRange (stackBelow m keccak256WordsLeafStack)
  keccak256WordsLeafStack

/-- The state of the frame until the result is written. -/
structure Body (m d : MachineData) : Prop where
  frame : Frame m 352 slots d
  same : NativeRustcVm.SameOutside m.dmem d.dmem (Stk m)

/-- The 25 lane words of the Keccak state in the frame. -/
def LanesAt (d : Mem 64) (m : MachineData) (f : Nat → UInt64) : Prop :=
  ∀ i < 25, NativeRustcVm.WordAt d (off (lb m) (8 * i)) (f i)

end

public section

variable {m d d' : MachineData}

theorem stackSize : keccak256WordsLeafStack = 752 := rfl

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 352 := by native_decide

theorem slots_hi : ∀ p ∈ slots, 256 ≤ p.1 := by native_decide

theorem stk_frame (h : StackOk m keccak256WordsLeafStack) {p : BitVec 64}
    (hp : NativeRustcVm.InRange (fb m) 352 p) : Stk m p :=
  inRange_frame_stack h.2.1 (by native_decide) hp

theorem stk_lanes (h : StackOk m keccak256WordsLeafStack) {p : BitVec 64}
    (hp : NativeRustcVm.InRange (lb m) 200 p) : Stk m p :=
  stk_frame h (inRange_of_off (frame_noWrap (by have := h.2.1; rw [stackSize] at this; omega))
    (by native_decide) hp)

theorem stack_nw (h : StackOk m keccak256WordsLeafStack) :
    NativeRustcVm.NoWrap (stackBelow m keccak256WordsLeafStack) keccak256WordsLeafStack := by
  have hn := h.2.1
  have hb := m.regs.SP.toNat_lt
  unfold NativeRustcVm.NoWrap
  rw [toNat_stackBelow hn]
  omega

theorem frame_nw (h : StackOk m keccak256WordsLeafStack) : NativeRustcVm.NoWrap (fb m) 352 :=
  frame_noWrap (by have := h.2.1; rw [stackSize] at this; omega)

theorem frame_map (h : StackOk m keccak256WordsLeafStack) (hk : Kept m.dmem d.dmem) :
    Mapped d.dmem (fb m) 352 :=
  Mapped.keeps (frame_mapped h (by native_decide)) hk

theorem frame_al (h : StackOk m keccak256WordsLeafStack) : (fb m).toNat % 16 = 0 := by
  rw [frameBase_toNat h.2.1 (by native_decide)]
  have hal := h.1
  have hn := h.2.1
  rw [stackSize] at hn
  omega

theorem lanes_words {f : Nat → UInt64} (h : LanesAt d.dmem m f) :
    NativeRustcVm.WordsAt d.dmem (lb m) (Vector.ofFn fun i : Fin 25 ↦ f i).toList :=
  wordsAt_iff.mpr fun i hi ↦ by
    simp only [Vector.toList_ofFn, List.length_ofFn] at hi
    simpa only [Vector.toList_ofFn, List.getElem_ofFn] using h i hi

theorem lanes_of_words {A : KeccakState}
    (h : NativeRustcVm.WordsAt d.dmem (lb m) A.toList) : LanesAt d.dmem m (Keccak.lane A) := by
  intro i hi
  have hw := wordsAt_iff.mp h i (by simp; omega)
  convert hw using 1
  simp [Keccak.lane, Array.getD_eq_getD_getElem?, hi]

section
variable [Labels]

/-- A frame-only block keeps the saved slots and all bytes outside the stack. -/
theorem Body.frameStep (h : StackOk m keccak256WordsLeafStack) (hb : Body m d)
    {S : SState} (hwf : (frameEnv m d 352 []).WF) (hm : Match (frameEnv m d 352 []) S d')
    (hok : MidOk slots S = true) (hW : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 352) : Body m d' := by
  have hs := sameOutside_region hwf hm (r := 0) rfl fun w hw ↦
    ⟨(hW w hw).1, Nat.zero_le _, (hW w hw).2⟩
  exact ⟨hb.frame.of_block hwf hm hok slots_le, fun p hp ↦
    (hs p (fun hq ↦ hp (stk_frame h hq))).trans (hb.same p hp)⟩

end

end
end NativeRustcVmArm.Sumcheck.Leaf
