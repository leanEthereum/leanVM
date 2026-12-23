module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Exec
public import NativeRustcVmArm.Spec.Sumcheck
public import NativeRustcVmArm.Transcript.Callee
public import NativeRustcVm.MemLemmas
public meta import NativeRustcVmArm.Spec.Sumcheck
public meta import NativeRustcVmArm.Sumcheck.QueryOpenings.Exec

/-! The frame and memory footprint of `TState::query_openings` on AArch64. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region)

@[expose] public section

abbrev fb (m0 : MachineData) : BitVec 64 := frameBase m0 frameBytes

abbrev transcript (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec

abbrev result (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec

abbrev merkle (m0 : MachineData) : BitVec 64 := m0.regs.X5.toBitVec

/-- The addresses that may change before `query_openings` returns. -/
abbrev Out (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (result m0) rowsBytes p ∨ InRange (transcript m0) tstateBytes p ∨
    InRange (merkle m0) merkleBytes p ∨ InRange (stackBelow m0 queryOpeningsStack) queryOpeningsStack p

/-- The addresses that may change before the final return is written. -/
abbrev Work (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (transcript m0) tstateBytes p ∨ InRange (merkle m0) merkleBytes p ∨
    InRange (stackBelow m0 queryOpeningsStack) queryOpeningsStack p

structure BodyAt (m0 d : MachineData) : Prop where
  frame : Frame m0 frameBytes slots d
  same : SameOutside m0.dmem d.dmem (Work m0)

/-- The end of `query_openings`, at the entry's return address. -/
abbrev Fin [Host] (a : Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ QueryOpeningsPost a s Q m0 st.data

/-- The successful back read consumes one token for the whole grid of rows. -/
def rowsOf (root : RootW) (positions : List UInt64) (bytes : List UInt8) : RowsW :=
  ⟨bytes, positions.toArray, root.row, root.width - root.row⟩

/-- Nodes written by the leaf loop, in the order of the row descriptors' positions. -/
def leavesOf (rows : RowsW) : List NodeW :=
  rows.positions.toList.zipIdx.map fun (key, k) ↦ ⟨key, hashWords (rows.leafAt k)⟩

end

public section

@[simp] theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ frameBytes := by native_decide

theorem frame_le : frameBytes ≤ queryOpeningsStack := by native_decide

theorem leaf_stack_le : keccak256WordsLeafStack ≤ queryOpeningsStack - frameBytes := by native_decide

theorem climb_stack_le : climbLevelStack ≤ queryOpeningsStack - frameBytes := by native_decide

variable [Labels] {a : Region} {s : TState} {Q : Array UInt64} {m0 d : MachineData}

theorem pre_tstate (h : QueryOpeningsPre a s Q m0) : TStateAt m0.dmem (transcript m0) a s := h.2.2.1

theorem pre_state_ok (h : QueryOpeningsPre a s Q m0) :
    TStateOk m0 (transcript m0) a queryOpeningsStack := h.2.2.2.1

theorem pre_merkle (h : QueryOpeningsPre a s Q m0) :
    OutOk m0 (transcript m0) a (merkle m0) merkleBytes queryOpeningsStack := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩ := h
  exact hm

theorem pre_result (h : QueryOpeningsPre a s Q m0) :
    OutOk m0 (transcript m0) a (result m0) rowsBytes queryOpeningsStack := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ho, _, _⟩ := h
  exact ho

theorem frame_mapped_at (h : QueryOpeningsPre a s Q m0) (hd : BodyAt m0 d) :
    Mapped d.dmem (fb m0) frameBytes := Mapped.keeps (frame_mapped h.1 frame_le) hd.frame.kept

theorem frame_no_wrap (h : QueryOpeningsPre a s Q m0) : NoWrap (fb m0) frameBytes :=
  frame_noWrap (frame_le.trans h.1.2.1)

theorem frame_work (h : QueryOpeningsPre a s Q m0) {p : BitVec 64}
    (hp : InRange (fb m0) frameBytes p) : Work m0 p :=
  Or.inr (Or.inr (inRange_frame_stack h.1.2.1 frame_le hp))

omit [Labels] in
theorem Work.out {p : BitVec 64} (h : Work m0 p) : Out m0 p := Or.inr h

end

end NativeRustcVmArm.Sumcheck.QueryOpenings
