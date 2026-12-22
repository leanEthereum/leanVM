module

public import NativeRustcVmArm.Whir.FoldRow.Exec
public import NativeRustcVm.Whir.MathFold
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Frame
public meta import NativeRustcVmArm.Whir.FoldRow.Exec

namespace NativeRustcVmArm.Whir.FoldRow

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRow NativeVm.Model
open NativeRustcVm.Whir
open NativeRustcVm.Transcript (off off_off off_zero)
open NativeRustcVm (EWAt Region InAny ewOf ewsOf)

@[expose] public section

abbrev fb (m : MachineData) := stackBelow m 144
abbrev out (m : MachineData) := m.regs.X0.toBitVec
abbrev lanes (m : MachineData) := m.regs.X1.toBitVec
abbrev alphaPtr (m : MachineData) (r : Nat) := off m.regs.X3.toBitVec (24 * r)
abbrev count (m : MachineData) := m.regs.X2.toNat
abbrev rounds (m : MachineData) := m.regs.X4.toNat
abbrev alphas (m : MachineData) := slice m m.regs.X3 m.regs.X4
abbrev lanePtr (m : MachineData) (i : Nat) := off (lanes m) (24 * i)
abbrev rowAt (m : MachineData) (r : Nat) :=
  foldMem (alphas m) (count m) (fun i ↦ ewOf m.dmem (lanePtr m i)) r
abbrev size (m : MachineData) (r : Nat) := count m >>> r
abbrev outs (m : MachineData) : List Region := [⟨lanes m, lanesBytes⟩]
abbrev Fr (m : MachineData) := Frame m 144 foldRowStack slots (outs m)

/-- The state before writing the result has only modified the lanes and stack. -/
structure Round (m : MachineData) (r : Nat) (st : MachineData) : Prop where
  fr : Fr m st
  v : st.regs.X20.toBitVec = lanes m
  o : st.regs.X19.toBitVec = out m
  n : st.regs.X21.toNat = size m r
  mem : ∀ i < laneCap, ewOf st.dmem (lanePtr m i) = rowAt m r i

/-- An in-place pass writes the first `i` lanes, reading the two original lanes for its next turn. -/
structure Cursor (m : MachineData) (r i : Nat) (st : MachineData) : Prop where
  fr : Fr m st
  v : st.regs.X20.toBitVec = lanes m
  o : st.regs.X19.toBitVec = out m
  n : st.regs.X21.toNat = size m (r + 1)
  a : st.regs.X22.toBitVec = alphaPtr m r
  endA : st.regs.X23.toBitVec = alphaPtr m (rounds m)
  turn : st.regs.X24.toNat = i
  src : st.regs.X25.toBitVec = off (lanePtr m (2 * i)) 24
  dst : st.regs.X26.toBitVec = off (lanePtr m i) 16

structure Turn (m : MachineData) (r i : Nat) (st : MachineData) : Prop extends Cursor m r i st where
  mem : ∀ j < laneCap, ewOf st.dmem (lanePtr m j) =
    foldPart (ewOf m.dmem (alphaPtr m r)) i (rowAt m r) j

end

public section

variable {m st st' : MachineData}
variable {r i : Nat}

theorem stackFrame : 144 ≤ foldRowStack := by unfold foldRowStack; omega

theorem mulFrame : 144 + ewMulStack ≤ foldRowStack := le_rfl

theorem slotBound : ∀ p ∈ slots, 48 ≤ p.1 ∧ p.1 + 8 ≤ 144 := by native_decide

theorem valsIn (pre : FoldRowPre m) : WhirIn m (lanes m) lanesBytes foldRowStack := pre.2.2.1

theorem alphaIn (pre : FoldRowPre m) : WhirIn m m.regs.X3.toBitVec (24 * rounds m) foldRowStack :=
  pre.2.2.2.1

theorem sizeBound (pre : FoldRowPre m) (r : Nat) : size m r ≤ 64 :=
  (Nat.shiftRight_le _ _).trans pre.2.2.2.2.2

theorem halfSize (pre : FoldRowPre m) (r : Nat) : size m (r + 1) ≤ 32 := by
  have h : count m >>> r ≤ 64 := sizeBound pre r
  change count m >>> (r + 1) ≤ 32
  rw [shiftRight_succ']; omega

theorem alphaSize : (alphas m).size = rounds m := by simp [slice, ewsOf]

theorem alphaRead (hr : r < rounds m) : (alphas m).getD r default = ewOf m.dmem (alphaPtr m r) := by
  simp [slice, ewsOf, Array.getD, hr]

theorem rowAt_succ (pre : FoldRowPre m) (hr : r < rounds m) :
    rowAt m (r + 1) = foldPart (ewOf m.dmem (alphaPtr m r)) (size m (r + 1)) (rowAt m r) := by
  unfold rowAt
  rw [foldMem, alphaRead hr, show min (count m) 64 = count m from
    Nat.min_eq_left pre.2.2.2.2.2]

theorem rowResult (pre : FoldRowPre m) :
    foldRow (ewSlice m (lanes m) (count m)) (alphas m) =
      if size m (rounds m) = 0 then 0 else rowAt m (rounds m) 0 := by
  have hn : min (count m) 64 = count m := Nat.min_eq_left pre.2.2.2.2.2
  rw [foldRow_eq (alphas m) (count m) (fun i ↦ ewOf m.dmem (lanePtr m i)) _
    (by simp [ewSlice, ewsOf, hn]) (fun i _ ↦ by simp [ewSlice, ewsOf]), hn, alphaSize]

/-- A lane address is based at the start of the caller's full lane array. -/
theorem lane_sub (pre : FoldRowPre m) (hi : i < laneCap) :
    WhirIn m (lanePtr m i) 24 foldRowStack :=
  WhirIn.sub (o := 24 * i) (n := 24) (valsIn pre) (by simp only [lanesBytes, laneCap] at hi ⊢; omega)

theorem alpha_sub (pre : FoldRowPre m) (hr : r < rounds m) :
    WhirIn m (alphaPtr m r) 24 foldRowStack :=
  WhirIn.sub (o := 24 * r) (n := 24) (alphaIn pre) (by omega)

theorem alphaPtr_inj (pre : FoldRowPre m) {r t : Nat} (hr : r ≤ rounds m) (ht : t ≤ rounds m) :
    (alphaPtr m r == alphaPtr m t) = decide (r = t) := by
  have hn : m.regs.X3.toBitVec.toNat + 24 * rounds m ≤ 2 ^ 64 := (alphaIn pre).1.2
  have hr' : 24 * r < 2 ^ 64 := by omega
  have ht' : 24 * t < 2 ^ 64 := by omega
  suffices (alphaPtr m r = alphaPtr m t) ↔ r = t by
    by_cases h : r = t
    · simp [h]
    · simp [h, show alphaPtr m r ≠ alphaPtr m t from fun h' ↦ h (this.mp h')]
  constructor
  · intro h
    have hb : (BitVec.ofNat 64 (24 * r)) = BitVec.ofNat 64 (24 * t) :=
      (BitVec.add_right_inj m.regs.X3.toBitVec).mp h
    have h := congrArg BitVec.toNat hb
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt ht'] at h
    omega
  · rintro rfl; rfl

/-- The alpha's three input limbs are kept by every folding step. -/
theorem alphaAt (pre : FoldRowPre m) (h : Fr m st) (hr : r < rounds m) :
    EWAt st.dmem (alphaPtr m r) (ewOf m.dmem (alphaPtr m r)) := by
  have hIn := alpha_sub pre hr
  refine (NativeRustcVm.ewAt_of_mapped hIn.1.1).of_sameOutside h.same fun j hj hh ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hj
  rw [NativeRustcVm.Transcript.off_add] at hh
  have hj' : 24 * r + j < 24 * m.regs.X4.toNat := by change r < m.regs.X4.toNat at hr; omega
  rcases hh with ⟨s, hs, hp⟩ | hp
  · simp only [outs, List.mem_singleton] at hs
    subst s
    exact not_inRange_of_apart pre.2.2.2.2.1.symm (alphaIn pre).1.2 (valsIn pre).1.2 hj' hp
  · exact not_inRange_of_apart (alphaIn pre).2 (alphaIn pre).1.2 (stack_noWrap pre.1) hj' hp

end

end NativeRustcVmArm.Whir.FoldRow
