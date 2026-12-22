module

public import NativeRustcVmX64.Ring.Psi.Frame
public import NativeRustcVm.Arrays.ReadLemmas

namespace NativeRustcVmX64.Ring.Target

open NativeRustcX64 NativeVm.Model NativeRustcVm.Ring
open NativeRustcVm.Transcript (off)

@[expose] public section

abbrev F : Nat := 1712
abbrev L : Nat := 1664
abbrev N : Nat := ringTargetStack
abbrev fb (m : MachineData) := stackBelow m F
abbrev loc (m : MachineData) (o : Nat) := off (fb m) o
abbrev outA (m : MachineData) := reg m .rdi
abbrev sA (m : MachineData) := reg m .rsi
abbrev fA (m : MachineData) := reg m .rdx
abbrev gA (m : MachineData) := reg m .rcx
abbrev ss (m : MachineData) := arr m (sA m) coeffCount
abbrev fs (m : MachineData) := arr m (fA m) ringWidth
abbrev gs (m : MachineData) := arr m (gA m) ringWidth

def images (m : MachineData) := (ss m).map (ringPsi · (gs m))

def img (m : MachineData) (i : Nat) := ringPsi (NativeRustcVm.ewOf m.dmem (off (sA m) (24 * i))) (gs m)

/-- The order of the four calls in each turn of `ring_target`. -/
inductive Op where | rotate | evaluate | power | multiply
  deriving DecidableEq

def op (j : Nat) : Op := match j % 4 with
  | 0 => .rotate
  | 1 => .evaluate
  | 2 => .power
  | _ => .multiply

abbrev turn (j : Nat) := j / 4
abbrev p (j : Nat) := 7 - turn j
abbrev point (j : Nat) := zz (turn j + 1)
abbrev evaluated (m : MachineData) (j : Nat) := polyEval (images m) (point j)
abbrev powered (m : MachineData) (j : Nat) := EW.sqIter (8 * p j) (evaluated m j)

def result (m : MachineData) (j : Nat) : EW := match op j with
  | .rotate => point j
  | .evaluate => evaluated m j
  | .power => powered m j
  | .multiply => (fs m).getD (p j) 0 * powered m j

abbrev mulIndex (turn : Nat) := 4 * turn + 3

end

public section

theorem images_size (m : MachineData) : (images m).size = 64 := by
  simp [images, arr, NativeRustcVm.length_ewsOf, NativeRustcVm.Ring.coeffCount]

theorem img_read (m : MachineData) (i : Nat) (hi : i < 64) : (images m)[i]'(by rw [images_size]; exact hi) = img m i := by
  simp only [images, Array.getElem_map, arr, List.getElem_toArray, NativeRustcVm.getElem_ewsOf, img]

theorem coeff_read (m : MachineData) (j : Nat) (hj : j < 8) :
    (fs m).getD j 0 = NativeRustcVm.ewOf m.dmem (off (fA m) (24 * j)) := by
  unfold fs arr
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_eq_getElem (by rw [NativeRustcVm.length_ewsOf]; exact hj), NativeRustcVm.getElem_ewsOf]
  rfl

theorem sum_eq (m : MachineData) :
    result m 3 + result m 7 + result m 11 + result m 15 + result m 19 + result m 23 + result m 27 + result m 31 =
      ringTarget (ss m) (fs m) (gs m) := by
  rw [ringTarget_eq]
  dsimp only
  rw [EW.zero_add']
  rfl

end
end NativeRustcVmX64.Ring.Target
