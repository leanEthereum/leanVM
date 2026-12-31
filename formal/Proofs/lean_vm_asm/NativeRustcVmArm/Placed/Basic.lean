module

public import Bridge.Elf.Arm.Basic
public import Bridge.Elf.ElfWitness

/-!
# Placement from distinct labels

A program whose labels are pairwise distinct (`(progLabels P).Nodup`, one kernel check over the
program, `NativeRustcVmArm.Placement.labels_nodup`) has each label at its only `.label` directive
(`NativeRustc.ElfWitness.findIdx?_label_of_nodup`), so a function's code at a known index is
`Placed` (`placed_of_nodup`) with no per-label check.
-/

namespace NativeRustcVmArm.Placement

open NativeRustcArm NativeRustc.ElfWitness

public section

/-- **A function placed** in a program with distinct labels: its code at index `k`. -/
theorem placed_of_nodup [Host] {P : List Directive} (hP : Host.prog = P)
    (hn : (progLabels P).Nodup) {F : List Directive} {k : Nat} (hF : F.IsInfixAt P k) :
    Placed F k := by
  refine ⟨hP ▸ hF, fun j h ↦ ?_⟩
  have hj := List.isInfixAt_iff_getElem?.mp hF j h
  generalize F[j] = d at hj ⊢
  cases d with
  | label l =>
    show Host.prog.findIdx? (· = .label l) = some (k + j)
    obtain ⟨hil, hPi⟩ := List.getElem?_eq_some_iff.mp hj
    rw [hP]
    exact findIdx?_label_of_nodup P hn hil hPi
  | _ => trivial

end

end NativeRustcVmArm.Placement
