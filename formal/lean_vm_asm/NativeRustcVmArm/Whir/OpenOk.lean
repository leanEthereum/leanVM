module

public import NativeRustcVmArm.Spec.Whir
public import NativeVm.Math.Roots
import NativeVm.Equiv.Transcript

/-! How the transcript's known row-width bound survives reading a commitment. -/

namespace NativeRustcVmArm.Whir

open NativeVm.Model NativeRustcVm.Transcript

public section

/-- A transcript step preserving the roots keeps the opening geometry. -/
theorem OpenOk.keep {α : Type} {a : NativeRustcVm.Region} {m : VM α}
    (h : NativeVm.Math.KeepsRoots m) {s s' : TState} {x : α} (hr : m.run s = some (x, s'))
    (ho : OpenOk a s) : OpenOk a s' :=
  ⟨by rw [h.keeps _ _ _ hr]; exact ho.1, ho.2⟩

/-- A commitment read appends only the new root, whose row width must also fit. -/
theorem readCommitment_open {a : NativeRustcVm.Region} {h wd row : Nat} {s s' : TState}
    (hw : wd ≤ maxLeafWords)
    (hr : (readCommitment h wd row).run s = some ((), s')) (ho : OpenOk a s) : OpenOk a s' := by
  rw [NativeVm.Equiv.readCommitment_run] at hr
  rcases hd : readDigest.run s with _ | ⟨d, t⟩ <;> rw [hd] at hr
  · cases hr
  cases hr
  refine ⟨fun r hmem ↦ ?_, ho.2⟩
  rcases Array.mem_push.mp hmem with he | rfl
  · rw [NativeVm.Math.KeepsRoots.readDigest.keeps _ _ _ hd] at he
    exact ho.1 r he
  · exact hw

end

end NativeRustcVmArm.Whir
