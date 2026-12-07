/-
  Rv64mc.Proof.RingSwitch.Help

  The saved registers' stack slots, as the total proofs of `keccak_f` and `keccak_hash` carry them: their offsets
  below `top` (`slotOffs`) and values (`slotVals`), kept by a frame that misses them (`saved_frame`), and their range
  (`slot_toNat`).

  ## Main results

  * `getMem_setMem_off`, `slotOffs`, `slotVals`, `saved_frame`, `slot_toNat`
-/

import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.CoreH.Tactic

namespace Rv64mc.Proof.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- A store at another offset from the same base. -/
theorem getMem_setMem_off {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

/-- The saved registers' slots, `top - 8` (`ra`) down to `top - 104` (`s11`). -/
abbrev slotOffs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
    18446744073709551512#64]

/-- The values the slots hold: the return address and the entry's `s0` to `s11`. -/
abbrev slotVals (ret : Word) (regs : Reg → Word) : List Word :=
  [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24, regs .x25,
    regs .x26, regs .x27]

/-- **The slots kept by a frame missing them.** -/
theorem saved_frame {top : Word} {W : Word → Prop} {X M : MachineState} :
    ∀ {cs vs : List Word}, Rv64mc.Proof.Runtime.SavedT.Saved top cs vs X → FrameW W X M →
      (∀ c ∈ cs, ¬ W (top + c)) → Rv64mc.Proof.Runtime.SavedT.Saved top cs vs M
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | c :: cs, v :: vs, ⟨h, ht⟩, hf, hw => ⟨by rw [hf _ (hw c (by simp)), h],
      saved_frame ht hf fun c' hc' => hw c' (by simp [hc'])⟩

/-- The slots lie in the 104 bytes below `top`. -/
theorem slot_toNat {top c : Word} (ht : 104 ≤ top.toNat) (hc : c ∈ slotOffs) :
    top.toNat - 104 ≤ (top + c).toNat ∧ (top + c).toNat + 8 ≤ top.toNat := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rw [BitVec.toNat_add]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.toNat_ofNat] <;> omega

end Rv64mc.Proof.RingSwitch
