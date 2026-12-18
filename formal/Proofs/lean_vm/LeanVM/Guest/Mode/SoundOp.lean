module

public import LeanVM.Guest.Mode.Abs
import LeanVM.Parameters.Generator
import LeanVM.Parameters.Field
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import LeanVM.Guest.OffsetWord

/-!
# Words an instruction's immediates name

`immNz_ne`, `ofK_gpow_ne_zero`: the nonzero words an instruction's immediates
name.
-/

namespace LeanVM.Guest.Mode

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest
open LeanVM.Prover.Exec

@[expose] public section

theorem ofK_gpow_ne_zero (e : ℕ) : ofK (g ^ e) ≠ 0 :=
  (map_ne_zero (algebraMap K E)).mpr (pow_ne_zero _ g_ne_zero)

theorem immNz_ne {k0 k1 k2 : ℕ} (h : immNz k0 k1 k2 = true) :
    OffsetInstruction.immediateWord k0 k1 k2 ≠ 0 := by
  intro hz
  have h0 := congrArg (fun x : E ↦ x.limb 0) hz
  have h1 := congrArg (fun x : E ↦ x.limb 1) hz
  have h2 := congrArg (fun x : E ↦ x.limb 2) hz
  simp only [OffsetInstruction.immediateWord, limb_ofLimbs, limb_zero] at h0 h1 h2
  simp only [immNz, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
  · exact a ((K.ofBits_eq_zero_iff b).mp (by simpa using h0))
  · exact a ((K.ofBits_eq_zero_iff b).mp (by simpa using h1))
  · exact a ((K.ofBits_eq_zero_iff b).mp (by simpa using h2))

end

end LeanVM.Guest.Mode
