module

public import X86.Pilot.Amb
public import X86.Pilot.KeccakF
public import X86.Pilot.PermuteAvx2

/-!
# The ambient state's `IN_TASK` apart from the tables the grind task reads

`Amb.inTaskImg` (`IN_TASK` apart from every image item) at the round constants and the two mask tables.
-/

namespace X86.Pilot

open X86 X86.Sym X86.AllocModel X86.End
open X86.Pilot.KeccakF (rcL tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [AllocModel] in
/-- An item of the image, at least `k` bytes, is apart from what the image is apart from. -/
theorem imgApart {a : BitVec 64} {n : Nat} (h : X86.Code.image.All fun l ds _ =>
    Apart (Labels.label l).toBitVec (usizes ds) a n) (l : Label) (k : Nat)
    (hk : (match X86.Code.image.find l with | some (ds, _) => decide (k ≤ usizes ds) | none => false) = true) :
    Apart (Labels.label l).toBitVec k a n := by
  split at hk
  · rename_i ds a' hf
    have := h.find hf
    simp only [decide_eq_true_eq] at hk
    unfold Apart at this ⊢
    omega
  · cases hk

/-- **`IN_TASK` apart from the grind task's tables.** -/
theorem Amb.tabs {K : Nat} {m : MachineData} (h : Amb K m) :
    Apart (tbl rcL) 192 (inTaskAddr m) 1 ∧ Apart (tbl m0L) 32 (inTaskAddr m) 1 ∧
      Apart (tbl m1L) 32 (inTaskAddr m) 1 :=
  ⟨imgApart h.inTaskImg rcL 192 (by decide +kernel), imgApart h.inTaskImg m0L 32 (by decide +kernel),
    imgApart h.inTaskImg m1L 32 (by decide +kernel)⟩

end

end

end X86.Pilot
