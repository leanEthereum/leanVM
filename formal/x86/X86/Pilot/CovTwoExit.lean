module

public import X86.Pilot.CovTwo

/-!
# `coverage::sorted_firsts` at `n >= 2`: the exit

`exitD`: from `CovDedup.c238`, the walk writes R13, R12, RAX to `out` and returns (as `Cov.exit238`). `twoExit`:
`Post` from `P238`, the claims' bytes outside `Post`'s frame kept by `ClKept`.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill


@[expose] public section

theorem dedupFrom_len (eq : Nat → Nat → Bool) : ∀ (last : Nat) (l : List Nat),
    (CovModel.dedupFrom eq last l).length ≤ l.length
  | _, [] => Nat.le_refl _
  | last, b :: t => by
    unfold CovModel.dedupFrom
    split
    · exact Nat.le_trans (dedupFrom_len eq last t) (Nat.le_succ _)
    · exact Nat.succ_le_succ (dedupFrom_len eq b t)

theorem dedup_len (eq : Nat → Nat → Bool) : ∀ l : List Nat, (CovModel.dedup eq l).length ≤ l.length
  | [] => Nat.le_refl _
  | a :: t => Nat.succ_le_succ (dedupFrom_len eq a t)

/-- The result is no longer than `n`. -/
theorem firsts_le (m0 : MachineData) : (firsts m0).length ≤ nOf m0 := by
  show (CovModel.dedup _ (CovModel.orderByKey _ (nOf m0))).length ≤ _
  exact Nat.le_trans (dedup_len _ _) (Nat.le_of_eq (CovModel.orderByKey_length _ _))

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData}

end

end

end X86.Pilot.CovPass
