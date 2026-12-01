module

public import X86.Pilot.WhirCommitPDMTDefs
public import X86.Pilot.FromElemB32
public meta import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Sym

/-!
# `commit_words`: a turn's `from_elem`

`tA`: from the loop's head with `n ≤ log_domain` levels, `y538`'s leaf 1 (the last level has two nodes or more; the
exit refuted) zeroes the element at `G + 336` and calls `from_elem(&mut G[112], &G[336], len / 2)`
(`FromElemB32`), to `F549`: the parents' fresh block of `2^(log_domain - n)` slots at `G + 112`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words_41efdcb8
open X86.Pilot.RustAllocKit (WR)

@[expose] public section

/-- `vec::from_elem::<[u8; 32]>`. -/
def fbL : Label := X86.Code.F.Vec_from_elem_global_e0acb8c1.sym

theorem pow_pred {ld n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ ld) : 2 ^ (ld - (n - 1)) = 2 * 2 ^ (ld - n) := by
  rw [show ld - (n - 1) = ld - n + 1 by omega, Nat.pow_succ, Nat.mul_comm]

section
variable [AllocModel]

/-- `from_elem`'s postcondition with its block ending below `2^64`. -/
def FEPostT (m m' : MachineData) : Prop :=
  FromElemB32.Post m m' ∧ (FromElemB32.nOf m ≠ 0 → (FromElemB32.blk m m').toNat + 32 * FromElemB32.nOf m < 2 ^ 64)

end

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.WhirCommit
