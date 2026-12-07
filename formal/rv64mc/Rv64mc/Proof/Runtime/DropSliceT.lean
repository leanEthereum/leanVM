/-
  Rv64mc.Proof.Runtime.DropSliceT

  For the proofs of the drop glue of `Vec<Vec<Form>>` and of `Vec<BusBlock>`: the prologue's bound on the elements'
  end (`shl_add_shl`).

  ## Main results

  * `shl_add_shl`
-/

import Rv64mc.Tactic.SymT
import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Proof.Runtime.Alloc

namespace Rv64mc.Proof.Runtime.DropSliceT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-- The prologue's bound: the elements' end as the code computes it, `x << a + x << b`. -/
theorem shl_add_shl {x : Word} {a b : Nat} (h : (2 ^ a + 2 ^ b) * x.toNat < 2 ^ 64) :
    (x <<< a + x <<< b).toNat = (2 ^ a + 2 ^ b) * x.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (a := x.toNat * 2 ^ a) (by rw [Nat.add_mul] at h; rw [Nat.mul_comm]; omega),
    Nat.mod_eq_of_lt (a := x.toNat * 2 ^ b) (by rw [Nat.add_mul] at h; rw [Nat.mul_comm]; omega), Nat.add_mul,
    Nat.mul_comm x.toNat, Nat.mul_comm x.toNat]
  exact Nat.mod_eq_of_lt (by rw [Nat.add_mul] at h; exact h)

end Rv64mc.Proof.Runtime.DropSliceT
