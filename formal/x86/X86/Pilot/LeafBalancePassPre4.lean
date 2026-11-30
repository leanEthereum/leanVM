module

public import X86.Pilot.LeafBalancePassPre3

/-!
# `prove_balance`: the pass's tasks' precondition, `eq`

While a round is left, `eq` is the frame's `SplitEq` (1816): its low table `eq_table` of `min(len, 10)` coordinates
(`2^loBits` values, at least one), its high table, `loBits` at 1864 (`pp_eqK`: `SplitEq::lanes`' reads mapped at every
`k`); its tables are inputs, so no byte the task writes (`pp_eqT`); a high value is in an owned block, apart from
the frame's 56 bytes (`pp_eqPre`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem eqSerial_len (r : List V) : (eqSerial r).length = 2 ^ r.length := by
  have key : ∀ (r t : List V), (r.foldl eqStep t).length = t.length * 2 ^ r.length := by
    intro r
    induction r with
    | nil => intro t; simp
    | cons x r ih =>
      intro t
      rw [List.foldl_cons, ih, show (eqStep t x).length = 2 * t.length by simp [eqStep]; omega, List.length_cons,
        Nat.pow_succ, Nat.mul_comm 2 t.length, Nat.mul_assoc, Nat.mul_comm 2]
  unfold eqSerial
  rw [key]
  simp

/-- `SplitEq`'s low table: `2^loBits` values. -/
theorem lo_len (q : List V) : (eqTable (q.take (min q.length 10))).length = 2 ^ min q.length 10 := by
  have hl : (q.take (min q.length 10)).length = min q.length 10 := by simp [List.length_take]
  unfold eqTable
  rw [dite_eq_left_of_eq_true (eq_true (show (q.take (min q.length 10)).length < 16 by rw [hl]; omega)),
    eqSerial_len, hl]

theorem and_pred (x y : BitVec 64) (hx : 1 ≤ x.toNat) :
    ((x + BitVec.ofNat 64 (2 ^ 64 - 1)) &&& y).toNat ≤ x.toNat - 1 := by
  rw [BitVec.toNat_and]
  refine Nat.le_trans Nat.and_le_left ?_
  rw [BitVec.toNat_add, lt64 (by decide)]
  have := x.isLt
  omega


end

end X86.Pilot.LeafBalanceRound
