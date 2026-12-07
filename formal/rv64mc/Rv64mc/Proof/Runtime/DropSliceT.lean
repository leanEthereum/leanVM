/-
  Rv64mc.Proof.Runtime.DropSliceT

  The drop glue of `Vec<Vec<Form>>` and of `Vec<BusBlock>` is total: called with a vector's elements (`a0` its
  buffer, `a1` its length), it walks them, calling `drop_glue::<Vec<Form>>` (which returns at once,
  `DropT.vecForm_total`) on each element's inner slice, and writes nothing a caller sees (`DropSpec`'s, as a
  `HoldsT`). Its precondition is that the elements are a vector's buffer (`VecReprT.BufT`, with the length for the
  capacity): none, or allocated below `NEXT` and 8-byte aligned, since it reads two words of each element. The loop
  is `Total.loop` at its head with the elements left as the measure (`LoopInv`). The two templates differ only in
  the element's size, so both proofs are one script over it (`drop_slice`).

  The executor's closer runs `omega` over the whole context, and a branch's outcome on two words is a bit-vector
  equation it splits on: each proof clears it once the step past the branch has its value as a number.

  ## Main definitions

  * `DropSliceSpecT`, `LoopInv`

  ## Main results

  * `vecVecForm_total`, `vecBusBlock_total`
  * `BufT.of_le`: a vector's buffer with its length for the capacity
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

set_option hygiene false in
/-- What is left after `rv_autoT` of either template, for elements of `n = 2 ^ a + 2 ^ b` bytes: the loop's body,
    from its head to its head or to the return, then its entry. -/
local macro "drop_slice " n:num a:num b:num : tactic => `(tactic| (
    refine Total.loop (LoopInv env $n ret top regs m) ?_ ((regs .x11).toNat - 1) _ _ ?_
    · intro k R M hI ih
      rv_introT hI
      clear hpre_6 hc
      rv_symT hp stop [20, 32] with [hL] using [hd]
      · have hl := env.layout
        have hx8 : (R .x8 + BitVec.ofNat 64 $n).toNat = (R .x8).toNat + $n :=
          toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
        have hk : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hx8]; subst h0; omega))
        clear hc
        refine ih (k - 1) _ _ (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals try simp only [Tactic.rf]
        all_goals rv_closeT
      · clear hc
        rv_symT hp with [hL] using [hd]
    · have hl := env.layout
      have hn0 : (regs .x11).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      obtain ⟨hq1, hq2, hq3⟩ := hpre_6.resolve_left hn0
      unfold Env.Live at hq2
      have hq : (regs .x10).toNat + 16 + $n * (regs .x11).toNat < 2 ^ 64 := by have := env.heapEnd.isLt; omega
      have h16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
      have h9 : (regs .x10 + 16#64 + (regs .x11 <<< $a + regs .x11 <<< $b)).toNat =
          (regs .x10).toNat + 16 + $n * (regs .x11).toNat := by
        rw [BitVec.toNat_add, h16, shl_add_shl (by omega)]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp only [Tactic.rf]
      all_goals rv_closeT))

end Rv64mc.Proof.Runtime.DropSliceT
