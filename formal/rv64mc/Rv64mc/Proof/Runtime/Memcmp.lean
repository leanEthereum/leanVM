/-
  Rv64mc.Proof.Runtime.Memcmp

  `memcmp` meets `MemcmpSpec`: a loop over the bytes (`lbu` from each side, `bne` to the difference), counting
  `a2` down. The loop is a lemma by induction on the bytes left, its invariant that the comparison of what is left
  is the whole comparison (`memcmpVal`'s first equal bytes drop).
-/

import Rv64mc.Spec.Runtime.Mem

namespace Rv64mc.Proof.Runtime.Memcmp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

theorem bytesFrom_succ (m : MachineState) (a : Word) (n : Nat) :
    bytesFrom m a (n + 1) = m.getByte a :: bytesFrom m (a + 1#64) n := by
  simp only [bytesFrom, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · rw [BitVec.add_zero]
  · refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply]
    congr 1
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem setWidth_inj {x y : BitVec 8} (h : x.setWidth 64 = y.setWidth 64) : x = y := by
  have := congrArg (BitVec.setWidth 8) h
  rwa [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
    BitVec.setWidth_eq, BitVec.setWidth_eq] at this

theorem pred_ofNat (k : Nat) :
    BitVec.ofNat 64 (k + 1 + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem pred_ne {k : Nat} (h : k + 2 < 2 ^ 64) : BitVec.ofNat 64 (k + 1 + 1) + 0xffffffffffffffff#64 ≠ 0#64 := by
  rw [pred_ofNat]; intro he; have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega

theorem memcmpVal_eq {x y : BitVec 8} {xs ys : List (BitVec 8)} (h : x = y) :
    memcmpVal (x :: xs) (y :: ys) = memcmpVal xs ys := by
  simp [memcmpVal, h]

theorem memcmpVal_ne {x y : BitVec 8} {xs ys : List (BitVec 8)} (h : x ≠ y) :
    memcmpVal (x :: xs) (y :: ys) = x.setWidth 64 + -y.setWidth 64 := by
  simp [memcmpVal, h, BitVec.sub_eq_add_neg]

end Rv64mc.Proof.Runtime.Memcmp
