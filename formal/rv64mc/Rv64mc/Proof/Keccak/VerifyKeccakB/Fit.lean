/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.Fit

  `verify_keccak`'s budget at the image's shape, closed: `walk` (42) calls it with `log_steps - 3` coordinates
  (`n`, `log_steps ≤ 30` checked by `build_layout`) and depth `d` (`8 < d ≤ 12`), where `vkB n d` is below `2^30`
  (`vkB 27 12 = 20888844`), so `walk`'s budget can sum it as a constant.

  ## Main results

  * `vkB_le`, `vkB_lt`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.Defs

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

/-- **`verify_keccak`'s budget at most its value at `n = 27`, `d = 12`.** -/
theorem vkB_le {n d : Nat} (hn : n ≤ 27) (hd : d ≤ 12) : vkB n d ≤ 20888844 := by
  have hv := (k_vals n d).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hl := (VerifyLayerB.c_vals n).2.2.2.2.2.2.2.2.2.2
  have hm : d * VerifyLayerB.vlB n ≤ 12 * 1495717 := Nat.mul_le_mul hd (by rw [hl]; omega)
  rw [hv]
  generalize d * VerifyLayerB.vlB n = W at hm
  omega

/-- **`verify_keccak`'s budget is satisfiable at the image's shape**: below `2^30`. -/
theorem vkB_lt {n d : Nat} (hn : n ≤ 27) (hd : d ≤ 12) : vkB n d < 2 ^ 30 := by
  have h := vkB_le hn hd
  have h30 : (2 : Nat) ^ 30 = 1073741824 := by norm_num
  omega

end Rv64mc.Proof.Keccak.VerifyKeccakB

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakB.vkB_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakB.vkB_lt
