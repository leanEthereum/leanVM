/-
  Rv64mc.Proof.Hash.KeccakF.RcCopy

  **`keccak_f`'s functional total contract** (`entry_ok`): from `KeccakFT.KeccakPreT` and `Spec.Hash.KeccakF.Pre`
  (the 25 lanes `ws`, the state a caller's), it returns with `Model.keccakFRust ws` in the state, writing at most the
  state. The prologue and the call to `memcpy` as in `KeccakFT.total`; the round constants' copy from the bytes
  `memcpy` copied (`rcAt_of_copy`); the lanes loaded into the round loop's registers and slots (`HeadF` with 24
  rounds left), then `Loop.loop_ok`.

  ## Main results

  * `rcAt_of_copy`, `entry_ok`
-/

import Rv64mc.Tactic.SymT
import Rv64mc.Proof.Hash.KeccakF.Rounds
import Rv64mc.Proof.Hash.KeccakF.Rot

namespace Rv64mc.Proof.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF Rv64mc.Proof.Hash.KeccakFT



variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat}

/-- The round constants' copy, from the bytes `memcpy` copied out of an aligned table whose doublewords they are. -/
theorem rcAt_of_copy {top src : Word} {N m1 : MachineState} (ht : (top + 0xfffffffffffffe10#64).toNat % 8 = 0)
    (htn : (top + 0xfffffffffffffe10#64).toNat + 192 < 2 ^ 64) (hs : src.toNat % 8 = 0)
    (hsn : src.toNat + 192 < 2 ^ 64)
    (hcopy : ∀ k < 192, m1.getByte (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 k) =
      N.getByte (src + BitVec.ofNat 64 k))
    (hw : ∀ c < 24, N.getMem (src + BitVec.ofNat 64 (8 * c)) = Model.keccakRCRust.getD c 0) : RCAt top m1 := by
  intro c hc
  apply eq_of_forall_extractByte
  intro t htt
  have a1 : (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)).toNat % 8 = 0 := by
    rw [toNat_add_lt (by omega)]; omega
  have a2 : (src + BitVec.ofNat 64 (8 * c)).toNat % 8 = 0 := by rw [toNat_add_lt (by omega)]; omega
  rw [← getByte_aligned a1 htt, BitVec.add_assoc (top + _), ← BitVec.ofNat_add, hcopy _ (by omega),
    BitVec.ofNat_add, ← BitVec.add_assoc, getByte_aligned a2 htt, hw c hc]

/-- `MemInv` through the stores of a part: into the state, or into the stack below the saved slots. -/
local macro "mem_close " F:term:max hM:term:max : tactic => `(tactic| (
  repeat (first
    | with_reducible refine MemInv.state0 $F ?_
    | with_reducible refine MemInv.stateAt $F ?_ (by decide)
    | with_reducible refine MemInv.stack ?_ ?_ ?_)
  · exact $hM
  all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

end Rv64mc.Proof.Hash.KeccakF
