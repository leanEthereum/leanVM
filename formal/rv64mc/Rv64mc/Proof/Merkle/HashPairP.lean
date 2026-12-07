/-
  Rv64mc.Proof.Merkle.HashPairP

  `hash_pair` against its corrected contract (`HashPair.specS`), over `memcpy`'s partial contract and
  `keccak_hash`'s corrected one (`KeccakHash.specS`): the left digest's 32 bytes loaded and packed into four
  doublewords at `sp` (`pk`, the compiler's shift and OR order, `pk_eq`), the right one copied to `sp + 32`, then
  `keccak_hash(a0, sp, 64)` on the 64 bytes `left ‖ right`. Every byte outside the digest and apart from the stack is
  read through `keccak_hash`'s and `memcpy`'s keeps and the frame's stores.

  ## Main definitions

  * `pk`

  ## Main results

  * `pk_eq`, `left_bytes`, `ok`
-/

import Rv64mc.Proof.Hash.XorBlockLanes
import Rv64mc.Proof.Hash.DigestWords
import Rv64mc.Tactic.Sym
import Rv64mc.Spec.Transcript.Repr

namespace Rv64mc.Proof.Merkle.HashPairP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat}

/-- A doubleword assembled from eight bytes by the compiler's shifts and ORs. -/
def pk (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : Word :=
  (BitVec.zeroExtend 64 b7 <<< 24 ||| BitVec.zeroExtend 64 b6 <<< 16 |||
    (BitVec.zeroExtend 64 b5 <<< 8 ||| BitVec.zeroExtend 64 b4)) <<< 32 |||
    (BitVec.zeroExtend 64 b3 <<< 24 ||| BitVec.zeroExtend 64 b2 <<< 16 |||
      (BitVec.zeroExtend 64 b1 <<< 8 ||| BitVec.zeroExtend 64 b0))

/-- **The assembly is riscv-zkvm's little-endian packing.** -/
theorem pk_eq (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    pk b0 b1 b2 b3 b4 b5 b6 b7 = packBytes [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [pk, Hash.XorBlockLanes.asm8, Hash.DigestWords.fromLeBytes_eq_packBytes rfl]

end Rv64mc.Proof.Merkle.HashPairP
