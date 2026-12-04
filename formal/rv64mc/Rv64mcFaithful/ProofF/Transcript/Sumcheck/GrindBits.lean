/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.GrindBits

  **`grinding_bits` inlined in `sumcheck`** (labels 333 to 410): for a numerator `n` of at least `2`, the high word
  of `n - 1` is `0`, so the code smears `n - 1`'s highest bit (`Model.smear`), counts the ones of its complement with
  the frame's four 32-bit masks widened to 64 bits (`popcM`, `Model.popc` at those masks), adds `64`, and ends with
  the saturating `125 - c` (legacy `Proof/Transcript/GrindingBits.lean`'s `fin_eq`) and a sign extension from 32 bits
  that keeps it: `Model.grindingBitsRust` of `n` (`grindExpr_eq`).

  ## Main definitions

  * `popcM`, `grindExpr`: the code's popcount and result, over the masks as it reads them

  ## Main results

  * `grindExpr_eq`
-/

import Rv64mc.Model.Extra.GrindingBits
import Rv64mc.Proof.Transcript.GrindingBits

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- The code's SWAR popcount, over the masks it reads. -/
def popcM (z m55 m33 m0f m01 : Word) : Word :=
  let a := z - (z >>> 1 &&& m55)
  let b := (a &&& m33) + (a >>> 2 &&& m33)
  (((b + b >>> 4) &&& m0f) * m01) >>> 56

/-- The grind's bits as the code computes them from `y = n - 1`, over the masks it reads. -/
def grindExpr (y m55 m33 m0f m01 : Word) : Word :=
  (UnOp.sext Width.b4).eval (0#64 - BinOp.ult.eval (125#64 - (popcM (Model.smear y ^^^ 18446744073709551615#64)
    m55 m33 m0f m01 + 64#64)) 126#64 &&& (125#64 - (popcM (Model.smear y ^^^ 18446744073709551615#64)
      m55 m33 m0f m01 + 64#64)))

/-- The saturating end and the sign extension, for each bit length. -/
private theorem fin_sext {L : Nat} (hL : L ≤ 64) :
    (UnOp.sext Width.b4).eval (0#64 - BinOp.ult.eval (125#64 - (BitVec.ofNat 64 (64 - L) + 64#64)) 126#64 &&&
      (125#64 - (BitVec.ofNat 64 (64 - L) + 64#64))) = BitVec.ofNat 64 (L - 3) := by
  interval_cases L <;> decide +kernel

/-- **The code's grind bits are `grinding_bits`'s**, for a numerator `n` of at least `2`. -/
theorem grindExpr_eq {n : Nat} (h2 : 2 ≤ n) (hn : n < 2 ^ 64) :
    grindExpr (BitVec.ofNat 64 n + 18446744073709551615#64) (1431655765#64 + 1431655765#64 <<< 32)
      (858993459#64 + 858993459#64 <<< 32) (252645135#64 + 252645135#64 <<< 32) (16843009#64 + 16843009#64 <<< 32) =
      BitVec.ofNat 64 (Model.grindingBitsRust (BitVec.ofNat 128 n)) := by
  have ey : (BitVec.ofNat 64 n + 18446744073709551615#64).toNat = n - 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    rw [show (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 from rfl]
    omega
  have hB := Model.bitLength_le_64 (BitVec.ofNat 64 n + 18446744073709551615#64)
  rw [ey] at hB
  have hp : popcM (Model.smear (BitVec.ofNat 64 n + 18446744073709551615#64) ^^^ 18446744073709551615#64)
      (1431655765#64 + 1431655765#64 <<< 32) (858993459#64 + 858993459#64 <<< 32)
      (252645135#64 + 252645135#64 <<< 32) (16843009#64 + 16843009#64 <<< 32) =
      BitVec.ofNat 64 (64 - LeanVM.Protocol.Verifier.bitLength (n - 1)) := by
    rw [show (1431655765#64 + 1431655765#64 <<< 32 : Word) = 0x5555555555555555#64 by decide,
      show (858993459#64 + 858993459#64 <<< 32 : Word) = 0x3333333333333333#64 by decide,
      show (252645135#64 + 252645135#64 <<< 32 : Word) = 0x0F0F0F0F0F0F0F0F#64 by decide,
      show (16843009#64 + 16843009#64 <<< 32 : Word) = 0x0101010101010101#64 by decide]
    show Model.popc _ = _
    rw [Model.smear_eq, ey, Model.popc_eq hB]
  unfold grindExpr
  rw [hp, fin_sext hB]
  refine congrArg (BitVec.ofNat 64) ?_
  rw [Model.grindingBitsRust_ofNat (by omega)]
  unfold LeanVM.Protocol.Compile.grindingBits LeanVM.Protocol.Verifier.bitLength
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

end Rv64mc.ProofF.Transcript.Sumcheck
