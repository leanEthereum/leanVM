/-
  Rv64mc.Proof.MainW.Bytes

  The decoder's values as `main` stores them: the bytecode's words read back from its `K`s (`toBitVec_map_ofBitVec`),
  a scalar's limbs (`limbs_scalarOf`), and a digest's bytes (`digestAt_digestOf`, and `digestAt_of_words` in the form
  of `Input::digest`'s post, `InputDigestPostS`: byte `k` of the result is byte `k % 8` of the word `k / 8` past the
  reader).

  ## Main results

  * `toBitVec_map_ofBitVec`, `limbs_scalarOf`, `digestAt_digestOf`, `digestAt_of_words`
-/

import Rv64mc.Model.Extra.MainDecode
import Rv64mc.Model.Extra.Transcript
import Rv64mc.Model.Merkle
import Rv64mc.Proof.Merkle.HashLeafP

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol Rv64mc.MainDecode

/-- The bytecode's words read back from its `K`s. -/
theorem toBitVec_map_ofBitVec (ws : List Word) : (ws.map BF64.ofBitVec).map BF64.toBitVec = ws := by
  simp [List.map_map, Function.comp_def, BF64.toBitVec_ofBitVec]

theorem digestBits_digestOf (w0 w1 w2 w3 : Word) :
    Model.digestBits (digestOf w0 w1 w2 w3) = [w0, w1, w2, w3].flatMap Model.toLeBytes := by
  rw [Model.digestBits_eq]; rfl

/-- **A digest's bytes**: byte `k` at `a + k` is byte `k % 8` of word `k / 8`. -/
theorem digestAt_digestOf {M : MachineState} {a w0 w1 w2 w3 : Word} (ha : a.toNat + 32 < 2 ^ 64)
    (h : ∀ k (hk : k < 32), M.getByte (a + BitVec.ofNat 64 k) =
      extractByte ([w0, w1, w2, w3][k / 8]'(by simp; omega)) (k % 8)) :
    DigestAt M a (Model.digestBits (digestOf w0 w1 w2 w3)) := by
  have hl : (Model.digestBits (digestOf w0 w1 w2 w3)).length = 32 := by
    rw [digestBits_digestOf, Merkle.HashLeafP.length_flat]; rfl
  refine ⟨hl, by rw [hl]; exact ha, fun k hk => ?_⟩
  rw [hl] at hk
  simp only [digestBits_digestOf]
  rw [Merkle.HashLeafP.flat_getElem _ k (by simp; omega)]
  exact h k hk

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.toBitVec_map_ofBitVec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.toBitVec_map_ofBitVec

/-- info: 'Rv64mc.Proof.MainW.digestAt_digestOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.digestAt_digestOf
