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

/-- A scalar's limbs are the two words it was read from. -/
theorem limbs_scalarOf (c0 c1 : Word) : Model.limbs (scalarOf c0 c1) = (c0, c1) :=
  Model.limbs_ofLimbsW (c0, c1)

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

/-- **The digest `Input::digest` read**: the four words past the reader `q` in `m` are `w0 .. w3`, and byte `k` of
    the result at `a` in `M` is byte `k % 8` of the word `k / 8` past `q` (`InputDigestPostS`). -/
theorem digestAt_of_words {m M : MachineState} {a q w0 w1 w2 w3 : Word} (ha : a.toNat + 32 < 2 ^ 64)
    (hw : ∀ j (hj : j < 4), m.getMem (q + BitVec.ofNat 64 (8 * j)) = [w0, w1, w2, w3][j]'(by simp; omega))
    (h : ∀ k, k < Layouts.Digest.byteSize → M.getByte (a + BitVec.ofNat 64 k) =
      extractByte (m.getMem (q + BitVec.ofNat 64 (8 * (k / 8)))) (k % 8)) :
    DigestAt M a (Model.digestBits (digestOf w0 w1 w2 w3)) :=
  digestAt_digestOf ha fun k hk => by
    rw [h k (by simp only [Layouts.Digest.byteSize]; omega), hw (k / 8) (by omega)]

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.toBitVec_map_ofBitVec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.toBitVec_map_ofBitVec

/-- info: 'Rv64mc.Proof.MainW.limbs_scalarOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.limbs_scalarOf

/-- info: 'Rv64mc.Proof.MainW.digestAt_digestOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.digestAt_digestOf

/-- info: 'Rv64mc.Proof.MainW.digestAt_of_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.digestAt_of_words
