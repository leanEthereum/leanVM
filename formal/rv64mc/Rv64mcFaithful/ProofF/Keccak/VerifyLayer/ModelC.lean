/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelC

  **The instance weights as `verify_layer`'s inlined loop computes them** (labels 684 to 1184, `instance_weights`
  inlined). Weight `i` is `E::sum` of the powers `s^b` at the bits `b` of `RMFE_EMBED[i]`; the code keeps, per power
  `b`, the complement `embedComp b` of the column `i ↦ bit b of RMFE_EMBED[i]` as a 16-bit constant (the masks of
  `Cuts.embedConsts` and the five it derives by an `addi`), and adds power `b` to weight `i` exactly where bit `i` of
  that constant is clear (`bit_iff`). In limbs, the sum is the exclusive or of the selected powers' limbs
  (`weight_limbs`).

  ## Main definitions

  * `embedComp`, `embedCompTable`

  ## Main results

  * `embedComp_eq`, `bit_iff`, `embedConsts_cols`, `weight_limbs`, `weights_length`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Cuts

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open LeanVM.Parameters

/-- **The complement of power `b`'s column**: bit `i` (for `i < 16`) clear exactly where `RMFE_EMBED[i]` has bit
`b`. -/
def embedComp (b : Nat) : Nat :=
  ((List.range 16).map fun i => if Model.bit32 (Model.rmfeEmbedRust.getD i 0) b then 0 else 2 ^ i).sum

/-- The 24 complements, as the code's constants hold them. -/
def embedCompTable : List Nat :=
  [0xfffe, 0x3d08, 0x3017, 0xe482, 0x50cd, 0xd5bd, 0xc02d, 0xa6cd, 0x9fec, 0x1d2b, 0xc082, 0x6499, 0x8005, 0xa6b5,
    0x8e60, 0x6dbe, 0x52c9, 0xdbe1, 0xcb9d, 0xaa59, 0x9945, 0xd775, 0xcf60, 0x7fff]

/-- **The complements are the table's.** -/
theorem embedComp_eq : (List.range 24).map embedComp = embedCompTable := by decide

/-- **Power `b` is in weight `i` exactly where bit `i` of its complement is clear.** -/
theorem bit_iff : ∀ i < 16, ∀ b < 24,
    Model.bit32 (Model.rmfeEmbedRust.getD i 0) b = !(embedCompTable.getD b 0).testBit i := by decide

/-- **Each mask constant the code builds is a power's complement.** -/
theorem embedConsts_cols : ∀ q ∈ embedConsts, ∃ b < 24, q.2 = embedCompTable.getD b 0 := by decide

/-- **There are sixteen weights.** -/
theorem weights_length (s : E) : (Model.instanceWeightsRust s).length = 16 := by
  simp [Model.instanceWeightsRust, Model.rmfeEmbedRust]

/-- **Weight `i`'s limbs**: the exclusive or (`Model.eSum`) of the limbs of the powers at `RMFE_EMBED[i]`'s bits. -/
theorem weight_limbs (s : E) {i : Nat} (hi : i < 16) :
    Model.limbs ((Model.instanceWeightsRust s).getD i 0) =
      Model.eSum ((((List.range 24).filter fun b => Model.bit32 (Model.rmfeEmbedRust.getD i 0) b).map
        fun b => (Model.instancePowersRust s).getD b 0).map Model.limbs) := by
  have hl : i < Model.rmfeEmbedRust.length := by simp [Model.rmfeEmbedRust]; omega
  rw [Model.eSum_eq, Model.instanceWeightsRust, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, Model.sumRust_eq,
    List.getD_eq_getElem _ _ hl]

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.weight_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.weight_limbs
