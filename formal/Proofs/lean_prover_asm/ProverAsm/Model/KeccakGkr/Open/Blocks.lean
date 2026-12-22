module

public import ProverAsm.Model.KeccakGkr.Open.Masks
public import ProverAsm.Model.KeccakGkr.Layer.Product

/-!
# `from_committed`'s witness holds the statement's masks, as the layer prover reads it

`blocksHold_fromCommitted`: the witness `Witness::from_committed` rebuilds from a committed column
of the protocol's shape (`ColOf`), seen as the layer prover sees it (its words as numbers, the view
`Stage.layerView` names), satisfies `Layer.BlocksHold` at every step below `12`, the masks being the
statement's `layerMasks`: a pack of the view (`Layer.packOf`, word `8j + q/4`, sixteen bits from
`16·(q mod 4)`) is a pack of a word (`Witness.packOf`, `layerPackOf_eq`), which
`masks_fromCommitted` gives; the padding block is the same block whatever its index, and each of
its words is all zeros or all ones (`fromCommitted_padWord`), so its packs are equal.
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier

@[expose] public section

/-- A pack of the layer prover's view is a pack of a word. -/
theorem layerPackOf_eq (block : Buf) (j q : Nat) :
    Layer.packOf (fun k ↦ (block k).toNat) j q = packOf (block (8 * j + q / 4)) (q % 4) := by
  rw [Layer.packOf, packOf, Nat.shiftRight_eq_div_pow]

theorem fromCommitted_shape (sh : Shape) (instances : Nat) (c fresh : Buf) :
    (fromCommitted sh instances c fresh).shape = sh := rfl

theorem fromCommitted_written (sh : Shape) (instances : Nat) (c fresh : Buf) :
    (fromCommitted sh instances c fresh).written = (instances + 511) / 512 := rfl

/-- The blocks past the written ones are one block. -/
theorem layer_past_written (W : WitnessM) {g : Nat} (hg : W.written ≤ g) (r : Nat) :
    W.layer r g = W.layer r W.written := by
  simp [WitnessM.layer, hg]

/-- The packs of a word that is all zeros or all ones are equal. -/
theorem packOf_uniform (v v' : UInt64) (β : Bool)
    (hv : v.toBitVec = if β then BitVec.allOnes 64 else 0)
    (hv' : v'.toBitVec = if β then BitVec.allOnes 64 else 0) {t : Nat} (ht : t < 4) :
    packOf v t = packOf v' 0 := by
  have e : v = v' := UInt64.eq_of_toBitVec_eq (hv.trans hv'.symm)
  subst e
  have hn : v.toNat = if β then 2 ^ 64 - 1 else 0 := by
    rw [← UInt64.toNat_toBitVec, hv]
    cases β
    · rfl
    · rfl
  rw [packOf, packOf, hn]
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;>
    cases β <;> rfl

/-- **`from_committed`'s witness holds the statement's masks** at every step below `12`. -/
theorem blocksHold_fromCommitted {P : Nat} (hP : 5 ≤ P) {inputs : Array KeccakState}
    (hsize : inputs.size ≤ 2 ^ (P + 4)) {c : Buf} (hc : ColOf P inputs c) (fresh : Buf)
    {step : Nat} (hstep : step < 12) :
    Layer.BlocksHold
      ⟨⟨(fromCommitted ⟨P + 4, 12⟩ inputs.size c fresh).shape.nLog,
          (fromCommitted ⟨P + 4, 12⟩ inputs.size c fresh).shape.depth⟩,
        (fromCommitted ⟨P + 4, 12⟩ inputs.size c fresh).written,
        fun r g k ↦ ((fromCommitted ⟨P + 4, 12⟩ inputs.size c fresh).layer r g k).toNat⟩
      step P (layerMasks (fun i ↦ K.ofLane (c i)) P (11 - step)) := by
  have hnb : 2 ^ (P + 4) / 512 = 2 ^ (P - 5) := by
    rw [show P + 4 = (P - 5) + 9 by omega, Nat.pow_add, Nat.mul_div_cancel _ (by decide)]
  have h512 : (inputs.size + 511) / 512 ≤ 2 ^ (P + 4) / 512 := by
    have : 512 ∣ 2 ^ (P + 4) := (Nat.pow_dvd_pow 2 (by omega : 9 ≤ P + 4) : 2 ^ 9 ∣ _)
    obtain ⟨t, ht⟩ := this
    rw [ht] at hsize ⊢
    omega
  simp only [fromCommitted_shape, fromCommitted_written]
  refine ⟨?nBlocks, ?segments, ?written, ?size, ?holds, ?padding, ?padUniform⟩
  case nBlocks => exact hnb
  case segments => simp only [Layer.Shape.segments]
  case written => show (inputs.size + 511) / 512 ≤ 2 ^ (P + 4) / 512; exact h512
  case size =>
    intro z hz
    rw [layerMasks, getD_ofFn _ hz, packMasks]
    simp
  case holds =>
    intro m hm g hg q hq j hj
    show Layer.packOf (fun k ↦ ((fromCommitted ⟨P + 4, 12⟩ inputs.size c fresh).layer
      (12 * (m + 1) - step) g k).toNat) j q = _
    rw [layerPackOf_eq, masks_fromCommitted hP hsize hc fresh hstep hm
      (by rw [← hnb]; exact hg) hq hj]
  case padding =>
    intro m hm g h1 h2
    exact funext fun k ↦ congrArg UInt64.toNat (congrFun (layer_past_written _ h1 _) k)
  case padUniform =>
    intro hw m hm q hq j hj
    show Layer.packOf (fun k ↦ ((fromCommitted ⟨P + 4, 12⟩ inputs.size c fresh).layer
      (12 * (m + 1) - step) ((inputs.size + 511) / 512) k).toNat) j q =
      Layer.packOf (fun k ↦ ((fromCommitted ⟨P + 4, 12⟩ inputs.size c fresh).layer
      (12 * (m + 1) - step) ((inputs.size + 511) / 512) k).toNat) j 0
    rw [layerPackOf_eq, layerPackOf_eq]
    have hr : 12 * (m + 1) - step ≤ 24 := by omega
    have hg : (inputs.size + 511) / 512 < 2 ^ (P + 4) / 512 := hw
    exact packOf_uniform _ _ _
      (fromCommitted_padWord hP hc fresh hr le_rfl hg hj (by omega))
      (fromCommitted_padWord hP hc fresh hr le_rfl hg hj (by omega)) (Nat.mod_lt _ (by decide))

end

end ProverAsm.Model.KeccakGkr.Witness
