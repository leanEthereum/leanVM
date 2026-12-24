module

public import ProverAsm.Witness.GkrSlot

/-!
# The slot jobs' hypotheses hold together

For each of the four `drain_into_slots` jobs, one choice of its parameters meeting every premise of
its contract (`RmsJobSpec`, `FamsJobSpec`, `VMessageJobSpec`, `VFoldJobSpec`) and, on `dS`, the
invariant of `SlotJobSpec` with the job's outputs `W` (`slot_inv`): the contracts are not vacuous.
The `SplitEq` `eq0` has three low bits and one high entry; `fold_and_message_scalar`'s rows are one
row of eight scalars; `vertical::fold`'s three trees one group of rows each, their outputs at
`0x40000`.
-/

@[expose] public section

namespace ProverAsm.Witness.GkrSlot

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr

/-- A `SplitEq` of three low bits and one high entry. -/
def eq0 : SplitEq := ⟨#[], #[1], 3⟩

/-- `vertical::fold`'s inputs: one scalar of rows each, no identity runs. -/
def vIn : Fin 3 → Vertical.Input := fun _ ↦ ⟨.rows #[0], []⟩

theorem sorted_nil : Sorted ([] : List (Nat × Nat)) := ⟨List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil⟩

theorem nOut_vIn (t : Fin 3) : Vertical.nOutOf vIn t = 1 := by
  simp [Vertical.nOutOf, Vertical.Input.len, vIn]

/-- **`round_message_scalar`'s job**: windows of one pair, no pairs. -/
theorem rms_witness :
    let y := yS 128 4
    y.stride = 128 ∧ y.k = 4 ∧ Sorted [] ∧ eq0.loBits < 64 ∧ 8 * 0 ≤ (#[] : Array E).size ∧ 0 < 1 ∧
      1 ≤ 2 ^ 10 ∧ 24 * (#[] : Array E).size < 2 ^ 63 ∧
      (y.Inv dS ∧ RodataIn dS ∧ Reads inS PS dS ∧
        (∀ p, inS p ∨ RodataBytes p → ¬ y.Slots p ∧ ¬ False) ∧ (∀ p, False → ¬ y.Slots p) ∧
        ∀ p, inS p ∨ False → (dS.get? p).isSome) :=
  ⟨rfl, rfl, sorted_nil, by decide, by decide, by decide, by decide, by decide,
    slot_inv (by decide) (by decide) fun _ h ↦ h.elim⟩

/-- **`vertical::message`'s job**: no rows, `eq0` fits them. -/
theorem vmsg_witness :
    let y := yS 128 4
    y.stride = 128 ∧ y.k = 4 ∧ 24 * (#[] : Array E).size < 2 ^ 63 ∧
      EqFits eq0 (((#[] : Array E).size + 63) / 64) ∧ Sorted [] ∧
      (y.Inv dS ∧ RodataIn dS ∧ Reads inS PS dS ∧
        (∀ p, inS p ∨ RodataBytes p → ¬ y.Slots p ∧ ¬ False) ∧ (∀ p, False → ¬ y.Slots p) ∧
        ∀ p, inS p ∨ False → (dS.get? p).isSome) :=
  ⟨rfl, rfl, by decide, by unfold EqFits eq0; decide, sorted_nil,
    slot_inv (by decide) (by decide) fun _ h ↦ h.elim⟩

/-- **`fold_and_message_scalar`'s job**: one row of eight scalars, one pair, its output at
`0x40000`. -/
theorem fams_witness :
    let y := yS 128 4
    let values : Array E := #[0, 0, 0, 0, 0, 0, 0, 0]
    y.stride = 128 ∧ y.k = 4 ∧ Sorted [] ∧ Sorted [] ∧ (0x40000 : BitVec 64).toNat % 8 = 0 ∧
      eq0.loBits < 64 ∧ 1 = (1 + 1) / 2 ∧ 1 = (values.size / 4 + 1) / 2 ∧ 24 * values.size < 2 ^ 63 ∧
      NoWrap 0x40000 (24 * (4 * 1)) ∧
      (y.Inv dS ∧ RodataIn dS ∧ Reads inS PS dS ∧
        (∀ p, inS p ∨ RodataBytes p → ¬ y.Slots p ∧ ¬ famsRows 0x40000 1 p) ∧
        (∀ p, famsRows 0x40000 1 p → ¬ y.Slots p) ∧
        ∀ p, inS p ∨ famsRows 0x40000 1 p → (dS.get? p).isSome) :=
  ⟨rfl, rfl, sorted_nil, sorted_nil, by decide, by decide, rfl, rfl, by decide, by unfold NoWrap; decide,
    slot_inv (by decide) (by decide) fun _ h ↦ ⟨_, List.mem_singleton_self _, by
      unfold famsRows InRange at h; show (_ - (0x40000 : BitVec 64)).toNat < 1536; omega⟩⟩

/-- **`vertical::fold`'s job**: three trees of one group each, their outputs at `0x40000`. -/
theorem vfold_witness :
    let y := yS 384 12
    let dst : Fin 3 → BitVec 64 := fun _ ↦ 0x40000
    y.stride = 384 ∧ y.k = 12 ∧ (∀ t : Fin 3, NoWrap (dst t) (1536 * Vertical.nOutOf vIn t)) ∧
      (∀ t, (dst t).toNat % 32 = 0) ∧ (∀ t, EqFits eq0 (Vertical.nOutOf vIn t)) ∧
      (∀ t, VInputOk (vIn t)) ∧
      (y.Inv dS ∧ RodataIn dS ∧ Reads inS PS dS ∧
        (∀ p, inS p ∨ RodataBytes p → ¬ y.Slots p ∧ ¬ vfoldW vIn dst p) ∧
        (∀ p, vfoldW vIn dst p → ¬ y.Slots p) ∧
        ∀ p, inS p ∨ vfoldW vIn dst p → (dS.get? p).isSome) :=
  ⟨rfl, rfl, fun t ↦ by rw [nOut_vIn]; show (0x40000 : BitVec 64).toNat + 1536 * 1 ≤ 2 ^ 64; decide,
    fun _ ↦ show (0x40000 : BitVec 64).toNat % 32 = 0 by decide,
    fun t ↦ by rw [nOut_vIn]; unfold EqFits eq0; decide,
    fun _ ↦ ⟨sorted_nil, fun gs h ↦ by cases h⟩,
    slot_inv (by decide) (by decide) fun _ ⟨t, h⟩ ↦ ⟨_, List.mem_singleton_self _, by
      rw [nOut_vIn] at h; exact h⟩⟩

end ProverAsm.Witness.GkrSlot

end
