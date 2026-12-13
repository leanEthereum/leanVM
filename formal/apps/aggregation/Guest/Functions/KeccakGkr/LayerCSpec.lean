/-
  Guest.Functions.KeccakGkr.LayerCSpec

  `keccak_layer`'s honest valuation: the template evaluated from the arguments, its checker's
  count and its stores, for the two specializations.
-/

module

public import Guest.Functions.KeccakGkr.LayerT
public import Guest.Functions.Bits.GrindFwd
import Mathlib.Tactic.IntervalCases

/-!
# The honest valuation of a layer

`layerσ rd w args first`: `layerT first` evaluated (`ForwardEval.ev`) on the memory `rd` and the oracle
`w` from its twelve arguments. The checker accepts the two specializations (`layer_chk`), whose
stores are `layerSt` (`layer_stores`): the next claim's record at `out` (argument `8`), the pack
rounds' first record, the local point, the next claim's lanes and flips. Every statement satisfies its
equations (`layer_good`), and the parameters are the arguments (`layer_param`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

/-- The stores of `layerT first`: the next claim's instance weights and `κ`, the pack rounds'
first record, the local point, the next claim's value, point, local point, lanes and flips. -/
def layerSt (first : ℕ) : List Atom :=
  (List.range 16).map (fun i ↦
    Atom.load (.n (layOff first + 127 + rmfeStores.getD i 0)) (.n 8) (6 + i)) ++
  [Atom.load (.n (layOff first + 690)) (.n 8) 1,
    .load (.n (layOff first + 786)) (.n (layOff first + 785)) 0,
    .load (.n (layOff first + 788)) (.n (layOff first + 785)) 11,
    .load (.n (layOff first + 782)) (.n (layOff first + 785)) 22] ++
  (List.range 11).map (fun i ↦ Atom.load (.n (layOff first + 827 + 34 * i)) (.n (layOff first + 808)) i) ++
  [Atom.load (.n (weightEnd first (layOff first) + 25)) (.n 8) 0,
    .load (.n (layOff first + 784)) (.n 8) 2, .load (.n (layOff first + 808)) (.n 8) 4] ++
  (List.range 25).map (fun i ↦ Atom.load (.n (weightEnd first (layOff first) + 30 + 4 * i))
    (.n (weightEnd first (layOff first) + 26)) i) ++
  [Atom.load (.n (weightEnd first (layOff first) + 26)) (.n 8) 3] ++
  (List.range 7).map (fun i ↦ Atom.load (.n (topV (weightEnd first (layOff first) + 14) + 46 + 43 * i))
    (.n (topV (weightEnd first (layOff first) + 14) + 3)) i) ++
  [Atom.load (.n (topV (weightEnd first (layOff first) + 14) + 3)) (.n 8) 5]

/-- The stores load into none of the inlined `grind_check`'s values. -/
theorem layerSt_noGrind {first : ℕ} (hf : first < 2) :
    ∀ a ∈ layerSt first, loadInto (layOff first + 546) (layOff first + 546 + (gcLen 3 - 2)) a =
      false := by
  have h : (layerSt first).all
      (fun a ↦ !loadInto (layOff first + 546) (layOff first + 546 + (gcLen 3 - 2)) a) = true := by
    interval_cases first <;> decide +kernel
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-- The checker's count after the body: one past the returned cursor's value. -/
def layerN (first : ℕ) : ℕ := topV (weightEnd first (layOff first) + 14) + 310

/-- The checker's count and the stores, in one evaluation of the body. -/
private theorem layer_chk_stores {first : ℕ} (hf : first < 2) :
    ForwardEval.chk 12 (layerT first) = some (layerN first) ∧ storesOf 12 (layerT first) = layerSt first := by
  interval_cases first <;> decide +kernel

theorem layer_chk {first : ℕ} (hf : first < 2) : ForwardEval.chk 12 (layerT first) = some (layerN first) :=
  (layer_chk_stores hf).1

theorem layer_stores {first : ℕ} (hf : first < 2) : storesOf 12 (layerT first) = layerSt first :=
  (layer_chk_stores hf).2

/-- **The honest valuation of a layer.** -/
noncomputable def layerσ (rd : Reader) (w : ℕ → E) (args : List E) (first : ℕ) : Val :=
  Functions.Val.ofArgs (ev rd w args (layerT first))

section
variable {rd : Reader} {w : ℕ → E} {args : List E} {first : ℕ}

theorem layer_good (hf : first < 2) (hl : args.length = 12) :
    ∀ s ∈ layerT first, GoodS rd (layerSt first) w (layerσ rd w args first) s := by
  have h := (ev_spec rd w (layerT first) args (by rw [hl]; exact layer_chk hf)).2.2
  rw [hl, layer_stores hf] at h
  exact h

theorem layer_param (hf : first < 2) (hl : args.length = 12) {i : ℕ}
    (hi : i < 12) : layerσ rd w args first (.n i) = args.getD i 0 :=
  ev_params rd w (by rw [hl]; exact layer_chk hf) (by rw [hl]; exact hi)

theorem layerσ_idx (v : V) : layerσ rd w args first v = layerσ rd w args first (.n v.idx) :=
  rfl

end

end
end LeanVM.Guest.Functions.VerifySub
