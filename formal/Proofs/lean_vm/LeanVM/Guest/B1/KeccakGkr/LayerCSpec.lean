/-
  LeanVM.Guest.B1.KeccakGkr.LayerCSpec

  `keccak_layer`'s honest valuation: the template evaluated from the arguments, its checker's
  count and its stores, for the two specializations.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerT
public import LeanVM.Guest.B1.Fwd.Eval
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«keccak_layer__L0»
import LeanVM.Guest.Data.ValNames.«keccak_layer__L1»

/-!
# The honest valuation of a layer

`layerσ rd w args first`: `layerT first` evaluated (`Fwd.ev`) on the memory `rd` and the oracle
`w` from its eleven arguments. The checker accepts the two specializations (`layer_chk`), whose
stores are `layerSt` (`layer_stores`): the next claim's record at `out` (argument `8`), the pack
rounds' first record, the local point, the next claim's lanes and flips. Every statement satisfies its
equations (`layer_good`), and the parameters are the arguments (`layer_param`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The stores of `layerT first`: the next claim's instance weights and `κ`, the pack rounds'
first record, the local point, the next claim's value, point, local point, lanes and flips. -/
def layerSt (first : ℕ) : List Atom :=
  (List.range 16).map (fun i ↦
    Atom.load (.n (layOff first + v% "s" + rmfeStores.getD i 0)) (.n 8) (6 + i)) ++
  [Atom.load (.n (layOff first + v% "kappa_out")) (.n 8) 1,
    .load (.n (layOff first + v% "s_addr")) (.n (layOff first + v% "rounds")) 0,
    .load (.n (layOff first + v% "rec_cursor")) (.n (layOff first + v% "rounds")) 11,
    .load (.n (layOff first + v% "prod_s")) (.n (layOff first + v% "rounds")) 22] ++
  (List.range 11).map (fun i ↦ Atom.load (.n (locOff first + val% «keccak_layer__L0» "local[0]" + 50 * i))
      (.n (layOff first + v% "local_point")) i) ++
  [Atom.load (.n (weightEnd first (locOff first) + 23)) (.n 8) 0,
    .load (.n (layOff first + v% "points")) (.n 8) 2, .load (.n (layOff first + v% "local_point")) (.n 8) 4] ++
  (List.range 25).map (fun i ↦ Atom.load (.n (weightEnd first (locOff first) + 28 + 4 * i))
    (.n (weightEnd first (locOff first) + 24)) i) ++
  [Atom.load (.n (weightEnd first (locOff first) + 24)) (.n 8) 3] ++
  (List.range 7).map (fun i ↦ Atom.load (.n (topV (weightEnd first (locOff first) + 12) + 46 + 43 * i))
    (.n (topV (weightEnd first (locOff first) + 12) + 3)) i) ++
  [Atom.load (.n (topV (weightEnd first (locOff first) + 12) + 3)) (.n 8) 5]

/-- The checker's count after the body: one past the returned cursor's value. -/
def layerN (first : ℕ) : ℕ := topV (weightEnd first (locOff first) + 12) + 310

/-- The checker's count and the stores, in one evaluation of the body. -/
private theorem layer_chk_stores {first : ℕ} (hf : first < 2) :
    Fwd.chk 11 (layerT first) = some (layerN first) ∧ storesOf 11 (layerT first) = layerSt first := by
  interval_cases first <;> decide +kernel

theorem layer_chk {first : ℕ} (hf : first < 2) : Fwd.chk 11 (layerT first) = some (layerN first) :=
  (layer_chk_stores hf).1

theorem layer_stores {first : ℕ} (hf : first < 2) : storesOf 11 (layerT first) = layerSt first :=
  (layer_chk_stores hf).2

/-- **The honest valuation of a layer.** -/
noncomputable def layerσ (rd : Reader) (w : ℕ → E) (args : List E) (first : ℕ) : Val :=
  B1.Val.ofArgs (ev rd w args (layerT first))

section
variable {rd : Reader} {w : ℕ → E} {args : List E} {first : ℕ}

theorem layer_good (hf : first < 2) (hl : args.length = 11) :
    ∀ s ∈ layerT first, GoodS rd (layerSt first) w (layerσ rd w args first) s := by
  have h := (ev_spec rd w (layerT first) args (by rw [hl]; exact layer_chk hf)).2.2
  rw [hl, layer_stores hf] at h
  exact h

theorem layer_param (hf : first < 2) (hl : args.length = 11) {i : ℕ}
    (hi : i < 11) : layerσ rd w args first (.n i) = args.getD i 0 :=
  ev_params rd w (by rw [hl]; exact layer_chk hf) (by rw [hl]; exact hi)

theorem layerσ_idx (v : V) : layerσ rd w args first v = layerσ rd w args first (.n v.idx) :=
  rfl

end

end
end LeanVM.Guest.B1.VerifySub
