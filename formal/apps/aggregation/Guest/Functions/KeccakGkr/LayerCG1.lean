/-
  Guest.Functions.KeccakGkr.LayerCG1

  `keccak_layer`'s body as the sections its completeness lemmas take, and the stores' kernel
  facts.
-/

module

public import Guest.Functions.KeccakGkr.LayerCSpec
public import Guest.Functions.KeccakGkr.LayerCF
public import Guest.Functions.KeccakGkr.StoreFacts
import Guest.ValRef
import Guest.Data.ValNames.keccak_layer__L
public import Guest.Functions.KeccakGkr.LayerCB
public import Guest.Functions.KeccakGkr.LayerCA
import Mathlib.Tactic.IntervalCases

/-!
# The sections and the stores

`layerT_sections`: the body is the sections the completeness lemmas take, in order.
`layer_noStore`: no store goes through the cursor, the claim, the sponge's pointer, the last
record (`o + 804`), its state's pointer (`o + 805`) or the cursor after the pack rounds
(`o + 806`). `layer_residOk`: the loads the lane weights, the weight section, the slices' weights,
the top coordinate and the flips read are not stores, and the flips' writes are.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

theorem layerT_sections (first : ℕ) : layerT first =
    secA1 first ++ (secA2 first ++ (rmfeBlockT (layOff first + 127) ++ (hornerS first ++
      (packSetupT (layOff first) first ++ (lastT (layOff first) ++ (layerLocalT first ++
        (tReadsT (layOff first) ++ (eqfS (layOff first) ++ (weightT first (layOff first) ++
          tailT (layOff first) (tW first) (tV first) (zeroV first)))))))))) := by
  simp only [layerT, secA1, secA2, hornerS, eqfS, tW, tV, List.append_assoc]

theorem layer_noStore {first : ℕ} (hf : first < 2) :
    noStoreVia [.n (valf% «keccak_layer» "cursor@1"), .n (valf% «keccak_layer» "claim"),
      .n (valf% «keccak_layer» "sp@1"), .n (layOff first + 804), .n (layOff first + 805),
      .n (layOff first + 806)] (layerSt first) = true := by
  interval_cases first <;> decide +kernel

theorem layer_residOk {first : ℕ} (hf : first < 2) :
    noneIn (resid (atomsL (eqfS (layOff first)))) (layerSt first) = true ∧
    noneIn (resid (atomsL (weightT first (layOff first)))) (layerSt first) = true ∧
    noneIn (resid (atomsL (tailEqf (layOff first) (tW first)))) (layerSt first) = true ∧
    noneIn [.load (.n (topV (tW first + 14))) (.n (layOff first + 808)) 5] (layerSt first) = true ∧
    (∀ i < 7, noneIn (resid (atomsL (layerFlipT (tW first + 14) i))) (layerSt first) = true) ∧
    (∀ i < 7, (layerSt first).contains (.load (.n (lflipB (tW first + 14) i + 42))
      (.n (topV (tW first + 14) + 3)) i) = true) := by
  interval_cases first
  all_goals decide +kernel

end
end LeanVM.Guest.Functions.VerifySub
