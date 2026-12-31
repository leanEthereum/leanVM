/-
  LeanVM.Guest.B1.KeccakGkr.LayerCG1

  `keccak_layer`'s body as the sections its completeness lemmas take, and the stores' kernel
  facts.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerCSpec
public import LeanVM.Guest.B1.KeccakGkr.LayerCF
public import LeanVM.Guest.B1.KeccakGkr.StoreFacts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
public import LeanVM.Guest.B1.KeccakGkr.LayerCB
public import LeanVM.Guest.B1.KeccakGkr.LayerCA
import Mathlib.Tactic.IntervalCases

/-!
# The sections and the stores

`layerT_sections`: the body is the sections the completeness lemmas take, in order.
`layer_noStore`: no store goes through the cursor, the claim, the sponge's pointer, the last
record (`o + 1024`), its state's pointer (`o + 1025`) or the cursor after the pack rounds
(`o + 1026`). `layer_residOk`: the loads the lane weights, the weight section, the slices' weights,
the top coordinate and the flips read are not stores, and the flips' writes are.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd

@[expose] public section

theorem layerT_sections (first : ℕ) : layerT first =
    secA1 first ++ (secA2 first ++ (pointT (layOff first) ++ (rmfeBlockT (layOff first + 347) ++
      (hornerS first ++ (packSetupT (layOff first) first ++ (lastT (layOff first) ++
        (layerLocalT first ++ (tReadsT (layOff first) (locOff first) ++ (eqfS (layOff first) (locOff first) ++
          (weightT first (layOff first) (locOff first) ++
            tailT (layOff first) (locOff first) (tW first) (tV first) (zeroV first))))))))))) := by
  simp only [layerT, secA1, secA2, hornerS, eqfS, tW, tV, List.append_assoc]

theorem layer_noStore {first : ℕ} (hf : first < 2) :
    noStoreVia [.n (valf% «keccak_layer» "cursor@1"), .n (valf% «keccak_layer» "claim"),
      .n (valf% «keccak_layer» "sp@1"), .n (layOff first + 1024), .n (layOff first + 1025),
      .n (layOff first + 1026)] (layerSt first) = true := by
  interval_cases first <;> decide +kernel

theorem layer_residOk {first : ℕ} (hf : first < 2) :
    noneIn (resid (atomsL (eqfS (layOff first) (locOff first)))) (layerSt first) = true ∧
    noneIn (resid (atomsL (weightT first (layOff first) (locOff first)))) (layerSt first) = true ∧
    noneIn (resid (atomsL (tailEqf (layOff first) (tW first)))) (layerSt first) = true ∧
    noneIn [.load (.n (topV (tW first + 13))) (.n (layOff first + 1028)) 5] (layerSt first) = true ∧
    (∀ i < 7, noneIn (resid (atomsL (layerFlipT (tW first + 13) i))) (layerSt first) = true) ∧
    (∀ i < 7, (layerSt first).contains (.load (.n (lflipB (tW first + 13) i + 42))
      (.n (topV (tW first + 13) + 3)) i) = true) := by
  interval_cases first
  all_goals decide +kernel

end
end LeanVM.Guest.B1.VerifySub
