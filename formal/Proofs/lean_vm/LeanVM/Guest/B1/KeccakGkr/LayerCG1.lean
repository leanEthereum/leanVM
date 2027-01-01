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
public import LeanVM.Guest.B1.KeccakGkr.LayerCB
public import LeanVM.Guest.B1.KeccakGkr.LayerCA
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.Data.ValNames.«keccak_layer__L1»

/-!
# The sections and the stores

`layerT_sections`: the body is the sections the completeness lemmas take, in order.
`layer_noStore`: no store goes through the cursor, the claim, the sponge's pointer, the last
record (`last_rec`), its state's pointer (`last_fs`) or the cursor after the pack rounds
(`last_cursor`). `layer_residOk`: the loads the lane weights, the weight section, the slices' weights,
the top coordinate and the flips read are not stores, and the flips' writes are.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd

@[expose] public section

theorem layerT_sections (first : ℕ) : layerT first =
    secA1 first ++ (secA2 first ++ (pointT (layOff first) ++ (rmfeBlockT (layOff first + v% "s") ++
      (hornerS first ++ (packSetupT (layOff first) first ++ (lastT (layOff first) ++
        (layerLocalT first ++ (tReadsT (layOff first) (locOff first) ++ (eqfS (layOff first) (locOff first) ++
          (weightT first (layOff first) (locOff first) ++
            tailT (layOff first) (locOff first) (tW first) (tV first) (zeroV first))))))))))) := by
  simp only [layerT, secA1, secA2, hornerS, eqfS, tW, tV, List.append_assoc]

theorem layer_noStore {first : ℕ} (hf : first < 2) :
    noStoreVia [.n v% "cursor@1", .n v% "claim",
      .n v% "sp@1", .n (layOff first + v% "last_rec"), .n (layOff first + v% "last_fs"),
      .n (layOff first + v% "last_cursor")] (layerSt first) = true := by
  interval_cases first <;> decide +kernel

theorem layer_residOk {first : ℕ} (hf : first < 2) :
    noneIn (resid (atomsL (eqfS (layOff first) (locOff first)))) (layerSt first) = true ∧
    noneIn (resid (atomsL (weightT first (layOff first) (locOff first)))) (layerSt first) = true ∧
    noneIn (resid (atomsL (tailEqf (layOff first) (tW first)))) (layerSt first) = true ∧
    noneIn [.load (.n (topV (tW first + 12))) (.n (layOff first + v% "local_point")) 5] (layerSt first) = true ∧
    (∀ i < 7, noneIn (resid (atomsL (layerFlipT (tW first + 12) i))) (layerSt first) = true) ∧
    (∀ i < 7, (layerSt first).contains (.load (.n (lflipB (tW first + 12) i + 42))
      (.n (topV (tW first + 12) + 3)) i) = true) := by
  interval_cases first
  all_goals decide +kernel

end
end LeanVM.Guest.B1.VerifySub
