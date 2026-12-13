module

import Zkvm.Cost.Price.Extractor.LinkLift
public import Zkvm.Cost.Price.Extractor.LinkParts
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import Zkvm.Cost.Price.Extractor.Descent

/-!
# The descent's fields of `LinkParts`

`LinkParts.desc`, `stack` and `tables` from the descent's links (`LinkDescentTrace.lean`): a
trace of the shape's levels (`TraceShaped`) is `Shaped` with rows of at most `2^ℓ_i` entries,
which the words' shape (`WordsShaped`) gives.

* `linkParts_desc`: `descTraceFLC.price … ≤ 1740000·μ·2^μ`, the first `kn` rounds known;
* `linkParts_stack`: `stackAC.price μ v ≤ 2500·μ·2^μ`;
* `linkParts_tables`: `hatTableC.price + derivConstsC.price ≤ 260325629`.
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram

open LeanVM.Parameters Pcs.Parameters
open Pcs.Whir.Sound (AV WhirTrace)

public section

theorem shaped_of_traceShaped {μ ρ : ℕ} : ∀ (tr : WhirTrace) (i : ℕ), TraceShaped μ ρ tr i →
    Shaped μ ρ (fun i ↦ 2 ^ ℓOf μ ρ i) tr i
  | .final _ _, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, le_rfl⟩
  | .mid _ _ rest, i, ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, le_rfl, shaped_of_traceShaped rest (i + 1) h4⟩

theorem linkParts_desc (μ ρ : ℕ) (words : List AV) (kn : ℕ) (tr : WhirTrace) (hkn : kn < 2 ^ 64)
    (h : Whir.Admissible μ ρ) (ht : TraceShaped μ ρ tr 0) (hw : WordsShaped μ ρ words) :
    LeanVM.Ram.Extractor.descTraceFLC.price
        (Pcs.Whir.Fast.erasureDecWith Pcs.Prover.hatTable
          Pcs.Whir.Fast.derivConsts)
        (fun n d m a a₁ ↦ LeanVM.Ram.Extractor.finishFLC.lam0.price Pcs.Prover.hatTable
          Pcs.Whir.Fast.derivConsts n d m a a₁ + Price.capture 2)
        Pcs.Prover.hatTable μ ρ words kn tr 0 ≤ 1740000 * μ * 2 ^ μ + 0 :=
  (descTraceFL_total h _ words tr hkn (shaped_of_traceShaped tr 0 ht) hw).trans (by omega)

theorem linkParts_stack (μ ρ : ℕ) (v : AV) (h : Whir.Admissible μ ρ) :
    LeanVM.Ram.Extractor.stackAC.price μ v ≤ 2500 * μ * 2 ^ μ + 0 := by
  have h1 : 16 ≤ μ := h.1
  have h2 : μ ≤ 30 := h.2.1
  exact (stackA_le h1 (by omega) v).trans (stackLanesM_le h1)

theorem linkParts_tables :
    LeanVM.Ram.Extractor.hatTableC.price + LeanVM.Ram.Extractor.derivConstsC.price ≤ 260325629 :=
  tables_le

end

end LeanVM.Ram.Price.Ext
