module

public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import Zkvm.Cost.Price.Extractor.LinkAsmRead
public import Zkvm.Cost.Price.Extractor.AsmKit
public import Zkvm.Cost.Extractor.CompiledEntry
import Zkvm.Cost.Price.Extractor.LinkKit

/-!
# Compiled prices: the extractor's entry

The entry `extractorFlatD` (`Zkvm/Cost/Extractor/CompiledEntry.lean`): the input read (`LinkAsmRead.lean`), the
extractor run (`extractFDL`: the parts' links, `LinkAsm*.lean`), the execution flattened
(`flatExecution`, here).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price Cost.Ram.Auto.LeanVM.Ram.Lang.Flat LeanVM.Ram.Extractor Snark
open Cost.Ram.Lang
open Cost.Ram.Lang (PrimitiveOperation)
open LeanVM.Parameters LeanVM.Semantics Common.Parameters

@[expose] public section

/-! ## The execution flattened -/

/-- `flatMemoryFrom`'s loop from `i`, each word within `c` and a closure. -/
theorem flatMemoryFrom_le {n : ℕ} (f : Fin n → E) (pf : Fin n → ℕ) {c : ℕ} (tail : List ℕ)
    (hn : n < 2 ^ 64) (h : ∀ j, pf j ≤ c + capture cap) :
    ∀ k i, n - i = k → flatMemoryFrom.c0.price f pf i tail ≤ k * (c + 2 * Ext.step) + stop
  | 0, i, hk => by
    have := op_lt_le_word (a := i) hn
    rw [flatMemoryFrom.c0.price_eq, dite_eq_right_of_eq_false (by simp; omega)]
    kit_omega
  | k + 1, i, hk => by
    have ih := flatMemoryFrom_le f pf tail hn h k (i + 1) (by omega)
    have := op_lt_le_word (a := i) hn
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    have := h ⟨i, by omega⟩
    rw [flatMemoryFrom.c0.price_eq, dite_eq_left_of_eq_true (by simp; omega)]
    simp only [show n - (i + 1) < n - i by omega, ↓reduceIte, flatE.c0.price_eq]
    rw [Nat.succ_mul]
    price_omega

/-- **The execution flattened**: `flatExecution t` on a memory of `2^κ` words. -/
theorem flatExecution_price_le {prog : LeanIsaProgram} (t : Execution prog)
    (hκ : t.logMemorySize < 64) :
    flatExecutionC.price t ≤ 2 ^ t.logMemorySize * 1200 + 600 := by
  have hp : 2 ^ t.logMemorySize < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hκ
  have hl := flatMemoryFrom_le t.memory (fun a ↦ flatExecutionC.lam0.price t a + capture 2)
    (c := 0) [t.stepCount] hp (fun j ↦ by
      rw [flatExecutionC.lam0.price_eq]; price_omega) _ 0 rfl
  have := op_shl_one_le_word hκ
  rw [flatExecutionC.price_eq]
  rw [Nat.sub_zero] at hl
  price_omega

/-! ## The entry -/

open LeanVM.Protocol.Compile Iop LeanVM.Extraction.AgreementSet.Direct Common in
/-- **The entry**, from the extractor's price `X`: the input read, the extractor, the execution
flattened on a memory of at most `2^μ` words. -/
theorem extractorFlatD_price_le_of (prog : LeanIsaProgram) (input : PublicInput)
    (T : OracleQueryLog) (π : Proof)
    (hA : (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).length < 2 ^ 190)
    {X μ : ℕ} (hX : extractFDLC.price Cost.Ram.Dict.empty prog input (permutationQueriesVcv T) π ≤ X)
    (hκ : ∀ t, (extractFDL Cost.Ram.Dict.empty prog input (permutationQueriesVcv T) π).2 = some t →
      t.logMemorySize ≤ μ ∧ t.logMemorySize < 64) :
    extractorFlatDC.price Cost.Ram.Dict.empty
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray ≤
      3250 * (Cost.Machine.encode prog).length +
        1000 * ((permutationQueriesVcv T).flatMap Cost.Machine.encode).length +
        600 * (Cost.Machine.encode π).length + X + 2 ^ μ * 1200 + 9000 := by
  have hr := readExtractorInput_price_le prog input T π hA
  rw [extractorFlatDC.price_eq, LeanVM.Ram.Lang.Flat.readExtractorInput_encode]
  dsimp only
  rcases he : extractFDL Cost.Ram.Dict.empty prog input (permutationQueriesVcv T) π with ⟨d', _ | t⟩
  · dsimp only
    price_omega
  · have h := hκ t (by rw [he])
    have hf := flatExecution_price_le t h.2
    have hp := Nat.pow_le_pow_right (show 0 < 2 by omega) h.1
    have := Nat.mul_le_mul_right 1200 hp
    dsimp only
    price_omega

end

end LeanVM.Ram.Price.Ext
