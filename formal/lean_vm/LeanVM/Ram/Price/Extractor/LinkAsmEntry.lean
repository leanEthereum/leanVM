module

import LeanVM.Ram.Price.Extractor.LinkAsmRead
public import LeanVM.Ram.Price.Extractor.AsmKit
public import LeanVM.Ram.Extractor.CompiledEntry
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices: the extractor's entry

The entry `extractorFlatD` (`CompiledEntry.lean`): the input read (`LinkAsmRead.lean`), the
extractor run (`extractFDL`: the parts' links, `LinkAsm*.lean`), the execution flattened
(`flatExecution`, here).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto.LeanVM.Ram.Lang.Flat LeanVM.Ram.Extractor
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## The execution flattened -/

/-- `flatMemoryFrom`'s loop from `i`, each word within `c` and a closure. -/
theorem flatMemoryFrom_le {n : ℕ} (f : Fin n → E) (pf : Fin n → ℕ) {c : ℕ} (tail : List ℕ)
    (hn : n < 2 ^ 64) (h : ∀ j, pf j ≤ c + capture cap) :
    ∀ k i, n - i = k → flatMemoryFrom.c0.price f pf i tail ≤ k * (c + 2 * step) + stop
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

/-- A list's length, walked. -/
theorem length_price_le {α : Type} : ∀ (l : List α), l.length < 2 ^ 64 →
    Auto.List.length.c0.price l ≤ 133 * l.length + 54
  | [], _ => by rw [Auto.List.length.c0.price_eq]; price_omega
  | x :: l, h => by
    have := length_price_le l (by simp at h; omega)
    have := op_le_word (o := .add) (a := l.length) (b := 1) (by simp at h; omega) (by omega)
    rw [Auto.List.length.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    price_omega

/-- Bytes flattened. -/
theorem flatBytes_price_le (tail : List ℕ) :
    ∀ l : List UInt8, flatBytes.c0.price l tail ≤ l.length * 300 + 100
  | [] => by
    rw [flatBytes.c0.price_eq]
    price_omega
  | b :: bs => by
    have := flatBytes_price_le tail bs
    rw [flatBytes.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.succ_mul]
    price_omega

/-- The `KECCAK` table's rows flattened, twenty numbers a row. -/
theorem flatKeccakRows_price_le (tail : List ℕ) :
    ∀ l : List (Registers K × Vector UInt8 18), flatKeccakRows.c0.price l tail ≤
      l.length * 7000 + 100
  | [] => by
    rw [flatKeccakRows.c0.price_eq]
    price_omega
  | r :: rs => by
    have := flatKeccakRows_price_le tail rs
    have := flatBytes_price_le (LeanVM.Ram.Lang.Flat.flatKeccakRows rs tail) r.2.toList
    rw [flatKeccakRows.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.succ_mul, Vector.length_toList]
      at *
    price_omega

/-- **The execution flattened**: `flatExecution t` on a memory of `2^κ` words and `R` `KECCAK`
rows. -/
theorem flatExecution_price_le {prog : LeanIsaProgram} (t : Execution prog)
    (hκ : t.logMemorySize < 64) (hR : t.keccakFree.length < 2 ^ 64) :
    flatExecutionC.price t ≤ 2 ^ t.logMemorySize * 1200 + t.keccakFree.length * 7200 + 1000 := by
  have hp : 2 ^ t.logMemorySize < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hκ
  have hl := flatMemoryFrom_le t.memory (fun a ↦ flatExecutionC.lam0.price t a + capture 2)
    (c := 0) (t.stepCount :: t.keccakFree.length :: LeanVM.Ram.Lang.Flat.flatKeccakRows t.keccakFree []) hp
    (fun j ↦ by
      rw [flatExecutionC.lam0.price_eq]; price_omega) _ 0 rfl
  have := flatKeccakRows_price_le [] t.keccakFree
  have := length_price_le t.keccakFree hR
  have := op_shl_one_le_word hκ
  rw [flatExecutionC.price_eq]
  rw [Nat.sub_zero] at hl
  price_omega

/-! ## The entry -/

open LeanVM.Protocol.Compile LeanVM.Extraction.AS.Direct Common in
/-- **The entry**, from the extractor's price `X`: the input read, the extractor, the execution
flattened on a memory of at most `2^μ` words. -/
theorem extractorFlatD_price_le_of (prog : LeanIsaProgram) (input : PublicInput)
    (T : OracleQueryLog) (π : Proof)
    (hA : (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).length < 2 ^ 190)
    {X μ : ℕ} (hX : extractFDLC.price Ram.Dict.empty prog input (permutationQueriesVcv T) π ≤ X)
    (hκ : ∀ t, (extractFDL Ram.Dict.empty prog input (permutationQueriesVcv T) π).2 = some t →
      t.logMemorySize ≤ μ ∧ t.logMemorySize < 64 ∧ t.keccakFree.length ≤ 2 ^ μ ∧ μ ≤ 30) :
    extractorFlatDC.price Ram.Dict.empty
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray ≤
      3000 * (CostMachine.encode prog).length +
        1000 * ((permutationQueriesVcv T).flatMap CostMachine.encode).length +
        600 * (CostMachine.encode π).length + X + 2 ^ μ * 8400 + 9400 := by
  have hr := readExtractorInput_price_le prog input T π hA
  rw [extractorFlatDC.price_eq, LeanVM.Ram.Lang.Flat.readExtractorInput_encode]
  dsimp only
  rcases he : extractFDL Ram.Dict.empty prog input (permutationQueriesVcv T) π with ⟨d', _ | t⟩
  · dsimp only
    price_omega
  · have h := hκ t (by rw [he])
    have h30 := Nat.pow_le_pow_right (show 0 < 2 by omega) h.2.2.2
    have hf := flatExecution_price_le t h.2.1 (by omega)
    have hp := Nat.pow_le_pow_right (show 0 < 2 by omega) h.1
    have := Nat.mul_le_mul_right 1200 hp
    have := Nat.mul_le_mul_right 7200 h.2.2.1
    dsimp only
    price_omega

end

end LeanVM.Ram.Price.Ext
