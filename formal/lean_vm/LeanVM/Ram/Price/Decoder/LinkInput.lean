module

import LeanVM.Ram.Price.Extractor.LinkAsmRead
public import LeanVM.Ram.Decoder.CompiledFlat
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder compiled: its input read

The decoder's input (the program, then the execution, `Ram/Lang/Flat/Read.lean`'s
`readDecoderInput`) read off an honest encoding in place: the memory `913` a number
(`readMemory_c0_le`), the execution (`readExecution_c0_le`), **the input** at most `1100` a number
(`readDecoderInputC_le`, the program's read `readProgram_price`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Ram.Lang.Flat LeanVM.Ram.Lang.Parse LeanVM.Parameters LeanVM.Semantics

@[expose] public section

variable {A : Array ℕ}

/-- Words of `E` in a row: `900` a number. -/
theorem readEs_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List E) i, At A i (l.flatMap CostMachine.encode) →
      readEs.c0.price A l.length i ≤ 900 * (l.flatMap CostMachine.encode).length + 200 :=
  loop_price (fun n i ↦ readEs.c0.price A n i) 900 200
    (fun i ↦ by rw [readEs.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : E ↦ by simp) xs
      rw [At.append, len_e] at h
      simp only [List.length_append, len_e] at hs
      rw [readEs.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readE_at h.1, len_e, readEs_at h.2]
      have := readE_price h.1 hA
      ops3
      kit_omega [read_atoms]

/-- **A memory image read**: `913` a number. -/
theorem readMemory_c0_le {κ : ℕ} {f : MemoryImage κ} {i : ℕ} (h : At A i (CostMachine.encode f))
    (hA : A.size < 2 ^ 190) (hκ : κ < 64) :
    LeanVM.Ram.Lang.Flat.readMemory.c0.price κ A i ≤ 913 * (CostMachine.encode f).length + 700 := by
  have h' : At A i ((List.ofFn f).flatMap CostMachine.encode) := h
  have hc := readEs_price hA (List.ofFn f) i h'
  have hr := readEs_at h'
  have hl : (CostMachine.encode f).length = 2 * 2 ^ κ := by
    change ((List.ofFn f).flatMap CostMachine.encode).length = _
    simp [List.length_flatMap, Function.comp_def, Nat.mul_comm]
  rw [List.length_ofFn] at hc hr
  change readEs.c0.price A (2 ^ κ) i ≤ 900 * (CostMachine.encode f).length + 200 at hc
  have hp : 2 ^ κ < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hκ
  rw [readMemory.c0.price_eq, hr]
  simp only [List.size_toArray, List.length_ofFn, ↓reduceDIte]
  have : arrOfList (2 ^ κ) = 25 * 2 ^ κ + 34 := by simp only [arrOfList, LeanVM.Ram.A]
  dl_ops; dl_omega

/-- **An execution read**: `913` a number. -/
theorem readExecution_c0_le {prog : LeanIsaProgram} {t : Execution prog} {i : ℕ}
    (h : At A i (CostMachine.encode t)) (hA : A.size < 2 ^ 190) (hκ : t.logMemorySize < 64) :
    LeanVM.Ram.Lang.Flat.readExecution.c0.price prog A i ≤
      913 * (CostMachine.encode t).length + 1000 := by
  obtain ⟨κ, m, st⟩ := t
  have hs := at_le_size h
  change At A i ((κ :: CostMachine.encode m) ++ [st]) at h
  change i + ((κ :: CostMachine.encode m) ++ [st]).length ≤ A.size at hs
  change _ ≤ 913 * ((κ :: CostMachine.encode m) ++ [st]).length + 1000
  rw [At.append, At.cons] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hm := readMemory_c0_le h1 hA hκ
  simp only [List.length_cons, List.length_append, List.length_nil] at h2 hs ⊢
  have hlt : i < A.size := by omega
  have hlt2 : i + 1 + (CostMachine.encode m).length < A.size := by omega
  have hg := get_at (l := []) (show At A (i + 1 + (CostMachine.encode m).length) [st] by
    rw [show i + 1 + (CostMachine.encode m).length = i + ((CostMachine.encode m).length + 1) by omega]
    exact h2)
  rw [readExecution.c0.price_eq]
  simp only [hlt, ↓reduceIte, h0, readMemory_at h1, hlt2, hg]
  ops3
  kit_omega [read_atoms]

/-- **The decoder's input read**: `1100` a number. -/
theorem readDecoderInputC_le (prog : LeanIsaProgram) (t : Execution prog)
    (hA : (CostMachine.encodeGuestWitnessDecoderInput prog t).length < 2 ^ 190)
    (hκ : t.logMemorySize < 64) :
    readDecoderInputC.price (CostMachine.encodeGuestWitnessDecoderInput prog t).toArray ≤
      1100 * (CostMachine.encodeGuestWitnessDecoderInput prog t).length + 2000 := by
  have h := at_whole (CostMachine.encodeGuestWitnessDecoderInput prog t)
  have hA' : (CostMachine.encodeGuestWitnessDecoderInput prog t).toArray.size < 2 ^ 190 := by
    simpa using hA
  change At _ 0 (CostMachine.encode prog ++ CostMachine.encode t) at h
  rw [At.append, Nat.zero_add] at h
  have c1 := readProgram_price h.1 hA'
  have c2 := readExecution_c0_le h.2 hA' hκ
  have hl : (CostMachine.encodeGuestWitnessDecoderInput prog t).length =
      (CostMachine.encode prog).length + (CostMachine.encode t).length := by
    simp [CostMachine.encodeGuestWitnessDecoderInput]
  rw [readDecoderInputC.price_eq]
  simp only [readProgram_at h.1, Nat.zero_add, readExecution_at h.2]
  rw [hl]
  kit_omega [read_atoms]

end

end LeanVM.Ram.Price.Dec
