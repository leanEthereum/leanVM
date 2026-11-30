/-
  Rv64mc.Proof.Multilinear.StackOffsetsW.Vals

  The values `stack_offsets`' loops carry, against `Model.stackOffsetsRust`: the running maximum of the sizes read
  (`max_take`), the state after the passes from the largest size down to `j` (`stF`, `stF_succ`), the state inside
  the pass over `s` after the first `j` sizes (`stIn`, `stIn_succ`, `stIn_all`), and the code's `log2_ceil` of the
  cursor (`log_zero`, `log_pos`: a smear and a SWAR popcount, `Model.smear`, `Model.popc`). Also the offsets'
  buffer as words: a store at index `j` (`wordsAt_set`) and the zeroed block (`wordsAt_zero`).

  ## Main definitions

  * `ns`, `big`, `init`, `stF`, `stIn`

  ## Main results

  * `max_take`, `big_one`, `max_one`, `stF_top`, `stF_succ`, `stF_len`, `stIn_succ`, `stIn_all`, `stIn_len`,
    `rust_eq`, `shl_eq`, `satSub_eq`, `log_zero`, `log_pos`, `wordsAt_set`, `wordsAt_apart`, `wordsAt_zero`
-/

import Rv64mc.Model.Multilinear
import Rv64mc.Model.Extra.GrindingBits
import Rv64mc.Proof.Layout.ColumnKappasVals

namespace Rv64mc.Proof.Multilinear.StackOffsetsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Model (stackStep stackPass stackOffsetsRust log2CeilRust satSubOne)

/-- The sizes as numbers, as the Model reads them. -/
abbrev ns (ws : List Word) : List Nat := ws.map BitVec.toNat

/-- The largest size, `0` if none. -/
abbrev big (ws : List Word) : Nat := (ns ws).foldl max 0

/-- The state before the first pass: the offsets all `0`, the cursor `0`. -/
def init (ws : List Word) : List Word × Word := (List.replicate ws.length 0#64, 0#64)

/-- **The state after the passes over the sizes from the largest down to `j`.** -/
def stF (ws : List Word) (j : Nat) : List Word × Word :=
  (List.range' j (big ws + 1 - j)).reverse.foldl (stackPass (ns ws)) (init ws)

/-- **The state inside the pass over `s`**, after the sizes at indices below `j`. -/
def stIn (ws : List Word) (s j : Nat) : List Word × Word :=
  (List.range j).foldl (stackStep (ns ws) s) (stF ws (s + 1))

theorem foldl_max_ge (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact (Nat.le_max_left a x).trans (ih _)

/-- The running maximum after one more size. -/
theorem max_take (ws : List Word) {j : Nat} (h : j < ws.length) :
    ((ns ws).take (j + 1)).foldl max 0 = max (((ns ws).take j).foldl max 0) ws[j].toNat := by
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simp; omega)]
  simp

theorem take_all (ws : List Word) : ((ns ws).take ws.length).foldl max 0 = big ws := by
  rw [List.take_of_length_le (by simp)]

/-- One size: it is the largest. -/
theorem big_one (ws : List Word) (h : ws.length = 1) : big ws = (ws[0]'(by omega)).toNat := by
  match ws, h with
  | [w], _ => simp [big, ns]

/-- The running maximum after the first size. -/
theorem max_one (ws : List Word) (h : 0 < ws.length) :
    ((ns ws).take (0 + 1)).foldl max 0 = (ws[0]'h).toNat := by
  rw [max_take ws h]; simp

/-- Every size is at most the largest. -/
theorem le_big (ws : List Word) {j : Nat} (h : j < ws.length) : ws[j].toNat ≤ big ws := by
  have e : ns ws = (ns ws).take (j + 1) ++ (ns ws).drop (j + 1) := (List.take_append_drop _ _).symm
  rw [big, e, List.foldl_append, max_take ws h]
  exact (Nat.le_max_right _ _).trans (foldl_max_ge _ _)

theorem stF_top (ws : List Word) : stF ws (big ws + 1) = init ws := by
  simp [stF]

theorem stF_succ (ws : List Word) {j : Nat} (h : j ≤ big ws) :
    stF ws j = stackPass (ns ws) (stF ws (j + 1)) j := by
  have e : big ws + 1 - j = (big ws + 1 - (j + 1)) + 1 := by omega
  rw [stF, e, List.range'_succ, List.reverse_cons, List.foldl_append]
  rfl

theorem stackStep_len (sizes : List Nat) (size : Nat) (st : List Word × Word) (j : Nat) :
    (stackStep sizes size st j).1.length = st.1.length := by
  unfold stackStep; split <;> simp

theorem foldl_step_len (sizes : List Nat) (size : Nat) (l : List Nat) (st : List Word × Word) :
    (l.foldl (stackStep sizes size) st).1.length = st.1.length := by
  induction l generalizing st with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, stackStep_len]

theorem foldl_pass_len (sizes : List Nat) (l : List Nat) (st : List Word × Word) :
    (l.foldl (stackPass sizes) st).1.length = st.1.length := by
  induction l generalizing st with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, stackPass, foldl_step_len]

theorem stF_len (ws : List Word) (j : Nat) : (stF ws j).1.length = ws.length := by
  rw [stF, foldl_pass_len]; simp [init]

theorem stIn_len (ws : List Word) (s j : Nat) : (stIn ws s j).1.length = ws.length := by
  rw [stIn, foldl_step_len, stF_len]

theorem stIn_succ (ws : List Word) (s j : Nat) :
    stIn ws s (j + 1) = stackStep (ns ws) s (stIn ws s j) j := by
  rw [stIn, List.range_succ, List.foldl_append]; rfl

/-- The pass over `s` done: the state after the passes down to `s`. -/
theorem stIn_all (ws : List Word) {s : Nat} (h : s ≤ big ws) : stIn ws s ws.length = stF ws s := by
  rw [stF_succ ws h, stackPass, stIn, List.length_map]

/-- No sizes: a pass changes nothing. -/
theorem stF_nil (ws : List Word) (h : ws.length = 0) {s : Nat} (hs : s ≤ big ws) : stF ws s = stF ws (s + 1) := by
  rw [← stIn_all ws hs, h]; rfl

theorem rust_eq (ws : List Word) : stackOffsetsRust (ns ws) = ((stF ws 0).1, log2CeilRust (stF ws 0).2) := by
  simp only [stackOffsetsRust, stF, init, Nat.sub_zero, ← List.range_eq_range', List.length_map]

/-- The code's shift amount, `size & 63`. -/
theorem shl_eq (s : Word) : (1#64 : Word) <<< (s &&& 63#64).toNat = 1#64 <<< (s.toNat % 64) := by
  rw [BitVec.toNat_and, show (63#64 : Word).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The code's `saturating_sub(1)`. -/
theorem satSub_eq (c : Word) : c - BinOp.ult.eval 0#64 c = satSubOne c := by
  unfold satSubOne
  by_cases h : c = 0#64
  · subst h; decide
  · have : BitVec.ult 0#64 c = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
      exact Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
    simp [BinOp.eval, this, h]

/-- `log2_ceil` when `saturating_sub(1)` is `0`. -/
theorem log_zero {c : Word} (h : c - BinOp.ult.eval 0#64 c = 0#64) :
    (0#64 : Word) = BitVec.ofNat 64 (log2CeilRust c) := by
  rw [log2CeilRust, ← satSub_eq, h, Model.sub_clz_eq_bitLength]
  rfl

/-- `log2_ceil` otherwise: `64` less the popcount of the smear's complement. -/
theorem log_pos (c : Word) :
    (64#64 : Word) - Model.popc (Model.smear (c - BinOp.ult.eval 0#64 c) ^^^ 18446744073709551615#64) =
      BitVec.ofNat 64 (log2CeilRust c) := by
  have hB := Model.bitLength_le_64 (satSubOne c)
  rw [satSub_eq, Model.smear_eq, Model.popc_eq hB, log2CeilRust, Model.sub_clz_eq_bitLength]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A store apart from a buffer of words keeps it. -/
theorem wordsAt_apart {M : MachineState} {P a v : Word} {l : List Word} (h : WordsAt M P l)
    (ha : l.length = 0 ∨ a.toNat + 8 ≤ P.toNat ∨ P.toNat + 8 * l.length ≤ a.toNat) :
    WordsAt (M.setMem a v) P l := by
  refine ⟨h.1, fun k hk => ?_⟩
  have h1 := h.1
  rw [MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e; rw [toNat_add_ofNat (by omega)] at this; omega]
  exact h.2 k hk

/-- **A store at index `j`** of a buffer of words. -/
theorem wordsAt_set {M : MachineState} {P a v : Word} {l : List Word} {j : Nat} (h : WordsAt M P l)
    (hj : j < l.length) (ha : a.toNat = P.toNat + 8 * j) : WordsAt (M.setMem a v) P (l.set j v) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun k hk => ?_⟩
  rw [List.length_set] at hk
  have h1 := h.1
  have ek : (P + BitVec.ofNat 64 (8 * k)).toNat = P.toNat + 8 * k := toNat_add_ofNat (by omega)
  by_cases e : k = j
  · subst e
    rw [List.getElem_set_self, show P + BitVec.ofNat 64 (8 * k) = a from BitVec.eq_of_toNat_eq (by rw [ek, ha]),
      MachineState.getMem_setMem_eq]
  · rw [List.getElem_set_ne (Ne.symm e), MachineState.getMem_setMem_ne fun e' => by
      have := congrArg BitVec.toNat e'; rw [ek, ha] at this; omega]
    exact h.2 k hk

/-- **The zeroed block** as `n` zero words. -/
theorem wordsAt_zero {M : MachineState} {P : Word} {n : Nat} (hP : P.toNat % 8 = 0) (hn : P.toNat + 8 * n < 2 ^ 64)
    (hz : ∀ k, k < n * 8 → M.getByte (P + BitVec.ofNat 64 k) = 0#8) : WordsAt M P (List.replicate n 0#64) := by
  refine ⟨by simpa using hn, fun j hj => ?_⟩
  rw [List.length_replicate] at hj
  rw [List.getElem_replicate]
  have e : (P + BitVec.ofNat 64 (8 * j)).toNat = P.toNat + 8 * j := toNat_add_ofNat (by omega)
  refine Layout.ColumnKappasVals.getMem_zero (by rw [e]; omega) fun k hk => ?_
  rw [show P + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 k = P + BitVec.ofNat 64 (8 * j + k) from
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by rw [e]; omega), e, toNat_add_ofNat (by omega)]; omega)]
  exact hz _ (by omega)

end Rv64mc.Proof.Multilinear.StackOffsetsW
