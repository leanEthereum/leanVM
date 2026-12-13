/-
  Guest.Functions.Bits.Log2PlacedAll

  The deployed specializations of `log2_ceil_in_the_exponent` (floors `0` and `16`), placed and
  bounded, and their `CompleteAtD` / `CompleteAtDTB` forms.
-/

module

public import Guest.Functions.Bits.Log2Placed
public import Guest.Data.NameStrings
import Mathlib.Tactic.NormNum

/-!
# `log2_ceil_in_the_exponent__L{0,16}_L34`, placed

For `6 ≤ κ`, `N < 2^34` and `L = max fl (log2Ceil N) < 34`: on `g^N` and the exponent table
(`log2Lin sqE`), `log2_ceil_in_the_exponent__L{fl}_L34` returns `g^L` within
`fs name + 2 · fs fn_idx% «assert_small_g_power»` words by a tree exact on the memory
(`log2_L0_completeAtBE`, `log2_L16_completeAtBE`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory Common.Parameters
open Common.Parameters
open Common.Parameters (gen)
open Common (log2Ceil)
open Common.Parameters (gen)
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem loop_lce_L0 : coreProgram.loop fn_idx% «log2_ceil_in_the_exponent__L0_L34» = false := by
  rw [Program.loop_of_find? find_lce_L0]; decide +kernel

theorem loop_lce_L16 : coreProgram.loop fn_idx% «log2_ceil_in_the_exponent__L16_L34» = false := by
  rw [Program.loop_of_find? find_lce_L16]; decide +kernel

/-- **`log2_ceil_in_the_exponent__L0_L34`, placed, bounded and exact.** -/
theorem log2_L0_completeAtBE (κ : ℕ) (hκ6 : 6 ≤ κ) (N sqE : ℕ) (hN : N < 2 ^ 34)
    (hL : max 0 (log2Ceil N) < 34) :
    CompleteAtDTBR fs cert κ fn_idx% «log2_ceil_in_the_exponent__L0_L34» (log2Lin sqE)
      [gen ^ N, ofK (Common.Parameters.addressOfIndex sqE)] (Returns [gen ^ max 0 (log2Ceil N)])
      (fun rd t => t.Every (ExactAt coreProgram rd))
      (fs fn_idx% «log2_ceil_in_the_exponent__L0_L34» + 2 * fs fn_idx% «assert_small_g_power») :=
  lce_completeAtBE 0 (by norm_num) find_lce_L0 rfl log2_ceil_in_the_exponent_L0_L34_body loop_lce_L0
      κ hκ6 N sqE hN hL

/-- **`log2_ceil_in_the_exponent__L16_L34`, placed, bounded and exact.** -/
theorem log2_L16_completeAtBE (κ : ℕ) (hκ6 : 6 ≤ κ) (N sqE : ℕ) (hN : N < 2 ^ 34)
    (hL : max 16 (log2Ceil N) < 34) :
    CompleteAtDTBR fs cert κ fn_idx% «log2_ceil_in_the_exponent__L16_L34» (log2Lin sqE)
      [gen ^ N, ofK (Common.Parameters.addressOfIndex sqE)] (Returns [gen ^ max 16 (log2Ceil N)])
      (fun rd t => t.Every (ExactAt coreProgram rd))
      (fs fn_idx% «log2_ceil_in_the_exponent__L16_L34» + 2 * fs fn_idx% «assert_small_g_power») :=
  lce_completeAtBE 16 (by norm_num) find_lce_L16 rfl log2_ceil_in_the_exponent_L16_L34_body
      loop_lce_L16 κ hκ6 N sqE hN hL

end
end LeanVM.Guest.Functions
