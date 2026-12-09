/-
  LeanVM.Guest.B1.KeccakGkr.VkPSlices

  `verify_keccak`'s slices on its honest valuation, placed: read at the cursor past the opening's
  rounds, stored at `slices`.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkPOpen
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.GetD

/-!
# `verify_keccak`'s slices, placed

On an honest run `D`, a placement `P` and a memory holding the placed words: the cursor `688` the
slot's plain rounds return is where the stream holds the slices (`xs_ms`), so each of the 64 reads
is the slice the store after it writes at `slices` (`slE`); the last permutation's token `929` is
the oracle's, `P.tok` (`slices_ok`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL)

@[expose] public section

namespace VkData

/-- The slices' loads: each read at the cursor, then stored. -/
theorem ldsOf_slices : ldsOf (slicesT (.n 688) (.n 8) 61 687 690) =
    (List.range 64).flatMap fun z ↦
      [((.n (slB 690 z), .n 688, z) : V × V × ℕ), (.n (slB 690 z), .n 8, z)] := by
  decide +kernel

variable {D : VkData} {P : VkPlace} {rd : Reader}

/-- **The slices**: their loads read placed words, each store the slice it read, and the last
permutation returns the token `P.tok`. -/
theorem slices_ok (h : D.Ok) (_hf : rd.free = true) (hm : MemL rd (D.VL P)) (_hd : D.HeadOk P rd)
    (_op : D.OpenOk P rd) : D.SlicesOk P rd := by
  have hτ1 := h.1
  have hS := vkSt_read
  have hxl := xs_length h
  have hsl : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
  -- the cursor
  have e688 : D.val P rd (.n 688) = ptr (P.curE + D.lcur 12 + 2 * (D.τ + 6)) := by
    rw [(val_call (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))) (v := .n 688) (by simp)).trans (orc_688 D P), ptr_gen_pow,
      show P.curE + D.lcur 12 + 8 + 2 * (D.τ - 4) + 12 = P.curE + D.lcur 12 + 2 * (D.τ + 6) by omega]
  have hp : D.val P rd (.n 688) = ptr P.curE * gen ^ (D.lcur 12 + 2 * (D.τ + 6)) := by
    rw [e688, ptr_gen_pow, Nat.add_assoc]
  have hl : ∀ z < 64, D.lcur 12 + 2 * (D.τ + 6) + z < D.xs.length := fun z hz ↦ by
    rw [hxl]; omega
  have hsR := (xs_ms h (memL_entry hm mem_xs)).2
  -- each read is the slice
  have ev : ∀ z < 64, D.val P rd (.n (slB 690 z)) = D.slices.getD z 0 := by
    intro z hz
    have hmem := ldsOf_mem (q := (.n (slB 690 z), .n 688, z)) (by
      rw [ldsOf_slices]
      exact List.mem_flatMap.mpr ⟨z, List.mem_range.mpr hz, List.mem_cons_self ..⟩)
    have hg : Good rd vkSt (D.orc P) (D.val P rd) (.load (.n (slB 690 z)) (.n 688) z) :=
      val_good (mem_vkT_slices hmem) rfl
    rw [val_read hm hg (not_st hS rfl) mem_xs hp (hl z hz)]
    have h1 := ldAt_load hm (ldAt_of (σ := D.val P rd) mem_xs hp (hl z hz))
    have h2 : LoadHolds rd (D.val P rd (.n 688)) z (D.slices.getD z 0) := by
      rw [e688, List.getD_eq_getElem _ _ (by omega)]
      exact hsR z (by omega)
    exact loadHolds_unique h1 h2
  have hp8 : D.val P rd (.n 8) = ptr P.slE * gen ^ 0 := by rw [val_8, pow_zero, mul_one]
  refine ⟨loadsOk_of ?_, ?_⟩
  · rw [ldsOf_slices]
    intro q hq
    obtain ⟨z, hz, hq⟩ := List.mem_flatMap.mp hq
    have hz := List.mem_range.mp hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only
    · exact ldGood_read mem_xs hp (hl z hz) (not_st hS rfl)
    · exact ldGood_store mem_slices hp8 (by rw [hsl]; omega) (by rw [zero_add]; exact ev z hz)
  · -- the last permutation's token
    have hmem : permA (permIns 4 (slCells 690 15) 61) (.n (slTok 687 690 15)) [.n 927, .n 928, .n 929] ∈
        slicesT (.n 688) (.n 8) 61 687 690 :=
      List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨15, List.mem_range.mpr (by norm_num), rfl⟩,
        List.mem_append_right _ (List.mem_singleton_self _)⟩
    obtain ⟨-, -, k⟩ := val_good (D := D) (P := P) (rd := rd) (mem_vkT_slices hmem) rfl
    exact (k (.n 929) (by simp)).trans (orc_929 D P)

end VkData

end
end LeanVM.Guest.B1.VerifySub
