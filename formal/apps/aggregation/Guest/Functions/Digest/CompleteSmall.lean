/-
  Guest.Functions.Digest.CompleteSmall

  Completeness of the small digest functions: a meaning (and the memory an honest run reads) gives
  the core IR relation.
-/

module

import Guest.Functions.Digest.Range
import Guest.Functions.Common.Vc
public import Guest.Data.NameStrings
public import Guest.Functions.Digest.Interface
import Guest.Vc
import Guest.Value.Bits
import Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# Small functions, completely

* `rc_holds'`: on a memory defined below `2^16` (`MemFilled`), a range check of `g^k` against
  `g^K`, `k ≤ K < 2^16`, holds;
* `list_split_complete'`: `list_split` is complete on a memory defined below `2^20`.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest.Value.Keccak LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters

@[expose] public section

variable {rd : Reader}

/-- A word at `g^i`, `i` below the bound a memory is defined below. -/
theorem memOK_load {n : ℕ} (hm : MemFilled rd n) {i : ℕ} (hi : i < n) :
    ∃ w, LoadHolds rd (ofK (addressOfIndex i)) 0 w := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hm i hi)
  refine ⟨w, (isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  simp only [limb_ofK, Fin.isValue, addressOfIndex, pow_zero, mul_one]
  simpa [addressOfIndex] using hw

/-- **A range check of `g^k` against `g^K` holds** on a memory defined below `2^16`, `k ≤ K < 2^16`,
its witness `g^(K - k)`. -/
theorem rc_holds' (hm : MemFilled rd (2 ^ 16)) {k K : ℕ} (hk : k ≤ K) (hK : K < 2 ^ 16) :
    ∃ t1 t2, LoadHolds rd (gen ^ k) 0 t1 ∧ gen ^ K = gen ^ k * gen ^ (K - k) ∧
      LoadHolds rd (gen ^ (K - k)) 0 t2 := by
  obtain ⟨t1, h1⟩ : ∃ w, LoadHolds rd (gen ^ k) 0 w := by
    rw [gen_pow_eq_ofK]; exact memOK_load hm (show k < 2 ^ 16 by omega)
  obtain ⟨t2, h2⟩ : ∃ w, LoadHolds rd (gen ^ (K - k)) 0 w := by
    rw [gen_pow_eq_ofK]; exact memOK_load hm (show K - k < 2 ^ 16 by omega)
  exact ⟨t1, t2, h1, by rw [← pow_add]; congr 1; omega, h2⟩

/-- **`list_split` is complete** on a memory defined below `2^20`. -/
theorem list_split_complete' (rd : Reader) (hm : MemFilled rd (2 ^ 20)) (args rets : List E)
    (h : MeaningListSplitC args rets) : coreProgram.Rel rd fn_idx% «list_split» args rets := by
  revert h
  rw [rel_iff_fnSem find_list_split]
  rcases args with _ | ⟨ng, _ | ⟨_, _⟩⟩ <;> vc [] <;> try exact False.elim
  rintro ⟨a, ha, b, hb, c, hc, rfl, rfl⟩
  have hm16 : MemFilled rd (2 ^ 16) := fun i hi => hm i (lt_of_lt_of_le hi (by norm_num))
  obtain ⟨t1, t2, h1, e1, h2⟩ := rc_holds' hm16 (K := 16) (Nat.le_of_lt_succ hc) (by norm_num)
  obtain ⟨t5, t6, h5, e3, h6⟩ := rc_holds' hm16 (K := 7) (Nat.le_of_lt_succ hb) (by norm_num)
  obtain ⟨t3, h3⟩ : ∃ w, LoadHolds rd (gen ^ a) 0 w := gen_pow_eq_ofK a ▸ memOK_load hm ha
  refine ⟨_, _, _, h1, by rw [word_g16, e1], _, h2, _, _, _, h5, by rw [word_g7, e3], _, h6, _, _,
    h3, e_add_eq_zero_iff.mpr ?_, rfl⟩
  rw [claimBig, claimGroup]
  ring

end
end LeanVM.Guest.Functions.Digest
