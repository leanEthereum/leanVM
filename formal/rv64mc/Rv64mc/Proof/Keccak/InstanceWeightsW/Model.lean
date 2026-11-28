/-
  Rv64mc.Proof.Keccak.InstanceWeightsW.Model

  `Model.instanceWeightsRust` as the code computes it: `powers` after the first `n` steps of its loop (`pw`, one
  more by `pw_succ`, `Model.instancePowersRust` at `23`), and each weight as `ESumBits`'s sum of the powers over
  `[0, 24)` at the bits of its `RMFE_EMBED` entry (`weight_eq`). The entries are the image's table's `u32`s
  (`embed_word32`: entry `k` is the `u32` at `D + 4 k` of the doublewords the link step names, `D` 8-byte aligned).

  ## Main definitions

  * `pw`

  ## Main results

  * `pw_succ`, `pw_length`, `pw_getD_succ`, `pw_getD_ne`, `weight_eq`, `weights_length`, `embed_word32`
-/

import Rv64mc.Spec.Field.ESumBits
import Rv64mc.Gen.Tmpl.Verifier.Keccak.InstanceWeights

namespace Rv64mc.Proof.Keccak.InstanceWeightsW

open RiscvZkvm.Rv64 LeanVM.Parameters

/-- `powers` after the first `n` steps of the code's loop: `[ONE; 24]` with `powers[b] = powers[b - 1] * s` for `b`
    in `1..n+1`. -/
def pw (s : E) (n : Nat) : List E :=
  (List.range' 1 n).foldl (fun p b => p.set b (p.getD (b - 1) 0 * s)) (List.replicate 24 1)

theorem pw_zero (s : E) : pw s 0 = List.replicate 24 1 := rfl

theorem pw_succ (s : E) (n : Nat) : pw s (n + 1) = (pw s n).set (n + 1) ((pw s n).getD n 0 * s) := by
  rw [pw, List.range'_concat, show 1 + 1 * n = n + 1 by omega, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  rfl

theorem pw_length (s : E) (n : Nat) : (pw s n).length = 24 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw_succ, List.length_set, ih]

theorem getD_set (l : List E) (i p : Nat) (x : E) :
    (l.set i x).getD p 0 = if i = p ∧ i < l.length then x else l.getD p 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : i = p
  · subst h1
    by_cases h2 : i < l.length <;> simp [h2]
  · simp [h1]

/-- The new power: entry `n + 1` after step `n + 1`. -/
theorem pw_getD_succ (s : E) {n : Nat} (hn : n + 1 < 24) : (pw s (n + 1)).getD (n + 1) 0 = (pw s n).getD n 0 * s := by
  rw [pw_succ, getD_set, pw_length, ite_eq_left ⟨rfl, hn⟩]

/-- The other entries are kept by a step. -/
theorem pw_getD_ne (s : E) {n k : Nat} (hk : k ≠ n + 1) : (pw s (n + 1)).getD k 0 = (pw s n).getD k 0 := by
  rw [pw_succ, getD_set, ite_eq_right fun h => hk h.1.symm]

theorem powers_eq (s : E) : Model.instancePowersRust s = pw s 23 := rfl

/-- **Weight `k`** is `ESumBits`'s sum over `[0, 24)` of the powers at entry `k`'s bits. -/
theorem weight_eq (s : E) {k : Nat} (hk : k < 16) :
    (Model.instanceWeightsRust s).getD k 0 =
      Spec.Field.ESumBits.sumBits (Model.rmfeEmbedRust.getD k 0) (pw s 23) 0 24 := by
  have hl : k < Model.rmfeEmbedRust.length := by simp [Model.rmfeEmbedRust]; omega
  rw [Model.instanceWeightsRust, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    Option.map_some, Option.getD_some, Spec.Field.ESumBits.sumBits, List.range_eq_range', powers_eq,
    List.getD_eq_getElem _ _ hl]

theorem weights_length (s : E) : (Model.instanceWeightsRust s).length = 16 := by
  simp [Model.instanceWeightsRust, Model.rmfeEmbedRust]

/-- The table's `u32`s are `RMFE_EMBED`'s. -/
theorem words32_eq : ∀ k, k < 16 →
    extractWord32 (Gen.Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words.getD (k / 2) 0) (k % 2) =
      Model.rmfeEmbedRust.getD k 0 := by decide

/-- **Entry `k` of the table**: the `u32` at `D + 4 k`, where the table's doublewords are at `D`, 8-byte aligned. -/
theorem embed_word32 {M : MachineState} {D : Word} (hD : D.toNat % 8 = 0)
    (hw : ∀ k, k < 8 → M.getMem (D + BitVec.ofNat 64 (8 * k)) =
      Gen.Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words.getD k 0)
    {k : Nat} (hk : k < 16) {x : Word} (hx : x.toNat = D.toNat + 4 * k) :
    M.getWord32 x = Model.rmfeEmbedRust.getD k 0 := by
  have ha : alignToDword x = D + BitVec.ofNat 64 (8 * (k / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_alignToDword, hx, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hb : byteOffset x / 4 = k % 2 := by
    unfold byteOffset
    rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hx]
    omega
  rw [MachineState.getWord32, ha, hb, hw _ (by omega), words32_eq k hk]

end Rv64mc.Proof.Keccak.InstanceWeightsW
