/-
  LeanVM.Guest.B1.Exact.VkExact

  `verify_keccak`'s and `keccak_layer`'s paths are exact on every memory they hold on.
-/

module

public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.B1.KeccakGkr.VkCJ
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.Value.Bits

/-!
# `verify_keccak`'s own hints

(`keccak_layer`'s honest path is exact by `layer_obl`, its inlined `grind_check`'s windows being the word's.)
`verify_keccak`'s one computed hint, the bits of `y` (`vkBitsA`), is pinned by squaring each bit and rebuilding
`g^y` from them (`vkBitsT`): on a path that holds, the bits are Boolean and their factors' product is the hint's word,
so it is exact (`bitsExp_exact_of_prod`); its other computed hints are pinned by the next atom (`vk_pinned`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `verify_keccak`'s one computed hint: the bits of `y = τ - 4`, the exponent of `pack_g`. -/
def vkBitsA : Atom := .hint (.bitsExp (.n (val% «verify_keccak» "pack_g")) 5 (.stack [.n (val% «verify_keccak» "y_bits[0]"), .n (val% «verify_keccak» "y_bits[1]"), .n (val% «verify_keccak» "y_bits[2]"), .n (val% «verify_keccak» "y_bits[3]"), .n (val% «verify_keccak» "y_bits[4]")]))

theorem vk_pinned : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ [vkBitsA])) pinsInverse
    (fn% «verify_keccak»).body = true := by
  decide +kernel

theorem vkBits_mem {s : Stmt} (h : s ∈ vkBitsT) : s ∈ vkPre := by
  simp only [vkPre, vkHeadT, List.mem_append, h, or_true, true_or]

private theorem word3' : word 3 0 = gen ^ 2 ^ 0 + 1 := by
  rw [word_eOfNat, show (3 : ℕ) = 2 ^ 1 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one,
    ← word_eOfNat, word_two_pow (by decide)]; simp

private theorem word5' : word 5 0 = gen ^ 2 ^ 1 + 1 := by
  rw [word_eOfNat, show (5 : ℕ) = 2 ^ 2 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one,
    ← word_eOfNat, word_two_pow (by decide)]; norm_num

private theorem word17' : word 17 0 = gen ^ 2 ^ 2 + 1 := by
  rw [word_eOfNat, show (17 : ℕ) = 2 ^ 4 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one,
    ← word_eOfNat, word_two_pow (by decide)]; norm_num

/-- The rebuilt word of `vkBitsT`: the low bits' factors times the eighth power of the high bits'. -/
theorem vkBits_prod {b : ℕ → E} (h3 : b 3 * b 3 = b 3) (h4 : b 4 * b 4 = b 4) {x34 x48 : E}
    (e34 : x34 = (1 + b 3 * (gen ^ 2 ^ 0 + 1)) * (1 + b 4 * (gen ^ 2 ^ 1 + 1)))
    (e48 : x48 = (1 + b 0 * (gen ^ 2 ^ 0 + 1)) * (1 + b 1 * (gen ^ 2 ^ 1 + 1)) * (1 + b 2 * (gen ^ 2 ^ 2 + 1))) :
    x34 * x34 * (x34 * x34) * (x34 * x34 * (x34 * x34)) * x48 =
      ∏ j ∈ Finset.range 5, (1 + b j * (gen ^ 2 ^ j + 1)) := by
  have e8 : x34 * x34 * (x34 * x34) * (x34 * x34 * (x34 * x34)) =
      (1 + b 3 * (gen ^ 2 ^ 3 + 1)) * (1 + b 4 * (gen ^ 2 ^ 4 + 1)) := by
    have e : x34 * x34 * (x34 * x34) * (x34 * x34 * (x34 * x34)) = ((x34 ^ 2) ^ 2) ^ 2 := by ring
    rw [e, e34, mul_pow, mul_pow, mul_pow, bitFactor_pow8 h3 0, bitFactor_pow8 h4 1]
  rw [e8, e48, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one, mul_comm]
  simp only [mul_assoc]

/-- On a path of `verify_keccak` that holds, the atoms of `vkBitsT` hold. -/
theorem vkBits_pathHolds {rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «verify_keccak»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    ∀ s ∈ vkBitsT, ∀ a, s = .atom a → a.Holds rd σ := by
  rw [vk_body, vkT_pre, walk_flat σ _ vkPre vkPre_kernel.1 (vkPre_disp σ), Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  rintro s hs a rfl
  exact hes (.atom a) (List.mem_flatMap.mpr ⟨_, vkBits_mem hs, by simp [flEvs, Main.slEvs]⟩)

/-- **`verify_keccak`'s paths are exact.** -/
theorem vk_pathExact : PathExactFn (fn% «verify_keccak») := by
  refine pathExact_of_sites vk_pinned fun rd σ es vs hw hes a ha _ => ?_
  rw [List.mem_singleton] at ha
  subst ha
  have H := vkBits_pathHolds hw hes
  simp only [vkBitsT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, Stmt.atom.injEq, forall_eq',
    forall_eq, Atom.Holds] at H
  obtain ⟨-, -, -, s0, s1, s2, s3, s4, c9, c10, m11, a12, c13, c14, m15, a16, m17, c18, c19, m20, a21, c22, c23,
    m24, a25, m26, c27, c28, m29, a30, m31, m32, m33, m34, m35, q⟩ := H
  have hb : ∀ j < 5, σ (.n ((val% «verify_keccak» "y_bits[0]") + j)) * σ (.n ((val% «verify_keccak» "y_bits[0]") + j)) = σ (.n ((val% «verify_keccak» "y_bits[0]") + j)) := by
    intro j hj
    interval_cases j
    · exact s0.symm
    · exact s1.symm
    · exact s2.symm
    · exact s3.symm
    · exact s4.symm
  refine bitsExp_exact_of_prod (fun j => σ (.n ((val% «verify_keccak» "y_bits[0]") + j))) rfl hb ?_
  have h20 : σ (.n (val% «verify_keccak» "pack_g")) = σ (.n (val% «verify_keccak» "s11#3")) :=
    (e_add_eq_zero_iff.mp q).symm
  rw [h20, m35, m34, m33, m32]
  exact vkBits_prod (b := fun j => σ (.n ((val% «verify_keccak» "y_bits[0]") + j))) s3.symm s4.symm
    (by rw [m17, a12, a16, m11, m15, c9, c10, c13, c14, word_one, word3', word5'])
    (by rw [m31, a30, m29, c28, c27, m26, a25, m24, c23, c22, a21, m20, c19, c18, word_one, word3', word5', word17'])

end
end LeanVM.Guest.B1.VerifySub
