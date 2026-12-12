/-
  LeanVM.Guest.B1.Exact.VkExact

  `verify_keccak`'s paths are exact on every memory they hold on.
-/

module

public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.B1.KeccakGkr.VkT
import LeanVM.Guest.B1.KeccakGkr.VkBody
public import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.KernelLit
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.FieldBits
public import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`'s own hints

`verify_keccak`'s one computed hint, the bits of `y` (`vkBitsA`), is pinned by squaring each bit and rebuilding
`g^y` from them (`vkBitsT`): on a path that holds, the bits are Boolean and their factors' product is the hint's word,
so it is exact (`bitsExp_exact_of_prod`); its other computed hints are pinned by their context (`vk_pinned`, `pinsAll`) but `committed`'s top limb (`vkTopA`), whose cells only the first layer's permutation reads: `vk_pathExact` takes it exact. The body
is flat but its return (`vkT_pre`), so a path walks every statement of `vkPre`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen eOfNat)

@[expose] public section

/-- The inputs' check but the return. -/
def vkFinPre : List Stmt := vkFinT.dropLast

/-- The returned values. -/
def vkVs : List V := [.n (vkE + 7), .n (vkE + 10), .n (vkE + 11)]

/-- The body but its return. -/
def vkPre : List Stmt :=
  vkHeadT ⧺ vkFirstT ⧺ vkStepsT ⧺ vkOpenT ⧺ slicesT (.n 724) (.n 8) (.n 723) 726 ⧺
    challengeT (.n (slP 726 15)) (.n (slP 726 15 + 1)) (slP 726 15 + 13) ⧺ vkFinPre

open LeanVM.Guest.KernelLit in
kernel_rfl vkFinT_pre : vkFinT = vkFinPre ⧺ [.ret vkVs]

theorem vkT_pre : vkT = vkPre ⧺ [.ret vkVs] := by
  rw [vkT, vkPre, vkFinT_pre]; simp only [List.append_assoc]

/-- Not a dispatch. -/
def vkNoDispB : Stmt → Bool
  | .dispatch .. => false
  | _ => true

theorem vkPre_flat : vkPre.all Stmt.flat = true ∧ vkPre.all vkNoDispB = true := by
  decide +kernel

theorem vkPre_disp (σ : Val) : ∀ s ∈ vkPre, DispOk σ s := by
  intro s hs
  have h := List.all_eq_true.mp vkPre_flat.2 s hs
  cases s with
  | dispatch x fs args rets => simp [vkNoDispB] at h
  | _ => trivial

theorem word3 : word 3 0 = gen ^ 2 ^ 0 + 1 := by
  rw [word_eOfNat, show (3 : ℕ) = 2 ^ 1 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one,
    ← word_eOfNat, word_two_pow (by decide)]; simp

theorem word5 : word 5 0 = gen ^ 2 ^ 1 + 1 := by
  rw [word_eOfNat, show (5 : ℕ) = 2 ^ 2 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one,
    ← word_eOfNat, word_two_pow (by decide)]; norm_num

theorem word17 : word 17 0 = gen ^ 2 ^ 2 + 1 := by
  rw [word_eOfNat, show (17 : ℕ) = 2 ^ 4 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one,
    ← word_eOfNat, word_two_pow (by decide)]; norm_num

/-- `verify_keccak`'s one computed hint: the bits of `y = τ - 3`. -/
def vkBitsA : Atom := .hint (.bitsExp (.n 13) 5 (.stack [.n 14, .n 15, .n 16, .n 17, .n 18]))

/-- The top limb of `committed`'s `fs_pack`: its cells go to the first layer, whose permutation reads them, so
no atom of the body pins it. -/
def vkTopA : Atom := .hint (.limbs (.n 85) [.n 86])

theorem vk_pinned : Stmt.blockPinOk (fun a => isComputed a && !decide (a ∈ [vkBitsA, vkTopA])) pinsAll []
    (fn% «verify_keccak»).body = true := by
  decide +kernel

theorem vkBits_mem {s : Stmt} (h : s ∈ vkBitsT) : s ∈ vkPre := by
  unfold vkPre vkHeadT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))))))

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
  rw [vk_body, vkT_pre, walk_flat σ _ vkPre vkPre_flat.1 (vkPre_disp σ), Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  rintro s hs a rfl
  exact hes (.atom a) (List.mem_flatMap.mpr ⟨_, vkBits_mem hs, by simp [flEvs, Main.slEvs]⟩)

/-- **`verify_keccak`'s paths are exact** where `committed`'s top limb is. -/
theorem vk_pathExact (rd : Reader) (σ : Val) (es : List Ev) (vs : List V)
    (hw : walk σ (fn% «verify_keccak»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ)
    (htop : vkTopA.Exact rd σ) : ∀ e ∈ es, e.Exact rd σ := by
  refine exact_of_pins_sites vk_pinned hw hes fun a ha _ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  swap
  · exact htop
  have H := vkBits_pathHolds hw hes
  simp only [vkBitsT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, Stmt.atom.injEq, forall_eq',
    forall_eq, Atom.Holds] at H
  obtain ⟨-, m12, c13, m14, -, s0, s1, s2, s3, s4, c20, c21, m22, a23, c24, c25, m26, a27, m28, c29, c30, m31, a32,
    c33, c34, m35, a36, m37, c38, c39, m40, a41, m42, m43, m44, m45, m46, c47, m48, q⟩ := H
  have hb : ∀ j < 5, σ (.n (14 + j)) * σ (.n (14 + j)) = σ (.n (14 + j)) := by
    intro j hj
    interval_cases j
    · exact s0.symm
    · exact s1.symm
    · exact s2.symm
    · exact s3.symm
    · exact s4.symm
  refine bitsExp_exact_of_prod (fun j => σ (.n (14 + j))) rfl hb ?_
  have h14 : σ (.n 13) = σ (.n 45) := by
    rw [m14, e_add_eq_zero_iff.mp q, m48, c13, c47]
  rw [h14, m46, m45, m44, m43]
  exact vkBits_prod (b := fun j => σ (.n (14 + j))) s3.symm s4.symm
    (by rw [m28, a23, a27, m22, m26, c20, c21, c24, c25, word_one, word3, word5])
    (by rw [m42, a41, m40, c39, c38, m37, a36, m35, c34, c33, a32, m31, c30, c29, word_one, word3, word5, word17])

end
end LeanVM.Guest.B1.VerifySub
