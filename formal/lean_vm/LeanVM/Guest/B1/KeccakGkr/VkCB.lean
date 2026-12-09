/-
  LeanVM.Guest.B1.KeccakGkr.VkCB

  `verify_keccak`'s first claim record, completely.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCA
public import LeanVM.Guest.B1.KeccakGkr.VkCCK.Steps
import LeanVM.Guest.B1.KeccakGkr.VkFirst
import LeanVM.Guest.B1.KeccakGkr.VkIn
import LeanVM.Guest.B1.KeccakGkr.PackLoop
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The first claim's record, completely

`vkFirst_complete`: on a valuation satisfying the equations of `vkFirstT`, with the instance
coordinates `inst` at `chi`, the output word's coordinates `wp` at `r_word`, the output words `outs`
at `output_words` and the two equality trees' levels at `mu_tree` and `word_tree` in memory, the
record's words are computed (the point `chi·g^4`, the word table's pointer `word_tree·g^62`, the
value of `keccakFirstClaim`), and the section holds once the record's stores do: `κ = 1`, the point,
the instance weights `eqKernel (inst.take 4)`, the word table's pointer, the value.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

/-- The word table's pointer in the record: `word_tree·g^62`. -/
abbrev vkW : ℕ := eqtreeS (val% «verify_keccak» "word_tree" + 1) 6

/-- The first value of the instance weights' copies. -/
abbrev vkMuB : ℕ := eqtreeS (val% «verify_keccak» "mu_tree" + 1) 4

/-- **The first claim's record, completely.** -/
theorem vkFirst_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ vkFirstT, GoodS rd vkSt w σ s)
    (inst wp outs : List E) (hinst : 4 ≤ inst.length)
    (hchi : ∀ t < 4, LoadHolds rd (σ (.n (val% «verify_keccak» "chi"))) t (inst.getD t 0))
    (hmu : ∀ t, 1 ≤ t → t ≤ 4 → ∀ i < 2 ^ t, LoadHolds rd (σ (.n (val% «verify_keccak» "mu_tree")))
      (2 ^ t - 2 + i) ((eqKernel ((inst.take 4).take t)).getD i 0))
    (hwpl : wp.length = 6) (hwp : ReadsAt rd (σ (.n (val% «verify_keccak» "r_word"))) wp)
    (hwt : ∀ t, 1 ≤ t → t ≤ 6 → ∀ i < 2 ^ t, LoadHolds rd (σ (.n (val% «verify_keccak» "word_tree")))
      (2 ^ t - 2 + i) ((eqKernel (wp.take t)).getD i 0))
    (houts : outs.length = keccakOutputWords)
    (hol : ReadsAt rd (σ (.n (val% «verify_keccak» "output_words"))) outs) :
    σ (.n (val% «verify_keccak» "s22#0" + 2)) = σ (.n (val% «verify_keccak» "chi")) * gen ^ 4 ∧
      σ (.n (vkW + 1)) = σ (.n (val% «verify_keccak» "word_tree")) * gen ^ 62 ∧
      σ (.n (pairsDotV (val% «verify_keccak» "output@1~0") 34)) = (keccakFirstClaim inst wp outs).value ∧
      ∀ {next : Prop} {kret : List E → Prop},
        LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 1 1 →
        LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 2 (σ (.n (val% «verify_keccak» "chi")) * gen ^ 4) →
        (∀ i < 16, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (6 + i)
          ((eqKernel (inst.take 4)).getD i 0)) →
        LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 3
          (σ (.n (val% «verify_keccak» "word_tree")) * gen ^ 62) →
        LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 0 (keccakFirstClaim inst wp outs).value →
        next → Stmt.HoldsList C rd σ vkFirstT next kret := by
  obtain ⟨k1, k2, k3, k4⟩ := vkFirst_ker
  have hS : ∀ a ∈ vkFirstReads, a ∉ vkSt := not_mem_of_noneIn k1
  have gA : ∀ a, Stmt.atom a ∈ vkFirstT → Good rd vkSt w σ a := fun a h ↦ hg _ h
  -- the record's head
  have c0 := gA (.const (.n (val% «verify_keccak» "s22#0")) (word 1 0)) (by unfold vkFirstT; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp))))))))
  have c1 := gA (.const (.n (val% «verify_keccak» "s22#0" + 1)) (word 16 0)) (by unfold vkFirstT; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp))))))))
  have m2 := mulG (by norm_num) (by norm_num) (gA (.mul (.n (val% «verify_keccak» "s22#0" + 2))
    (.n (val% «verify_keccak» "chi")) (.n (val% «verify_keccak» "s22#0" + 1))) (by unfold vkFirstT; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp)))))))))
  simp only [Good] at c0 c1
  have e2 : σ (.n (val% «verify_keccak» "s22#0" + 2)) = σ (.n (val% «verify_keccak» "chi")) * gen ^ 4 := by
    rw [m2, c1, word_16]
  -- the word table's pointer
  have cW := gA (.const (.n vkW) (word 4611686018427387904 0)) (by unfold vkFirstT; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))
  have mW := mulG (by simp only [vkW, eqtreeS]; norm_num) (by simp only [vkW, eqtreeS]; norm_num) (gA (.mul (.n (vkW + 1))
    (.n (val% «verify_keccak» "word_tree")) (.n vkW)) (by unfold vkFirstT; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))))
  simp only [Good] at cW
  have eW : σ (.n (vkW + 1)) = σ (.n (val% «verify_keccak» "word_tree")) * gen ^ 62 := by
    rw [mW, cW, word_g62]
  -- the dot product
  have gPD : ∀ s ∈ vkFirstPD, GoodS rd vkSt w σ s := fun s hs ↦ hg s (by
    unfold vkFirstT; exact List.mem_append_left _ (List.mem_append_right _ hs))
  have hw62 : ∀ k < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "word_tree"))) (62 + k)
      ((eqKernel wp).getD k 0) := fun k hk ↦ by
    have := hwt 6 (by norm_num) le_rfl k (by norm_num; omega)
    rwa [show wp.take 6 = wp by rw [← hwpl]; exact List.take_length] at this
  have HPD : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ vkFirstPD next kret :=
    fun hn ↦ loads_complete k2 hσ gPD k3 k4
      (fun q hq off h1 h2 ↦ by
        simp only [vkFirstPs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simp only at h1 h2 ⊢
          exact ⟨_, by rw [show off = 62 + (off - 62) by omega]; exact hw62 (off - 62) (by omega)⟩
        · simp only at h2 ⊢
          exact ⟨_, hol off (by rw [houts]; exact h2)⟩) hn
  have hO : keccakOutputWords = 34 := rfl
  obtain ⟨hdot, -⟩ := pairsDotT_holds (C := C) (p := .n (val% «verify_keccak» "word_tree"))
    (q := .n (val% «verify_keccak» "output_words")) (offs := consecOffs 62 0 34)
    (b := val% «verify_keccak» "output@1~0") (P := fun k ↦ (eqKernel wp).getD k 0)
    (Q := fun k ↦ outs.getD k 0) (fun k hk v hv ↦ by
      simp only [consecOffs, List.length_map, List.length_range] at hk
      rw [consecOffs_getD hk] at hv
      exact loadHolds_unique hv (hw62 k (by omega)))
    (fun k hk v hv ↦ by
      simp only [consecOffs, List.length_map, List.length_range] at hk
      rw [consecOffs_getD hk, zero_add] at hv
      rw [List.getD_eq_getElem _ _ (by rw [houts]; exact hk)]
      exact loadHolds_unique hv (hol k (by rw [houts]; exact hk)))
    (by simp [consecOffs]) (HPD (next := True) (kret := fun _ ↦ True) trivial)
  simp only [consecOffs, List.length_map, List.length_range] at hdot
  have ev : σ (.n (pairsDotV (val% «verify_keccak» "output@1~0") 34)) = (keccakFirstClaim inst wp outs).value := by
    rw [hdot]
    simp only [keccakFirstClaim]
    rw [dot_eq _ _ (by simp [eqKernel_length, hwpl, houts, hO])]
    simp only [List.length_take, eqKernel_length, hwpl, hO, show min 34 (2 ^ 6) = 34 from rfl]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [List.getD_eq_getElem?_getD, Finset.mem_range.1 hk]
  refine ⟨e2, eW, ev, fun {next kret} s1 s2 s6 s3 s0 hn ↦ ?_⟩
  -- the equality trees
  have hmu4 : (inst.take 4).length = 4 := by simp; omega
  have E1 := fun {next : Prop} {kret : List E → Prop} (hn : next) ↦ eqtree_complete (C := C) (next := next) (kret := kret) (by norm_num) (fun s hs ↦ hg s (by
      unfold vkFirstT
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))))))
    (fun a ha ↦ hS a (by simp only [vkFirstReads, List.mem_append]; exact Or.inl (Or.inl (Or.inl ha))))
    hmu4 (fun t ht ↦ by
      have e : (inst.take 4).getD t 0 = inst.getD t 0 := by
        simp [List.getD_eq_getElem?_getD, ht]
      rw [zero_add, e]
      exact hchi t ht) hmu hn
  have E2 := fun {next : Prop} {kret : List E → Prop} (hn : next) ↦ eqtree_complete (C := C) (next := next) (kret := kret) (by norm_num) (fun s hs ↦ hg s (by
      unfold vkFirstT
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))))
    (fun a ha ↦ hS a (by simp only [vkFirstReads, List.mem_append]; exact Or.inl (Or.inr ha)))
    hwpl (fun t ht ↦ by
      rw [zero_add, List.getD_eq_getElem _ _ (by omega)]
      exact hwp t (by omega)) hwt hn
  -- the copies of the instance weights
  have hcopy : ∀ i < 16, σ (.n (vkMuB + i)) = (eqKernel (inst.take 4)).getD i 0 := by
    intro i hi
    have g := gA (.load (.n (vkMuB + i)) (.n (val% «verify_keccak» "mu_tree")) (14 + i)) (by
      unfold vkFirstT
      simp only [List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
      simp only [copyWordsT, List.mem_flatten, List.mem_map, List.mem_range]
      exact ⟨_, ⟨i, hi, rfl⟩, by simp⟩)
    have h := hmu 4 (by norm_num) le_rfl i (by norm_num; omega)
    rw [List.take_take, min_self] at h
    exact load_val g (hS _ (by
      simp only [vkFirstReads, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)))) h
  have hmu14 : ∀ i < 16, LoadHolds rd (σ (.n (val% «verify_keccak» "mu_tree"))) (14 + i)
      ((eqKernel (inst.take 4)).getD i 0) := fun i hi ↦ by
    have h := hmu 4 (by norm_num) le_rfl i (by norm_num; omega)
    rwa [List.take_take, min_self] at h
  -- the whole record
  rw [vkFirstT]
  simp only [holdsList_append]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨trivial, c0, by rw [c0, word_one]; exact s1, c1, m2, by rw [e2]; exact s2, trivial, E1 ?_⟩
  rw [copyWordsT, holdsList_range_flatten _ _ (fun _ ↦ rfl)]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
    rw [hcopy i hi]
    exact ⟨hmu14 i hi, s6 i hi⟩
  refine ⟨trivial, E2 ?_⟩
  refine ⟨cW, mW, by rw [eW]; exact s3, HPD ?_⟩
  exact ⟨by rw [ev]; exact s0, hn⟩

end
end LeanVM.Guest.B1.VerifySub
