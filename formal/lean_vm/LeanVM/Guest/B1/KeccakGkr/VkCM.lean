/-
  LeanVM.Guest.B1.KeccakGkr.VkCM

  `verify_keccak`'s head, output word and first claim record on its layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCL
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.VkCA
import LeanVM.Guest.B1.KeccakGkr.VkCB
import LeanVM.Guest.B1.KeccakGkr.PackComplete
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The head, the output word and the first record, on the layout

`head_first`: on a memory holding the layout (`Mem`), the honest valuation satisfies the head, the
output word's squeezes and the first claim's record, and the values the rest reads are the honest
ones: the arguments, `y` in the exponent, the buffers' bases, the sponge before the layers.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

namespace VkData

variable {D : VkData} {rd : Reader} {B curE chiE owE ipE slE tbE stE : ℕ} {ls : ℕ → ℕ}

/-- A level of an `eqtree` buffer from `b`, its words `eqLevels rs n`. -/
theorem eqLevels_load {rs : List E} {n : ℕ} (hn : n ≤ rs.length) {b : ℕ}
    (hm : ReadsAt rd (ptr b) (eqLevels rs n)) :
    ∀ t, 1 ≤ t → t ≤ n → ∀ i < 2 ^ t, LoadHolds rd (ptr b) (2 ^ t - 2 + i) ((eqKernel (rs.take t)).getD i 0) := by
  intro t h1 h2 i hi
  rw [← eqLevels_getD hn t h1 h2 i hi]
  refine ClaimLay.getD_load hm ?_
  rw [eqLevels_length hn]
  have e1 : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h1
  have e2 : 2 ^ (t + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at e2
  omega

/-- **The head, the output word and the first record, on the layout.** -/
theorem head_first (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) :
    σ (.n (val% «verify_keccak» "cursor@1")) = ptr curE ∧ σ (.n (val% «verify_keccak» "tau_g")) = gen ^ D.τ ∧
    σ (.n (val% «verify_keccak» "chi")) = ptr chiE ∧ σ (.n (val% «verify_keccak» "output_words")) = ptr owE ∧
    σ (.n (val% «verify_keccak» "in_point")) = ptr ipE ∧ σ (.n (val% «verify_keccak» "slices")) = ptr slE ∧
    σ (.n (val% «verify_keccak» "tabs")) = ptr tbE ∧ σ (.n (val% «verify_keccak» "stream")) = ptr stE ∧
    σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (D.τ - 4) ∧
    σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((D.τ - 4) / krStep) ∧
    σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((D.τ - 4) % krStep) ∧
    σ (.n (val% «verify_keccak» "claims")) = ptr (B + 6) ∧
    σ (.n (val% «verify_keccak» "word_tree")) = ptr (B + 586) ∧
    σ (.n (val% «verify_keccak» "low_tree")) = ptr (B + 712) ∧
    (cap5 (val% «verify_keccak» "nxt[8]@6")).map σ = (D.layer 0).cap ∧
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (vkHeadT ⧺ vkWordT ⧺ vkFirstT) next kret := by
  have hσ : ∀ v, σ v = σ (.n v.idx) := by subst hσd; exact (val_good h).1
  have hG : ∀ s ∈ vkT, pinB s = false → GoodS rd vkSt (D.w B curE) σ s := by
    subst hσd; exact (val_good h).2.1
  have pa : ∀ i < 13, σ (.n i) = (D.args curE chiE owE ipE slE tbE stE).getD i 0 := by
    subst hσd; exact (val_good h).2.2
  have hτ1 := h.τ_ge
  have hτ2 := h.τ_le
  have hchis := h.chis_len
  obtain ⟨f0, f1, f2, f3, f4, hf⟩ := five_of_length h.f_len
  have p0 : σ (.n 0) = f0 := by rw [pa 0 (by norm_num), args, hf]; rfl
  have p1 : σ (.n 1) = f1 := by rw [pa 1 (by norm_num), args, hf]; rfl
  have p2 : σ (.n 2) = f2 := by rw [pa 2 (by norm_num), args, hf]; rfl
  have p3 : σ (.n 3) = f3 := by rw [pa 3 (by norm_num), args, hf]; rfl
  have p4 : σ (.n 4) = f4 := by rw [pa 4 (by norm_num), args, hf]; rfl
  have p5 : σ (.n (val% «verify_keccak» "cursor@1")) = ptr curE := by rw [pa 5 (by norm_num), args, hf]; rfl
  have p6 : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ D.τ := by rw [pa 6 (by norm_num), args, hf]; rfl
  have p7 : σ (.n (val% «verify_keccak» "chi")) = ptr chiE := by rw [pa 7 (by norm_num), args, hf]; rfl
  have p8 : σ (.n (val% «verify_keccak» "output_words")) = ptr owE := by rw [pa 8 (by norm_num), args, hf]; rfl
  have p9 : σ (.n (val% «verify_keccak» "in_point")) = ptr ipE := by rw [pa 9 (by norm_num), args, hf]; rfl
  have p10 : σ (.n (val% «verify_keccak» "slices")) = ptr slE := by rw [pa 10 (by norm_num), args, hf]; rfl
  have p11 : σ (.n (val% «verify_keccak» "tabs")) = ptr tbE := by rw [hσd]; exact val_tabs h
  have p12 : σ (.n (val% «verify_keccak» "stream")) = ptr stE := by rw [hσd]; exact val_stream h
  -- the buffers' bases
  have ha : ∀ x ∈ vkAllocs, σ x.1 = D.w B curE x.1.idx := by subst hσd; exact val_alloc h
  have aR : σ (.n (val% «verify_keccak» "r_word")) = ptr B :=
    (ha (.n (val% «verify_keccak» "r_word"), .inl 6) (by simp [vkAllocs])).trans w_rword
  have aC : σ (.n (val% «verify_keccak» "claims")) = ptr (B + 6) :=
    (ha (.n (val% «verify_keccak» "claims"), .inl 550) (by simp [vkAllocs])).trans w_claims
  have aM : σ (.n (val% «verify_keccak» "mu_tree")) = ptr (B + 556) :=
    (ha (.n (val% «verify_keccak» "mu_tree"), .inl 30) (by simp [vkAllocs])).trans w_mu
  have aW : σ (.n (val% «verify_keccak» "word_tree")) = ptr (B + 586) :=
    (ha (.n (val% «verify_keccak» "word_tree"), .inl 126) (by simp [vkAllocs])).trans w_word
  have aL : σ (.n (val% «verify_keccak» "low_tree")) = ptr (B + 712) :=
    (ha (.n (val% «verify_keccak» "low_tree"), .inl 30) (by simp [vkAllocs])).trans w_low
  -- the memory
  obtain ⟨mR, mC, mM, mW, -⟩ := own_mem hm.own
  have mchis := memL_entry hm.lin (b := chiE) (ws := D.chis) (by simp [lin])
  have mouts := memL_entry hm.lin (b := owE) (ws := D.outs) (by simp [lin])
  -- the head
  have mH : ∀ s ∈ vkHeadT, s ∈ vkT := fun s hs ↦ by
    rw [vkT]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hs))))
  have hbits : ∀ j < 5, σ (.n ((val% «verify_keccak» "y_bits[0]") + j)) = LeanVM.Guest.Value.bitE ((D.τ - 4).testBit j) := by
    intro j hj
    have g := hG (.atom (.hint (.bitsExp (.n (val% «verify_keccak» "pack_g")) 5 (.stack [.n (val% «verify_keccak» "y_bits[0]"),
      .n (val% «verify_keccak» "y_bits[1]"), .n (val% «verify_keccak» "y_bits[2]"), .n (val% «verify_keccak» "y_bits[3]"),
      .n (val% «verify_keccak» "y_bits[4]")])))) (mH _ (by
        rw [vkHeadT]; exact List.mem_append_right _ (by simp [vkBitsT]))) rfl
    exact (g (.n ((val% «verify_keccak» "y_bits[0]") + j)) (by simp; omega)).trans (w_bits hj)
  obtain ⟨hcap, h17, h33, h47, HH⟩ := vkHead_complete (C := fun _ _ _ ↦ True) (S := vkSt) (w := D.w B curE)
    hτ1 hτ2 (fun s hs hp ↦ hG s (mH s hs) hp) p6 hbits
  rw [p0, p1, p2, p3, p4, ← hf] at hcap
  -- the output word
  have mW' : ∀ s ∈ vkWordT, GoodS rd vkSt (D.w B curE) σ s := fun s hs ↦ by
    subst hσd; exact val_good' h (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hs))))
  obtain ⟨hsq, -⟩ := vkWord_vals hσ mW'
  rw [hcap] at hsq
  have hsq' : D.sq = (vkWp σ, ⟨(cap5 (val% «verify_keccak» "nxt[8]@6")).map σ, []⟩) := by
    rw [sq, show keccakOutputWordBits = 6 from rfl]; exact hsq
  have hwp : D.wp = vkWp σ := by rw [wp, hsq']
  have hS0 : (cap5 (val% «verify_keccak» "nxt[8]@6")).map σ = (D.layer 0).cap := by
    show _ = (D.chain 0).2.cap
    rw [chain_zero, S0, hsq']
  have hwpL : D.wp.length = 6 := wp_length
  have HW : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkWordT next kret := vkWord_complete hσ mW' fun i hi ↦ by
    have := ClaimLay.getD_load mR (k := i) (by rw [hwpL]; exact hi)
    rw [aR]
    rwa [hwp, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range] at this
  -- the first record
  have mF : ∀ s ∈ vkFirstT, GoodS rd vkSt (D.w B curE) σ s := fun s hs ↦ by
    subst hσd; exact val_good' h (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hs))))
  have hinst := inst_length h
  have h4 : D.inst.take 4 = D.chis.take 4 := by
    rw [inst, List.take_take, show min 4 D.τ = 4 by omega]
  obtain ⟨e2, e3, e0, HF⟩ := vkFirst_complete (C := fun _ _ _ ↦ True) hσ mF D.inst D.wp D.outs (by omega)
    (fun t ht ↦ by rw [p7, inst_getD h (by omega)]; exact ClaimLay.getD_load mchis (by omega))
    (fun t h1 h2 i hi ↦ by
      rw [aM, h4]; exact eqLevels_load (by simp; omega) mM t h1 h2 i hi)
    hwpL (by rw [aR]; exact mR)
    (fun t h1 h2 i hi ↦ by rw [aW]; exact eqLevels_load (by rw [hwpL]) mW t h1 h2 i hi)
    h.outs_len (by rw [p8]; exact mouts)
  -- the first record's stores
  have hcw : ∀ j < 22, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) j ((D.cw0 B chiE).getD j 0) :=
    fun j hj ↦ by
      rw [aC, ← claims_cw0 (ls := ls) h hj]
      exact ClaimLay.getD_load mC (by rw [claims_length h]; omega)
  have s1 : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 1 1 := hcw 1 (by norm_num)
  have s2 : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 2 (σ (.n (val% «verify_keccak» "chi")) * gen ^ 4) := by
    rw [p7, ptr_mul_gen]; exact hcw 2 (by norm_num)
  have s6 : ∀ i < 16, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (6 + i)
      ((eqKernel (D.inst.take 4)).getD i 0) := by
    intro i hi
    have := hcw (6 + i) (by omega)
    rwa [cw0, List.getD_append_right _ _ _ _ (by simp), List.length_cons, List.length_cons, List.length_cons,
      List.length_cons, List.length_cons, List.length_cons, List.length_nil, show 6 + i - (0 + 1 + 1 + 1 + 1 + 1 + 1) = i by omega] at this
  have s3 : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 3 (σ (.n (val% «verify_keccak» "word_tree")) * gen ^ 62) := by
    rw [aW, ptr_mul_gen]; exact hcw 3 (by norm_num)
  have s0 : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 0 (keccakFirstClaim D.inst D.wp D.outs).value :=
    hcw 0 (by norm_num)
  refine ⟨p5, p6, p7, p8, p9, p10, p11, p12, h17, h33, h47, aC, aW, aL, hS0, fun {next kret} hn ↦ ?_⟩
  rw [holdsList_append, holdsList_append]
  exact HH (HW (HF s1 s2 s6 s3 s0 hn))

end VkData

end
end LeanVM.Guest.B1.VerifySub
