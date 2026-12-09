/-
  LeanVM.Guest.B1.KeccakGkr.VkCR

  Where `verify_keccak` loads, on its layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCQ
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.VkCM
import LeanVM.Guest.B1.KeccakGkr.VkCO
import LeanVM.Guest.B1.KeccakGkr.VkCDK
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The loads, on the layout

`vk_loads`: every load of the body is through one of the pointers `vkGroups` lists, at an offset in
its range (a kernel check): the caller's words, the five buffers, the slot point, the last claim's
local point and lanes, and a later step's flips. `loads_in`: on the layout, each lands in the
caller's words, the buffers or a layer's buffers.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- A later step's flips' pointer, for its `j`-th `ι` bit (`iotaLT`). -/
def flipPtr (s j : ℕ) : ℕ := if j = 0 then vkStepB s else vkStepB s + 3 * j - 1

/-- Step `s`'s pointers: its claim's flips, once a bit. -/
def stepGroups (s : ℕ) : List (V × ℕ × ℕ) :=
  (List.range (vkIotaIdx s).length).map fun j ↦ (.n (flipPtr s j), 0, 7)

/-- The pointers the body loads through, with their offsets' ranges. -/
def vkGroups : List (V × ℕ × ℕ) :=
  [(V.n (val% «verify_keccak» "cursor@27"), 0, 64), (.n (val% «verify_keccak» "chi"), 0, 4),
    (.n (val% «verify_keccak» "output_words"), 0, 34), (.n (val% «verify_keccak» "in_point"), 0, 4),
    (.n (val% «verify_keccak» "slices"), 0, 64), (.n (val% «verify_keccak» "r_word"), 0, 6),
    (.n (val% «verify_keccak» "claims"), 0, 550), (.n (val% «verify_keccak» "mu_tree"), 0, 30),
    (.n (val% «verify_keccak» "word_tree"), 0, 126), (.n (val% «verify_keccak» "low_tree"), 0, 30),
    (.n (val% «verify_keccak» "in_slot"), 0, 5), (.n (val% «verify_keccak» "last_local"), 0, 6),
    (.n (val% «verify_keccak» "last_lanes"), 0, 25)] ++
    (List.range 23).flatMap fun j ↦ stepGroups (j + 1)

/-- A load through one of `vkGroups`. -/
def inGroups (q : V × ℕ) : Bool :=
  vkGroups.any fun g ↦ g.1 == q.1 && decide (g.2.1 ≤ q.2) && decide (q.2 < g.2.2)

theorem vk_loads : (vkPre.filterMap Stmt.loadS).all inGroups = true := by decide +kernel

/-- A step's flips' loads are its own `iotaLT`'s. -/
theorem flip_mem {s j : ℕ} (hj : j < (vkIotaIdx s).length) :
    Stmt.atom (.load (.n (flipPtr s j)) (.n (val% «verify_keccak» "claims")) (22 * s + 5)) ∈
      iotaLT s (vkStepB s) := by
  simp only [iotaLT, flipPtr, List.mem_flatten, List.mem_map, List.mem_range]
  refine ⟨_, ⟨j, hj, rfl⟩, ?_⟩
  split_ifs <;> simp

theorem iotaLT_mem {s : ℕ} (h1 : 1 ≤ s) (hs : s < 24) {st : Stmt} (h : st ∈ iotaLT s (vkStepB s)) :
    st ∈ vkStepsT := by
  rw [vkStepsT_eq]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨s - 1, List.mem_range.mpr (by omega), ?_⟩)
  rw [show 1 + (s - 1) = s by omega, stepLT]
  exact List.mem_append_left _ h

/-- A load at `ptr a` and `off`, inside an entry of a layout. -/
theorem reg_at {L : Main.Layout} {b : ℕ} {ws : List E} (hq : (b, ws) ∈ L) {T : ℕ → Prop}
    (hT : ∀ i, RegionL L i → T i) {p : E} {a off : ℕ} (hp : p = ptr a) (h1 : b ≤ a + off)
    (h2 : a + off < b + ws.length) :
    ∃ i, p.limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧ T i :=
  ⟨a + off, by rw [hp]; exact Main.addr_ofK a off, hT _ ⟨(b, ws), hq, h1, h2⟩⟩

namespace VkData

variable {D : VkData} {rd : Reader} {B curE chiE owE ipE slE tbE stE : ℕ} {ls : ℕ → ℕ}

/-- **A later step's flips' pointer** is the previous layer's flips buffer. -/
theorem flip_ptr (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) {s : ℕ} (h1 : 1 ≤ s) (hs : s < 24) {j : ℕ}
    (hj : j < (vkIotaIdx s).length) : σ (.n (flipPtr s j)) = ptr (D.CL B chiE ls s).bfl := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, aC, -, -, -, -⟩ := head_first h hm hσd
  have hg : ∀ st ∈ vkStepsT, GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    exact val_good' h (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))
  have hk := (vkSteps_ker.2.2.2.2 s hs h1).1
  have hm' := flip_mem hj
  have l5 := rec_word h hm aC hs.le (k := 5) (by norm_num)
  have hw := (D.CL_ok h B chiE ls hs.le).2.2.2.2.2.2.2.2
  have hf : firstOf s = 0 := by unfold firstOf; split <;> omega
  simp only [hf, zero_ne_one, ↓reduceIte] at hw
  rw [hw.2.2.1] at l5
  exact load_val (w := D.w B curE) (hg _ (iotaLT_mem h1 hs hm')) (not_mem_of_noneIn hk _ (mem_atomsL.mpr hm'))
    l5

/-- **The last claim's local point and lanes' pointers.** -/
theorem fin_ptrs (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) :
    σ (.n (val% «verify_keccak» "last_local")) = ptr (ls 23 + (D.layer 23).y + 77) ∧
      σ (.n (val% «verify_keccak» "last_lanes")) = ptr (ls 23 + (D.layer 23).y + 88) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, aC, -, -, -, -⟩ := head_first h hm hσd
  have hg : ∀ st ∈ vkFinT, GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    exact val_good' h (List.mem_append_right _ hst)
  have k1 := vk_kerFin.1
  have hrec : ∀ k < 22, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (528 + k)
      ((D.outWs ls 23).getD k 0) := fun k hk ↦ last_word h hm aC hk
  rw [outWs_last h] at hrec
  exact ⟨load_val (w := D.w B curE) (hg (.atom (.load (.n (val% «verify_keccak» "last_local")) (.n (val% «verify_keccak» "claims")) 532))
      (by simp [vkFinT])) (not_mem_of_noneIn k1 _ (by simp [vkFinLoads])) (by simpa using hrec 4 (by norm_num)),
    load_val (w := D.w B curE) (hg (.atom (.load (.n (val% «verify_keccak» "last_lanes")) (.n (val% «verify_keccak» "claims")) 531))
      (by simp [vkFinT])) (not_mem_of_noneIn k1 _ (by simp [vkFinLoads])) (by simpa using hrec 3 (by norm_num))⟩

/-- **Every load lands in the layout.** -/
theorem loads_in (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) {T : ℕ → Prop}
    (hLin : ∀ i, RegionL (D.lin curE chiE owE ipE slE tbE) i → T i)
    (hOwn : ∀ i, RegionL (bufL B D.sizes (D.own B chiE ls)) i → T i)
    (hLay : ∀ s < 24, ∀ i, RegionL (layerBufs (D.layer s) (ptr (curE + D.lcur s)) (ls s)) i → T i) :
    ∀ q ∈ vkPre.filterMap Stmt.loadS,
      ∃ i, (σ q.1).limb 0 * Parameters.addressOfIndex q.2 = Parameters.addressOfIndex i ∧ T i := by
  have hτ1 := h.τ_ge
  have hchis := h.chis_len
  have houts : D.outs.length = 34 := h.outs_len
  have hslL : D.slices.length = 64 := h.slices_len
  obtain ⟨-, -, p7, p8, p9, p10, -, -, -, -, -, aC, aW, aL, -, -⟩ := head_first h hm hσd
  obtain ⟨-, -, -, eslot, e27, -⟩ := in_on h hm hσd
  obtain ⟨elc, elp⟩ := fin_ptrs h hm hσd
  have ha : ∀ x ∈ vkAllocs, σ x.1 = D.w B curE x.1.idx := by subst hσd; exact val_alloc h
  have aR : σ (.n (val% «verify_keccak» "r_word")) = ptr B :=
    (ha (.n (val% «verify_keccak» "r_word"), .inl 6) (by simp [vkAllocs])).trans w_rword
  have aM : σ (.n (val% «verify_keccak» "mu_tree")) = ptr (B + 556) :=
    (ha (.n (val% «verify_keccak» "mu_tree"), .inl 30) (by simp [vkAllocs])).trans w_mu
  have ecur : σ (.n (val% «verify_keccak» "cursor@27")) = ptr (curE + D.lcur 24 + 18) :=
    (e27 5 (by norm_num)).trans (sRets_cur h)
  have mLin : ∀ {b ws}, (b, ws) ∈ D.lin curE chiE owE ipE slE tbE →
      ∀ {p : E} {a off : ℕ}, p = ptr a → b ≤ a + off → a + off < b + ws.length →
      ∃ i, p.limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧ T i :=
    fun hq _ _ _ hp h1 h2 ↦ reg_at hq hLin hp h1 h2
  have mOwn : ∀ {b ws}, (b, ws) ∈ bufL B D.sizes (D.own B chiE ls) → ∀ {p : E} {a off : ℕ}, p = ptr a →
      b ≤ a + off → a + off < b + ws.length →
      ∃ i, p.limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧ T i :=
    fun hq _ _ _ hp h1 h2 ↦ reg_at hq hOwn hp h1 h2
  have hO := bufL_eq (D := D) B chiE ls
  have mLay : ∀ s < 24, ∀ {b ws},
      (b, ws) ∈ layerBufs (D.layer s) (ptr (curE + D.lcur s)) (ls s) →
      ∀ {p : E} {a off : ℕ}, p = ptr a → b ≤ a + off → a + off < b + ws.length →
      ∃ i, p.limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧ T i :=
    fun s hs _ _ hq _ _ _ hp h1 h2 ↦ reg_at hq (hLay s hs) hp h1 h2
  intro q hq
  have hg := List.all_eq_true.mp vk_loads q hq
  simp only [inGroups, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  obtain ⟨⟨gp, lo, hi⟩, hgm, ⟨hp, hlo⟩, hhi⟩ := hg
  obtain ⟨p, off⟩ := q
  simp only at hp hlo hhi ⊢
  subst hp
  simp only [vkGroups, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, Prod.mk.injEq] at hgm
  have hpL := point_length h
  have hxL := xs_length h
  rcases hgm with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨j, hj, hsg⟩
  · exact mLin (b := curE) (ws := D.xs) (by simp [lin]) ecur (by omega) (by omega)
  · exact mLin (b := chiE) (ws := D.chis) (by simp [lin]) p7 (by omega) (by omega)
  · exact mLin (b := owE) (ws := D.outs) (by simp [lin]) p8 (by omega) (by omega)
  · exact mLin (b := ipE) (ws := D.point) (by simp [lin]) p9 (by omega) (by omega)
  · exact mLin (b := slE) (ws := D.slices) (by simp [lin]) p10 (by omega) (by omega)
  · exact mOwn (b := B) (ws := D.wp) (by rw [hO]; simp) aR (by omega) (by rw [wp_length]; omega)
  · exact mOwn (b := B + 6) (ws := D.claims B chiE ls) (by rw [hO]; simp) aC (by omega)
      (by rw [claims_length h]; omega)
  · exact mOwn (b := B + 556) (ws := eqLevels (D.chis.take 4) 4) (by rw [hO]; simp) aM (by omega)
      (by rw [eqLevels_length (by simp; omega)]; norm_num; omega)
  · exact mOwn (b := B + 586) (ws := eqLevels D.wp 6) (by rw [hO]; simp) aW (by omega)
      (by rw [eqLevels_length (by rw [wp_length])]; norm_num; omega)
  · exact mOwn (b := B + 712) (ws := eqLevels D.I.1 4) (by rw [hO]; simp) aL (by omega)
      (by rw [eqLevels_length (by rw [I1_length h])]; norm_num; omega)
  · exact mLin (b := ipE) (ws := D.point) (by simp [lin]) (by rw [eslot, ptr_mul_gen]) (by omega)
      (by omega)
  · exact mLay 23 (by norm_num) (b := ls 23 + (D.layer 23).y + 77) (ws := (D.layer 23).locPt)
      (by simp [layerBufs_eq]) elc (by omega) (by rw [locPt_length h (by norm_num)]; omega)
  · exact mLay 23 (by norm_num) (b := ls 23 + (D.layer 23).y + 88)
      (ws := lanesOut (D.layer 23).locPt (D.layer 23).beta.1)
      (by simp [layerBufs_eq]) elp (by omega) (by rw [lanesOut_length]; omega)
  · -- a step's flips
    simp only [stepGroups, List.mem_map, List.mem_range, Prod.mk.injEq] at hsg
    obtain ⟨k, hk, rfl, rfl, rfl⟩ := hsg
    have hfp := flip_ptr (ls := ls) h hm hσd (s := j + 1) (by omega) (by omega) hk
    simp only [CL] at hfp
    exact mLay j (by omega) (b := ls j + (D.layer j).y + 113)
      (ws := flipsOf (laterWeights (lanesOut (D.layer j).locPt (D.layer j).beta.1)
        (eqKernel ((D.layer j).locPt.take 6))))
      (by simp [layerBufs_eq]) hfp (by omega) (by simp [flipsOf]; omega)

end VkData

end
end LeanVM.Guest.B1.VerifySub
