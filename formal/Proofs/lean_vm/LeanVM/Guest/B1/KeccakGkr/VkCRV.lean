/-
  LeanVM.Guest.B1.KeccakGkr.VkCRV

  The pointers `verify_keccak` computes and loads through, on the layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCM
public import LeanVM.Guest.B1.KeccakGkr.VkCCK
import LeanVM.Guest.B1.KeccakGkr.VkCN
import LeanVM.Guest.B1.KeccakGkr.VkCR1
import LeanVM.Guest.B1.KeccakGkr.VkCA
import LeanVM.Guest.B1.KeccakGkr.VkCC
import LeanVM.Guest.B1.KeccakGkr.VkCE
import LeanVM.Guest.B1.KeccakGkr.VkCK
import LeanVM.Guest.B1.KeccakGkr.VkCQ
import LeanVM.Guest.B1.KeccakGkr.PackLoop
import LeanVM.Guest.B1.KeccakGkr.LayerCLift
import LeanVM.Guest.B1.KeccakGkr.StoreFacts
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The computed pointers

On the layout (`Ctx`), the honest valuation's pointers the body computes before loading through
them: the challenge's cell `rho·g^τ` (`segment`), the opening's last record (`opened`), step `s ≥ 1`'s
point at its `τ - 4`th coordinate (`stepB s + 1`) and flips (`stepB s + 6 + 2j`), loaded from
claim `s`'s record, and the last claim's point at its `τ - 4`th coordinate (`last_seg`), local point
(`slice_point`) and lanes (`kc_lanes`). Layer `k`'s buffers start at `layBase fs fps k`.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Helpers -/

private theorem getD_flatMap_range {α : Type} (f : ℕ → List α) (n : ℕ) (hf : ∀ k, (f k).length = n)
    (d : α) : ∀ m k i, k < m → i < n → ((List.range m).flatMap f).getD (n * k + i) d = (f k).getD i d := by
  have hlen : ∀ m, ((List.range m).flatMap f).length = n * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [hf, Nat.mul_succ]
  intro m
  induction m with
  | zero => intro k i hk; omega
  | succ m ih =>
    intro k i hk hi
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · have : n * (k + 1) ≤ n * m := Nat.mul_le_mul_left _ hk
      rw [Nat.mul_succ] at this
      rw [List.getD_append _ _ _ _ (by rw [hlen]; omega)]
      exact ih k i hk hi
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
      simp

/-- The atoms these values come from. -/
private def rvList : List Stmt :=
  [.atom (.const (.n v% "point~0") (word 16 0)), .atom (.mul (.n v% "point") (.n v% "rho") (.n v% "point~0")),
    .atom (.mul (.n v% "segment") (.n v% "point") (.n v% "pack_g")),
    .atom (.hint (.allocDyn (.n v% "rounds") (.n v% "rounds~4"))),
    .atom (.hint (.alloc (.n v% "claims") 286)), .atom (.mul (.n v% "opened~0") (.n v% "pack_g") (.n v% "pack_g")),
    .atom (.mul (.n v% "opened~1") (.n v% "opened~0") (.n v% "opened~0")),
    .atom (.mul (.n v% "opened~2") (.n v% "opened~1") (.n v% "pack_g")),
    .atom (.mul (.n v% "opened") (.n v% "rounds") (.n v% "opened~2")),
    .atom (.load (.n v% "last_point") (.n v% "claims") 266),
    .atom (.mul (.n v% "last_seg") (.n v% "last_point") (.n v% "pack_g")),
    .atom (.load (.n v% "slice_point") (.n v% "claims") 268),
    .atom (.load (.n v% "kc_lanes") (.n v% "claims") 267)]

private theorem rv_mems : rvList.all (fun t ↦ vkT.any fun s ↦ stmtEqb s t) = true := by decide +kernel

private theorem rv_mem {t : Stmt} (ht : t ∈ rvList) : t ∈ vkT := mem_of_any (List.all_eq_true.mp rv_mems t ht)

private theorem rv_st :
    noneIn [.load (.n v% "last_point") (.n v% "claims") 266, .load (.n v% "slice_point") (.n v% "claims") 268,
        .load (.n v% "kc_lanes") (.n v% "claims") 267] vkSt = true := by
  decide +kernel

private theorem bits_mem {s : Stmt} (hs : s ∈ vkBitsT) : s ∈ vkT := by
  unfold vkT vkHeadT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs)))))))

private theorem stepS_mem {s : ℕ} (h1 : 1 ≤ s) (h2 : s < 12) {x : Stmt} (hx : x ∈ stepS s) : x ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (mem_stepS h1 h2 hx)))))

private theorem stepCore_mem {s : ℕ} (h1 : 1 ≤ s) (h2 : s < 12) {x : Stmt} (hx : x ∈ stepCore s (stepB s)) :
    x ∈ vkT :=
  stepS_mem h1 h2 (by show x ∈ stepT _ _ _ _ _ _; rw [stepT_split]; exact List.mem_append_left _ hx)

private theorem flipB_eq {s : ℕ} (hs : s ≠ 0) (c : ℕ) : ∀ j, flipB s c j = c + 2 * j
  | 0 => rfl
  | j + 1 => by rw [flipB, flipB_eq hs c j]; simp [flipSz, hs]; ring

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

private theorem gA {t : Atom} (ht : Stmt.atom t ∈ vkT) (hp : pinB (.atom t) = false) :
    Good rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) t :=
  σA_good ht hp

/-- `pack_g = g^(τ - 4)`. -/
private theorem val11 (h : D.Ok) : D.σA fs cert rd A fp outs (.n v% "pack_g") = gen ^ (D.τ - 4) := by
  have hb : ∀ v ∈ [V.n v% "y_bits[0]", .n v% "y_bits[1]", .n v% "y_bits[2]", .n v% "y_bits[3]", .n v% "y_bits[4]"],
      D.σA fs cert rd A fp outs v = D.w fs cert fp outs v.idx :=
    gA (t := .hint (.bitsExp (.n v% "s4#1") 5 (.stack [.n v% "y_bits[0]", .n v% "y_bits[1]", .n v% "y_bits[2]",
        .n v% "y_bits[3]", .n v% "y_bits[4]"])))
      (bits_mem (by simp [vkBitsT])) rfl
  have hbits : ∀ j < 5, D.σA fs cert rd A fp outs (.n (14 + j)) = bitE ((D.τ - 3).testBit j) := by
    intro j hj
    rw [hb (.n (14 + j)) (by interval_cases j <;> simp)]
    exact w_bits hj
  exact (vkBits_complete (C := fun _ _ _ ↦ True) h.1 h.2.1 (fun s hs hp ↦ σA_good (bits_mem hs) hp)
    σA_params.2.2.1 hbits).1

private theorem w92 : D.w fs cert fp outs v% "claims" = ptr (D.b92 fs fp) := by
  simp (config := { decide := true }) [w]

private theorem w53 : D.w fs cert fp outs v% "rounds" = ptr (vkB53 fs fp) := by
  simp (config := { decide := true }) [w]

private theorem σ92 : D.σA fs cert rd A fp outs (.n v% "claims") = ptr (D.b92 fs fp) := by
  rw [σA_alloc (n := 286) (rv_mem (by simp [rvList])), w92]

private theorem claims_getD (h : D.Ok) (rhoE wtsE : ℕ) (pre : List ℕ) {s : ℕ} (h1 : 1 ≤ s)
    (h2 : s < 13) {i : ℕ} (hi : i < 22) :
    (D.claims fs rhoE wtsE pre).getD (22 * s + i) 0 = (D.outWs fs pre (s - 1)).getD i 0 := by
  have hcw : (D.cw0 rhoE wtsE).length = 22 := by simp [cw0, c0_mu h]
  have hlw : ∀ k, (D.outWs fs pre k).length = 22 := fun k ↦ by
    have hmu : ((D.layer k).next (firstOf k)).mu.length = 16 :=
      LeanVM.Protocol.KeccakGkr.keccakInstanceWeights_length _
    simp [outWs, LayerData.outW, hmu]
  rw [claims, List.getD_append_right _ _ _ _ (by rw [hcw]; omega), hcw,
    show 22 * s + i - 22 = 22 * (s - 1) + i by omega]
  exact getD_flatMap_range _ 22 hlw 0 12 (s - 1) i (by omega) hi

/-- **Claim `s`'s record in the claims' buffer**, `s ≥ 1`: word `i` is the layer before's record. -/
private theorem claims_load (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) {s : ℕ} (h1 : 1 ≤ s)
    (h2 : s < 13) {i : ℕ} (hi : i < 22) :
    LoadHolds rd (D.σA fs cert rd A fp outs (.n v% "claims")) (22 * s + i) ((D.outWs fs fps (s - 1)).getD i 0) := by
  have hm := hc.bufs
  rw [bufA_eq] at hm
  have hr := memL_entry hm (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [List.take_of_length_le (by rw [claims_len h])] at hr
  rw [σ92, ← claims_getD h A.rhoE A.wtsE fps h1 h2 hi]
  exact ClaimLay.getD_load hr (by rw [claims_len h]; omega)

/-- A load of a claim's record word that is not a store reads it. -/
private theorem rec_val (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) {d : ℕ} {s i : ℕ}
    (h1 : 1 ≤ s) (h2 : s < 13) (hi : i < 22) (hm : Stmt.atom (.load (.n d) (.n v% "claims") (22 * s + i)) ∈ vkT)
    (hS : Atom.load (.n d) (.n v% "claims") (22 * s + i) ∉ vkSt) :
    D.σA fs cert rd A fp outs (.n d) = (D.outWs fs fps (s - 1)).getD i 0 :=
  load_val (gA hm rfl) hS (claims_load h hc h1 h2 hi)

/-- The challenge's cell, `rho·g^τ`. -/
theorem valSeg (h : D.Ok) (_hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    D.σA fs cert rd A fp outs (.n v% "segment") = ptr (A.rhoE + D.τ) := by
  have G : ∀ {t : Atom}, Stmt.atom t ∈ vkT → pinB (.atom t) = false →
      Good rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) t := fun ht hp ↦ σA_good ht hp
  have hτ := h.1
  have g55 : D.σA fs cert rd A fp outs (.n v% "point~0") = word 16 0 :=
    gA (t := .const (.n v% "point~0") (word 16 0)) (rv_mem (by simp [rvList])) rfl
  have m55 := good_mulN (by norm_num) (by norm_num)
    (G (t := .mul (.n v% "point") (.n v% "rho") (.n v% "point~0")) (rv_mem (by simp [rvList])) rfl)
  have m56 := good_mulN (by norm_num) (by norm_num)
    (G (t := .mul (.n v% "segment") (.n v% "point") (.n v% "pack_g")) (rv_mem (by simp [rvList])) rfl)
  rw [m56, m55, g55, σA_params.2.2.2.1, val11 h, word_16, mul_assoc, ← pow_add,
    show 4 + (D.τ - 4) = D.τ by omega, ptr_mul_gen_pow]

/-- The opening's last record, `records·g^(5m)`. -/
theorem valOpened (h : D.Ok) (_hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    D.σA fs cert rd A fp outs (.n v% "opened") = ptr (vkB53 fs fp + 5 * D.nm) := by
  have G : ∀ {t : Atom}, Stmt.atom t ∈ vkT → pinB (.atom t) = false →
      Good rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) t := fun ht hp ↦ σA_good ht hp
  have m715 := good_mulN (by norm_num) (by norm_num)
    (G (t := .mul (.n v% "opened~0") (.n v% "pack_g") (.n v% "pack_g")) (rv_mem (by simp [rvList])) rfl)
  have m716 := good_mulN (by norm_num) (by norm_num)
    (G (t := .mul (.n v% "opened~1") (.n v% "opened~0") (.n v% "opened~0")) (rv_mem (by simp [rvList])) rfl)
  have m717 := good_mulN (by norm_num) (by norm_num)
    (G (t := .mul (.n v% "opened~2") (.n v% "opened~1") (.n v% "pack_g")) (rv_mem (by simp [rvList])) rfl)
  have m718 := good_mulN (by norm_num) (by norm_num)
    (G (t := .mul (.n v% "opened") (.n v% "rounds") (.n v% "opened~2")) (rv_mem (by simp [rvList])) rfl)
  have e53 : D.σA fs cert rd A fp outs (.n v% "rounds") = ptr (vkB53 fs fp) := by
    rw [σA_allocDyn (n := 52) (rv_mem (by simp [rvList])), w53]
  calc D.σA fs cert rd A fp outs (.n v% "opened") = ptr (vkB53 fs fp) * gen ^ (5 * D.nm) := by
        rw [m718, m717, m716, m715, e53, val11 h]; simp only [nm]; ring
    _ = _ := ptr_mul_gen_pow _ _

/-- Step `s ≥ 1`'s point at its coordinate `τ - 4`: claim `s`'s point pointer times `pack_g`. -/
theorem valStepPt (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) {s : ℕ} (h1 : 1 ≤ s)
    (h2 : s < 12) : D.σA fs cert rd A fp outs (.n (stepB s + 1)) = ptr (layBase fs fps (s - 1) + (D.τ - 4)) := by
  have G : ∀ {t : Atom}, Stmt.atom t ∈ vkT → pinB (.atom t) = false →
      Good rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) t := fun ht hp ↦ σA_good ht hp
  obtain ⟨hb, -⟩ := step_nums s h1 h2
  have hk := step_ker s h1 h2
  have m0 : Stmt.atom (.load (.n (stepB s)) (.n v% "claims") (22 * s + 2)) ∈ stepCore s (stepB s) := by
    unfold stepCore
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)))
  have m1 : Stmt.atom (.mul (.n (stepB s + 1)) (.n (stepB s)) (.n v% "pack_g")) ∈ stepCore s (stepB s) := by
    unfold stepCore
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have e0 := rec_val h hc h1 (by omega) (by norm_num : 2 < 22) (stepCore_mem h1 h2 m0)
    (not_mem_of_noneIn hk.1 _ (List.mem_cons_self ..))
  have m := good_mulN (by omega) (by omega) (G (stepCore_mem h1 h2 m1) (by simp [pinB]))
  rw [m, e0, val11 h]
  exact ptr_mul_gen_pow (layBase fs fps (s - 1)) (D.τ - 4)

/-- Step `s ≥ 1`'s flips' pointer, loaded from claim `s`'s record for each flip `j`. -/
theorem valStepFl (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) {s : ℕ} (h1 : 1 ≤ s)
    (h2 : s < 12) {j : ℕ} (hj : j < (iotaUsed s).length) :
    D.σA fs cert rd A fp outs (.n (stepB s + 6 + 2 * j)) = ptr (layBase fs fps (s - 1) + (D.τ - 3) + 69) := by
  have hs0 : s ≠ 0 := by omega
  have mf : Stmt.atom (.load (.n (flipB s (stepB s + 6) j)) (.n v% "claims") (22 * s + 5)) ∈ flipsT s (stepB s + 6) :=
      by
    unfold flipsT
    refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
    simp [flipT, hs0]
  rw [flipB_eq hs0] at mf
  have e := rec_val h hc h1 (by omega) (by norm_num : 5 < 22) (stepCore_mem h1 h2 (mem_stepCoreF mf))
    (not_mem_of_noneIn (step_ker s h1 h2).2.2.2.1 _ (load_mem_resid mf))
  rw [e]
  show ptr (layBase fs fps (s - 1) + (D.layer (s - 1)).y + 69) = _
  rw [D.layer_y h (by omega)]

/-- The last claim's point at its coordinate `τ - 4`. -/
theorem valLastPt (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    D.σA fs cert rd A fp outs (.n v% "last_seg") = ptr (layBase fs fps 11 + (D.τ - 4)) := by
  have G : ∀ {t : Atom}, Stmt.atom t ∈ vkT → pinB (.atom t) = false →
      Good rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) t := fun ht hp ↦ σA_good ht hp
  have e := rec_val (d := v% "last_point") (s := 12) (i := 2) h hc (by norm_num) (by norm_num) (by norm_num)
    (rv_mem (by simp [rvList])) (not_mem_of_noneIn rv_st _ (by simp))
  have m := good_mulN (by norm_num) (by norm_num)
    (G (t := .mul (.n v% "last_seg") (.n v% "last_point") (.n v% "pack_g")) (rv_mem (by simp [rvList])) rfl)
  rw [m, e, val11 h]
  exact ptr_mul_gen_pow (layBase fs fps 11) (D.τ - 4)

/-- The last claim's local point. -/
theorem valLastLocal (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    D.σA fs cert rd A fp outs (.n v% "slice_point") = ptr (layBase fs fps 11 + (D.τ - 3) + 33) := by
  have e := rec_val (d := v% "slice_point") (s := 12) (i := 4) h hc (by norm_num) (by norm_num) (by norm_num)
    (rv_mem (by simp [rvList])) (not_mem_of_noneIn rv_st _ (by simp))
  rw [e]
  show ptr (layBase fs fps 11 + (D.layer 11).y + 33) = _
  rw [D.layer_y h (by norm_num)]

/-- The last claim's lanes. -/
theorem valLastLanes (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    D.σA fs cert rd A fp outs (.n v% "kc_lanes") = ptr (layBase fs fps 11 + (D.τ - 3) + 44) := by
  have e := rec_val (d := v% "kc_lanes") (s := 12) (i := 3) h hc (by norm_num) (by norm_num) (by norm_num)
    (rv_mem (by simp [rvList])) (not_mem_of_noneIn rv_st _ (by simp))
  rw [e]
  show ptr (layBase fs fps 11 + (D.layer 11).y + 44) = _
  rw [D.layer_y h (by norm_num)]

end VkData

end
end LeanVM.Guest.B1.VerifySub
