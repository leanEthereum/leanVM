/-
  LeanVM.Guest.B1.KeccakGkr.VkCU

  `verify_keccak`'s frames, on the layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCM
public import LeanVM.Guest.B1.KeccakGkr.VkCU2
import LeanVM.Guest.B1.KeccakGkr.FlatGI
import LeanVM.Guest.B1.Common.Vc
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The frames

`calls_match`: on the layout (`Ctx`), with the callees' words in memory, the fifteen frames the
body sets up are the callees `D.kidsAt`: their ids, entered, their arguments (the values the head,
the steps and the opening compute: `VkCU1`, `VkCU2`), and their returns what the callees return.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- Callee `i` placed: its id, whether it is entered, its arguments. -/
theorem atAllO_fields : ∀ (ks : List KidO) (pre : List ℕ) (po : List (List E × Main.Layout))
    (pd : List Main.Layout) (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout)
    (i : ℕ) (h : i < (atAllO pre po pd ks fps outs dems).length) (hk : i < ks.length),
    (atAllO pre po pd ks fps outs dems)[i].f = ks[i].f ∧
      (atAllO pre po pd ks fps outs dems)[i].taken = ks[i].taken ∧
      (atAllO pre po pd ks fps outs dems)[i].args = ks[i].args (pre ++ fps.take i)
  | [], _, _, _, _, _, _, _, _, hk => absurd hk (by simp)
  | _ :: _, _, _, _, [], _, _, _, h, _ => absurd h (by simp [atAllO])
  | _ :: _, _, _, _, _ :: _, [], _, _, h, _ => absurd h (by simp [atAllO])
  | _ :: _, _, _, _, _ :: _, _ :: _, [], _, h, _ => absurd h (by simp [atAllO])
  | k :: ks, pre, po, pd, p :: ps, o :: os, d :: ds, 0, _, _ => by
    simp [atAllO, KidO.at]
  | k :: ks, pre, po, pd, p :: ps, o :: os, d :: ds, i + 1, h, hk => by
    have := atAllO_fields ks (pre ++ [p]) (po ++ [o]) (pd ++ [d]) ps os ds i
      (by simpa [atAllO] using h) (by simpa using hk)
    simpa [atAllO, List.take_succ_cons] using this

/-- Steps `1 … 11`' calls, and the values they read from the step before. -/
theorem step_calls : ∀ k, 1 ≤ k → k < 12 →
    vkCalls.getD k default = stepCall k ∧
      stepB k - 2 = retIdx (k - 1) 0 ∧ stepB k - 1 = retIdx (k - 1) 1 := by
  decide +kernel

theorem layers_rets : ∀ k < 12, (vkCalls.getD k default).2.2.2.length = 2 := by decide +kernel

theorem krStep_eq : krStep = 8 := by decide

theorem calls_lengths : (vkCalls.getD 12 default).2.2.2.length = 3 ∧ (vkCalls.getD 13 default).2.2.2 = [] ∧
    (vkCalls.getD 14 default).2.2.2.length = 3 ∧ vkCalls.length = 15 := by
  decide +kernel

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

/-- A call's returns, of its callee's results' length, are its callee's results. -/
theorem rets_map {k : ℕ} (hk : k < 15)
    (hlen : (outs.getD k ([], [])).1.length = (vkCalls.getD k default).2.2.2.length) :
    (vkCalls.getD k default).2.2.2.map (D.σA fs cert rd A fp outs) = (outs.getD k ([], [])).1 := by
  refine List.ext_getElem (by rw [List.length_map, hlen]) fun j h1 h2 ↦ ?_
  rw [List.length_map] at h1
  rw [List.getElem_map, ← List.getD_eq_getElem _ (.n v% "fs0") h1, σA_ret hk h1, List.getD_eq_getElem _ 0 h2]

theorem layer_rets_len (hc : D.Ctx fs cert κ rd A fp fps outs dems) {k : ℕ} (hk : k < 12) :
    (outs.getD k ([], [])).1.length = 2 := by
  rw [(ctx_layer hc hk).1]; rfl

/-- **Layer `k`'s returns**: the address of its `β` run and the cursor past its words. -/
theorem layer_ret (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) {k : ℕ} (hk : k < 12)
    (hl2 : (vkCalls.getD k default).2.2.2.length = 2) :
    D.σA fs cert rd A fp outs (.n (retIdx k 0)) = ptr (layRunAt cert (firstOf k) (fps.getD k 0)) ∧
    D.σA fs cert rd A fp outs (.n (retIdx k 1)) = ptr (A.curE + D.lcur (k + 1)) := by
  have hL := (ctx_layer hc hk).1
  have hy := D.layer_y h (k := k) (by omega)
  refine ⟨?_, ?_⟩
  · rw [σA_retIdx (by omega) (by rw [hl2]; norm_num), hL]; rfl
  · rw [σA_retIdx (by omega) (by rw [hl2]; norm_num), hL]
    simp only [LayerData.rets, List.getD_cons_succ, List.getD_cons_zero, ptr_mul_gen_pow, hy]
    exact congrArg ptr (by simp only [lcur, ny]; ring)

/-- **Layer `0`'s frame.** -/
theorem layer0_args (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    (vkCalls.getD 0 default).2.2.1.map (D.σA fs cert rd A fp outs) =
      (D.layKid fs cert fp A.curE A.rhoE A.wtsE A.stream 0).args (fps.take 0) := by
  obtain ⟨-, h27, h41, -, -, -, -, hcl⟩ := u_head h hc
  obtain ⟨hio, t1, t3, t5⟩ := u_step0 h hc
  obtain ⟨-, p1, -, -, -, -, -, -, -, p9⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd)
    (A := A) (fp := fp) (outs := outs)
  obtain ⟨-, b92, bS, -⟩ := u_bases (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp)
    (outs := outs)
  have hy := D.layer_y h (k := 0) (by omega)
  have e2 : D.σA fs cert rd A fp outs (.n (step0I + 2)) = _ := t1
  have e4 : D.σA fs cert rd A fp outs (.n (step0I + 4)) = _ := t3
  have e6 : D.σA fs cert rd A fp outs (.n (step0I + 6)) = _ := t5
  rw [show (vkCalls.getD 0 default).2.2.1 = [.n step0I, .n v% "committed_cell[0]", .n v% "committed_cell[1]",
      .n (step0I + 2), .n (step0I + 4),
      .n v% "step_g@2", .n v% "rem_g@3", .n v% "claims", .n (step0I + 6), .n (step0I - 1), .n v% "stream"] from rfl]
  simp only [layKid]
  simp only [layerSp]
  simp only [cells, ↓reduceIte]
  simp only [CL]
  simp only [List.map_cons, List.map_nil]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bS
  · rw [← hcl]
  · rw [← hcl]
  · rw [e2, p1, ← pow_one gen, ptr_mul_gen_pow]; simp [lcur]
  · rw [e4, hy]
  · rw [h27, hy, krStep_eq]
  · rw [h41, hy, krStep_eq]
  · exact b92
  · rw [e6, b92, ptr_mul_gen_pow]
  · exact hio
  · exact p9

/-- **Layer `k ≥ 1`'s frame.** -/
theorem layerK_args (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k < 12) :
    (vkCalls.getD k default).2.2.1.map (D.σA fs cert rd A fp outs) =
      (D.layKid fs cert fp A.curE A.rhoE A.wtsE A.stream k).args (fps.take k) := by
  obtain ⟨-, h27, h41, -⟩ := u_head h hc
  obtain ⟨hio, h0, h1', h3, h5, h7⟩ := u_stepK h hc hl h1 hk
  obtain ⟨ecb, epn⟩ := u_chain h hc hl k h1 hk
  obtain ⟨ec, etok, ecur⟩ := step_calls k h1 hk
  obtain ⟨r0, r1⟩ := layer_ret h hc (k := k - 1) (by omega) (layers_rets _ (by omega))
  obtain ⟨-, -, -, -, -, -, -, -, -, p9⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd)
    (A := A) (fp := fp) (outs := outs)
  obtain ⟨-, b92, -⟩ := u_bases (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp)
    (outs := outs)
  have hy := D.layer_y h (k := k) (by omega)
  rw [← etok] at r0
  rw [← ecur] at r1
  rw [ec, show stepCall k =
    (none, fn_idx% «keccak_layer__L0», [.n (stepB k - 2), .n (stepTI k (stepB k)),
      .n (stepTI k (stepB k) + 1), .n (stepB k - 1), .n (stepTI k (stepB k) + 3), .n v% "step_g@2", .n v% "rem_g@3",
      .n (stepTI k (stepB k) + 5), .n (stepTI k (stepB k) + 7), .n (stepTI k (stepB k) - 1), .n v% "stream"],
      [.n (stepTI k (stepB k) + 8), .n (stepTI k (stepB k) + 9)]) from rfl]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at r0 r1
  simp only [layKid, layerSp, cells, CL, List.map_cons, List.map_nil, Nat.add_one_ne_zero, ↓reduceIte,
    List.cons.injEq, and_true]
  refine ⟨by rw [r0, getD_take_lt (by omega)], h0, h1', r1, by rw [h3, hy], by rw [h27, hy, krStep_eq],
    by rw [h41, hy, krStep_eq], ?_, ?_, hio, p9⟩
  · rw [h5, ecb, b92, ptr_mul_gen_pow, ptr_mul_gen_pow]
    exact congrArg ptr (by omega)
  · rw [h7, epn, b92, ptr_mul_gen_pow, ptr_mul_gen_pow]
    exact congrArg ptr (by ring)

/-- **The frames are the callees.** -/
theorem calls_match (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) :
    CallsMatch (D.σA fs cert rd A fp outs) (flatCalls vkPre (D.σA fs cert rd A fp outs))
      (D.kidsAt fs cert A fp fps outs dems) outs := by
  obtain ⟨l12, -, l14, lc⟩ := calls_lengths
  have hkl := kidsA_length (D := D) (fs := fs) (cert := cert) (A := A) (fp := fp)
  have hlen : (D.kidsAt fs cert A fp fps outs dems).length = 15 := by
    rw [kidsAt, length_atAllO _ _ _ _ _ _ _ (by rw [hc.fps_len, hkl]) (by rw [hc.outs_len, hkl])
      (by rw [hc.dems_len, hkl]), hkl]
  obtain ⟨e652, e678, n709, e710, e712, e714, e706, e719, e720, e721, e722⟩ := u_open h hc hl
  obtain ⟨h11, -⟩ := u_head h hc
  obtain ⟨-, -, -, -, -, -, -, p7, -, -⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd)
    (A := A) (fp := fp) (outs := outs)
  obtain ⟨b53, -, -, b679⟩ := u_bases (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp)
    (outs := outs)
  rw [flatCalls, vkPre_callSF]
  refine callsMatch_ofI (by rw [List.length_map, lc, hlen]) (by rw [hlen, hc.outs_len])
    fun i hi hci ho ↦ ?_
  rw [hlen] at hi
  obtain ⟨ef, et, ea⟩ := atAllO_fields (D.kidsA fs cert A fp) [] [] [] fps outs dems i
    (by have := hlen; simp only [kidsAt] at this; omega) (by rw [hkl]; exact hi)
  simp only [kidsAt] at ef et ea ⊢
  rw [ef, et, ea, List.nil_append, List.getElem_map, ← List.getD_eq_getElem vkCalls default (by rw [lc]; exact hi),
    ← List.getD_eq_getElem _ ([], []) ho]
  simp only [kidsA]
  by_cases hk : i < 12
  · rw [kids_layer _ _ _ _ _ _ hk]
    have hd : vkCalls.getD i default = (none, (vkCalls.getD i default).2.1, (vkCalls.getD i default).2.2.1,
        (vkCalls.getD i default).2.2.2) := by interval_cases i <;> rfl
    rw [hd]
    refine ⟨by interval_cases i <;> rfl, rfl, fun _ ↦ ⟨?_, ?_⟩⟩
    · show (vkCalls.getD i default).2.2.1.map _ = _
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · exact layer0_args h hc
      · exact layerK_args h hc hl hi1 hk
    · show (vkCalls.getD i default).2.2.2.map _ = _
      refine rets_map (by omega) ?_
      rw [layer_rets_len hc hk, layers_rets i hk]
  · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
    · rw [kids_12]
      refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩⟩
      · show [D.σA fs cert rd A fp outs (.n v% "fs0@13~4"), D.σA fs cert rd A fp outs (.n v% "cursor@13"),
          D.σA fs cert rd A fp outs (.n v% "value@1"), D.σA fs cert rd A fp outs (.n v% "z_vals")] = _
        rw [b679, e652, e678, p7]; rfl
      · show (vkCalls.getD 12 default).2.2.2.map _ = _
        exact rets_map (by norm_num) (by rw [u_kid4 hc, l12]; rfl)
    · rw [kids_13]
      refine ⟨rfl, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
      · show decide (D.σA fs cert rd A fp outs (.n v% "s45#1") ≠ 0) = true
        exact decide_eq_true n709
      · show [D.σA fs cert rd A fp outs (.n v% "s45#2"), D.σA fs cert rd A fp outs (.n v% "pack_g"),
          D.σA fs cert rd A fp outs (.n v% "rounds"), D.σA fs cert rd A fp outs (.n v% "s45#4"),
          D.σA fs cert rd A fp outs (.n v% "last_point"), D.σA fs cert rd A fp outs (.n v% "s45#6")] = _
        rw [e710, h11, b53, e712, e706, e714]
        simp only [kidL, rounds_len h, nm]
      · show ([] : List V).map _ = _
        have ho := ctx_out hc (k := 13) (by omega)
        simp only [kidsA, kids_13, kidL, OlOut] at ho
        rw [ho.1]; rfl
    · rw [kids_14]
      refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩⟩
      · show [D.σA fs cert rd A fp outs (.n v% "opened_fs"), D.σA fs cert rd A fp outs (.n v% "sp@2~4"),
          D.σA fs cert rd A fp outs (.n v% "opened_value"), D.σA fs cert rd A fp outs (.n v% "slot_z")] = _
        rw [e720, e721, e722, e719]; rfl
      · show (vkCalls.getD 14 default).2.2.2.map _ = _
        obtain ⟨q, hq, -⟩ := ctx_kid6 hc
        exact rets_map (by norm_num) (by rw [hq, l14]; rfl)

end VkData

end
end LeanVM.Guest.B1.VerifySub
