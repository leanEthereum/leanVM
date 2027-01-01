/-
  LeanVM.Guest.B1.KeccakGkr.VkCR1

  `verify_keccak`'s callees' results and words, on the layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCM
public import LeanVM.Guest.B1.KeccakGkr.VkCK
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.B1.KeccakGkr.VkSpec
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Keccak.Rmfe
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The callees' results, the words' lengths

* `outsOk_atAllO_getD`, `outRegion_atAllO_getD`: callee `k`'s results satisfy its `Out` at the
  frame pointers up to its own, and its returned layout is in the callees' out region.
* On the layout (`Ctx`): layer `k`'s results (`ctx_layer`), the plain rounds over the slot's
  (`ctx_kid6`), the opening loop's demand (`ctx_kidL`); the values of the parameters
  (`σA_param`), of an allocation (`σA_alloc`, `σA_allocDyn`) and of a callee's return
  (`σA_oracle_ret`, `w_ret`).
* The words' lengths: `xs_len`, `claims_len`, `vkEqTab_len`, `point_len`; the buffers placed
  (`bufA_eq`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Callees placed -/

theorem lastFp_take {l : List ℕ} {k : ℕ} (hk : k < l.length) : lastFp (l.take (k + 1)) = l.getD k 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, lastFp_concat,
    List.getD_eq_getElem _ _ hk]

/-- **Callee `k`'s results satisfy its `Out`**, at the frame pointers up to its own. -/
theorem outsOk_atAllO_getD : ∀ (pre : List ℕ) (po : List (List E × Main.Layout)) (pd : List Main.Layout)
    (ks : List KidO) (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout),
    fps.length = ks.length → outs.length = ks.length → dems.length = ks.length →
    OutsOk (atAllO pre po pd ks fps outs dems) outs → ∀ k (hk : k < ks.length), ks[k].taken = true →
    ks[k].Out (pre ++ fps.take (k + 1)) (outs.getD k ([], [])).1 (outs.getD k ([], [])).2 (dems.getD k [])
  | _, _, _, [], _, _, _, _, _, _, _, _, hk, _ => absurd hk (by simp)
  | pre, po, pd, c :: ks, p :: ps, o :: os, d :: ds, _, _, _, ho, 0, _, ht => by
    simp only [atAllO, OutsOk, KidO.at] at ho
    simpa using ho.1 (by simpa using ht)
  | pre, po, pd, c :: ks, p :: ps, o :: os, d :: ds, h1, h2, h3, ho, k + 1, hk, ht => by
    simp only [atAllO, OutsOk] at ho
    have := outsOk_atAllO_getD (pre ++ [p]) (po ++ [o]) (pd ++ [d]) ks ps os ds (by simpa using h1)
      (by simpa using h2) (by simpa using h3) ho.2 k (by simpa using hk) (by simpa using ht)
    simpa [List.take_succ_cons] using this
  | _, _, _, _ :: _, [], _, _, h1, _, _, _, _, _, _ => by simp at h1
  | _, _, _, _ :: _, _ :: _, [], _, _, h2, _, _, _, _, _ => by simp at h2
  | _, _, _, _ :: _, _ :: _, _ :: _, [], _, _, h3, _, _, _, _ => by simp at h3

/-- **Callee `k`'s returned layout is in the callees' out region.** -/
theorem outRegion_atAllO_getD : ∀ (pre : List ℕ) (po : List (List E × Main.Layout)) (pd : List Main.Layout)
    (ks : List KidO) (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout),
    fps.length = ks.length → outs.length = ks.length → dems.length = ks.length →
    ∀ k (hk : k < ks.length), ks[k].taken = true → ∀ i, Main.RegionL (outs.getD k ([], [])).2 i →
    outRegion (atAllO pre po pd ks fps outs dems) outs i
  | _, _, _, [], _, _, _, _, _, _, _, hk, _, _, _ => absurd hk (by simp)
  | pre, po, pd, c :: ks, p :: ps, o :: os, d :: ds, _, _, _, 0, _, ht, i, hr => by
    simp only [atAllO, outRegion, KidO.at]
    exact Or.inl ⟨by simpa using ht, by simpa using hr⟩
  | pre, po, pd, c :: ks, p :: ps, o :: os, d :: ds, h1, h2, h3, k + 1, hk, ht, i, hr => by
    simp only [atAllO, outRegion]
    exact Or.inr (outRegion_atAllO_getD (pre ++ [p]) (po ++ [o]) (pd ++ [d]) ks ps os ds (by simpa using h1)
      (by simpa using h2) (by simpa using h3) k (by simpa using hk) (by simpa using ht) i (by simpa using hr))
  | _, _, _, _ :: _, [], _, _, h1, _, _, _, _, _, _, _ => by simp at h1
  | _, _, _, _ :: _, _ :: _, [], _, _, h2, _, _, _, _, _, _ => by simp at h2
  | _, _, _, _ :: _, _ :: _, _ :: _, [], _, _, h3, _, _, _, _, _ => by simp at h3

theorem ptr_mul_gen_pow (a j : ℕ) : ptr a * gen ^ j = ptr (a + j) := by
  show ptr a * gen ^ j = ofK (Parameters.addressOfIndex (a + j))
  rw [gen_pow_eq_ofK, ← ofK_mul, Parameters.addressOfIndex, Parameters.addressOfIndex,
    Parameters.addressOfIndex, pow_add]

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

theorem kidsA_length : (D.kidsA fs cert A fp).length = 15 := kids_length _ _ _ _ _ _

theorem kidsA_taken {k : ℕ} (hk : k < (D.kidsA fs cert A fp).length) : (D.kidsA fs cert A fp)[k].taken = true := by
  simp only [kidsA] at hk ⊢
  rw [kids_length] at hk
  by_cases h12 : k < 12
  · rw [kids_layer _ _ _ _ _ _ h12]; rfl
  · obtain rfl | rfl | rfl : k = 12 ∨ k = 13 ∨ k = 14 := by omega
    · rw [kids_12]; rfl
    · rw [kids_13]; rfl
    · rw [kids_14]; rfl

/-- **Callee `k`'s results satisfy its `Out`** on the layout. -/
theorem ctx_out (hc : D.Ctx fs cert κ rd A fp fps outs dems) {k : ℕ} (hk : k < 15) :
    ((D.kidsA fs cert A fp)[k]'(by rw [kidsA_length]; exact hk)).Out (fps.take (k + 1))
      (outs.getD k ([], [])).1 (outs.getD k ([], [])).2 (dems.getD k []) := by
  have := outsOk_atAllO_getD [] [] [] (D.kidsA fs cert A fp) fps outs dems
    (by rw [hc.fps_len, kidsA_length]) (by rw [hc.outs_len, kidsA_length])
    (by rw [hc.dems_len, kidsA_length]) hc.outs_ok k (by rw [kidsA_length]; exact hk) (kidsA_taken _)
  simpa using this

/-- Callee `k`'s returned layout is in the callees' out region. -/
theorem ctx_outRegion (hc : D.Ctx fs cert κ rd A fp fps outs dems) {k : ℕ} (hk : k < 15) {i : ℕ}
    (hr : Main.RegionL (outs.getD k ([], [])).2 i) : outRegion (D.kidsAt fs cert A fp fps outs dems) outs i :=
  outRegion_atAllO_getD [] [] [] (D.kidsA fs cert A fp) fps outs dems (by rw [hc.fps_len, kidsA_length])
    (by rw [hc.outs_len, kidsA_length]) (by rw [hc.dems_len, kidsA_length]) k (by rw [kidsA_length]; exact hk)
    (kidsA_taken _) i hr

/-- **Layer `k`'s results**: the address of its `β` run and the cursor; its buffers from
`layBase fs fps k` and the run. -/
theorem ctx_layer (hc : D.Ctx fs cert κ rd A fp fps outs dems) {k : ℕ} (hk : k < 12) :
    (outs.getD k ([], [])).1 = (D.layer k).rets (ptr (A.curE + D.lcur k))
      (ptr (layRunAt cert (firstOf k) (fps.getD k 0))) ∧
    ∃ rp : ℕ → E, (outs.getD k ([], [])).2 = layerBufs (D.layer k) (firstOf k) (ptr (A.curE + D.lcur k)) rp
      (layBase fs fps k) ++ [(layRunAt cert (firstOf k) (fps.getD k 0), cellsList ((D.layer k).betaSt (firstOf k)))] :=
          by
  have ho := ctx_out hc (k := k) (by omega)
  have hl : k < fps.length := by rw [hc.fps_len]; omega
  simp only [kidsA, kids_layer _ _ _ _ _ _ hk, layKid, lastFp_take hl] at ho
  exact ⟨ho.1.1, ho.1.2⟩

/-- **The plain rounds over the slot's results**: the address of their run, the cursor. -/
theorem ctx_kid6 (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ∃ q, (outs.getD 14 ([], [])).1 = [ptr q, ptr (A.curE + D.lcur 12 + 8 + 2 * D.nm) * gen ^ (2 * 6), D.P6.2.1] ∧
      (outs.getD 14 ([], [])).2 = [(q, cellsList D.P6.2.2.state)] := by
  have ho := ctx_out hc (k := 14) (by omega)
  simp only [kidsA, kids_14, kid6, RunOut] at ho
  obtain ⟨⟨q, h1, h2⟩, -⟩ := ho
  exact ⟨q, by simpa using h1, h2⟩

/-- **The opening loop's demand**: `5m` words after the first record. -/
theorem ctx_kidL (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ∃ ws : List E, dems.getD 13 [] = [(vkB53 fs fp + 5, ws)] ∧ ws.length = 5 * D.rounds.length := by
  have ho := ctx_out hc (k := 13) (by omega)
  simp only [kidsA, kids_13, kidL, OlOut] at ho
  obtain ⟨-, _, ws, -, -, h3, h4, -⟩ := ho
  exact ⟨ws, h3, h4⟩

/-! ## Lengths -/

theorem slotBits6 : qkeccakSlotBits = 6 := by decide

theorem ms_len (h : D.Ok) : D.ms.length = D.τ + 6 := by
  rw [h.2.2.2.2.2.2.1, slotBits6]

theorem point_len (h : D.Ok) : D.point.length = D.τ + 6 := by
  rw [point, P, plainRun_length, ms_len h]

theorem ltXs_layer (h : D.Ok) {T : LT} (hT : T ∈ D.Ts) : (ltXs T).length = 83 + 2 * D.ny := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hT
  have hk12 : k < 12 := by rw [ok_Ts h] at hk; exact hk
  have e : ltXs D.Ts[k] = (D.layer k).xs := by
    rw [show D.Ts[k] = D.T k by simp [T, List.getElem?_eq_getElem hk]]; rfl
  have hok := D.layer_ok h hk12
  rw [e, LayerData.xs_length hok.product_len hok.pack_len hok.local_len, D.layer_y h (by omega), ny]
  omega

/-- **The words the run reads**: the twelve layers', the opening's messages, the slices. -/
theorem xs_len (h : D.Ok) : D.xs.length = D.lcur 12 + 2 * (D.τ + 6) + 64 := by
  have hT : (D.Ts.flatMap ltXs).length = 12 * (83 + 2 * D.ny) := by
    rw [List.length_flatMap, List.map_congr_left (fun T hT ↦ ltXs_layer h hT), List.map_const',
      List.sum_replicate, ok_Ts h, smul_eq_mul]
  have hs : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
  simp only [xs, List.length_append, List.length_singleton, hT, flatMap_pairs_length, ms_len h, hs, lcur]

theorem claims_len (h : D.Ok) (rhoE wtsE : ℕ) (pre : List ℕ) : (D.claims fs rhoE wtsE pre).length = 286 := by
  have h22 : ∀ k ∈ List.range 12, (D.outWs fs pre k).length = 22 := fun k _ ↦ by
    have hmu : ((D.layer k).next (firstOf k)).mu.length = 16 :=
      LeanVM.Protocol.KeccakGkr.keccakInstanceWeights_length _
    simp [outWs, LayerData.outW, hmu]
  rw [claims, List.length_append, List.length_flatMap, List.map_congr_left h22, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul]
  simp [cw0, c0_mu h]

theorem vkEqTab_len (h : D.Ok) : (vkEqTab (D.inst.take 4) 4).length = 30 := by
  have h4 := inst4 h
  simp [vkEqTab, List.range_succ, eqKernel_length, List.length_take, h4]

theorem bufA_eq : D.bufA fs A fp fps outs dems =
    [(vkB53 fs fp, (D.rec0 A.curE outs ++ ((dems.getD 13 []).headD (0, [])).2).take (5 * D.ny)),
      (D.b92 fs fp, (D.claims fs A.rhoE A.wtsE fps).take 286),
      (D.b96 fs fp, (vkEqTab (D.inst.take 4) 4).take 30)] := by
  simp [bufA, bufL, bases, vkSizes, ownA, own, b92, b96, Nat.add_assoc]

/-! ## Values -/

theorem σA_param {i : ℕ} (hi : i < vkNParams) :
    D.σA fs cert rd A fp outs (.n i) = (D.argsA A).getD i 0 :=
  vk_param rfl hi

/-- A call's return. -/
def retB (i : ℕ) : Stmt → Bool
  | .call _ _ rets => rets.any fun v ↦ v.idx == i
  | _ => false

theorem σA_oracle_ret {i : ℕ} (h : vkT.any (retB i) = true) :
    D.σA fs cert rd A fp outs (.n i) = D.w fs cert fp outs i := by
  obtain ⟨s, hs, hb⟩ := List.any_eq_true.mp h
  cases s with
  | call f args rets =>
    obtain ⟨v, hv, he⟩ := List.any_eq_true.mp (show rets.any (fun v ↦ v.idx == i) = true from hb)
    have hg := vk_good (rd := rd) (w := D.w fs cert fp outs) (args := D.argsA A) rfl hs rfl v hv
    rw [beq_iff_eq] at he
    rw [σA, ← he, ← vkσ_idx]
    exact hg
  | _ => simp [retB] at hb

theorem σA_allocDyn {d n : ℕ} (h : Stmt.atom (.hint (.allocDyn (.n d) (.n n))) ∈ vkT) :
    D.σA fs cert rd A fp outs (.n d) = D.w fs cert fp outs d :=
  vk_good (rd := rd) (w := D.w fs cert fp outs) (args := D.argsA A) rfl h rfl

theorem σA_alloc {d n : ℕ} (h : Stmt.atom (.hint (.alloc (.n d) n)) ∈ vkT) :
    D.σA fs cert rd A fp outs (.n d) = D.w fs cert fp outs d :=
  vk_good (rd := rd) (w := D.w fs cert fp outs) (args := D.argsA A) rfl h rfl

/-- A callee's return as the oracle names it. -/
theorem w_ret {i k j : ℕ}
    (hs : ¬(14 ≤ i ∧ i < 19) ∧ ¬i = v% "rounds" ∧ ¬i = v% "claims" ∧ ¬i = v% "inst_tree" ∧ ¬i = step0I ∧
        ¬i = v% "fs0@13~4" ∧ ¬i = vkE + 6)
    (hf : vkRetTab.find? (fun r ↦ r.1 == i) = some (i, k, j)) :
    D.w fs cert fp outs i = (outs.getD k ([], [])).1.getD j 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  simp only [w, h1, h2, h3, h4, h5, h6, h7, hf, ↓reduceIte]

end VkData

end
end LeanVM.Guest.B1.VerifySub
