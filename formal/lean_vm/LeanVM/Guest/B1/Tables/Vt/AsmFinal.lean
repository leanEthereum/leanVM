/-
  LeanVM.Guest.B1.Tables.Vt.AsmFinal

  The table sumcheck's final check: the specification's terminal value of the table loop, over
  the guest's evaluations and the bus forms, is the guest's final claim.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.AsmForms
import LeanVM.Guest.B1.Tables.Vt.Air
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.Vt.SpecPhase
import LeanVM.Protocol.EndToEnd.Complete.TableMath
public import LeanVM.Guest.B1.Eq.MeaningP
import LeanVM.Guest.B1.Tables.Vt.PullSels
import LeanVM.Guest.B1.Tables.Vt.AsmRun
import LeanVM.Guest.B1.Tables.Vt.SelsAll
import LeanVM.Guest.B1.Tables.Vt.Shared

/-!
# The table weights

The table sumcheck's point is its challenges `pts` reversed. A table of height `h ≤ n` weighs
`Π_{v<h} (1 + e_v + r_v) · Π_{h≤v<n} r_v` (`getD_tableWeights`); the guest computes the product of
the first `n - h` challenges (`cprod`) times the prefix weight `Π_{v<h} (r_v + (1 + e_v))` (`peq`):
`vt_weight`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (weightFactor getD_tableWeights)
open Finset

@[expose] public section

theorem vt_list_prod_range : ∀ l : List E, l.prod = ∏ i ∈ range l.length, l.getD i 0
  | [] => by simp
  | a :: l => by
    rw [List.prod_cons, vt_list_prod_range l, List.length_cons, prod_range_succ']
    simp [mul_comm]

theorem vt_foldl_mul (l : List E) (s : E) : l.foldl (· * ·) s = s * l.prod := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, List.prod_cons]; ring

/-- The prefix weight of `r` against `1 + e`. -/
theorem vt_prefixProd (r e : List E) {n h : ℕ} (hr : r.length = n) (he : n ≤ e.length)
    (hh : h ≤ n) :
    prefixProd 1 r ((e.map (1 + ·)).take n) h =
      ∏ v ∈ range h, (1 + e.getD v 0 + r.getD v 0) := by
  rw [prefixProd, vt_foldl_mul, one_mul, vt_list_prod_range]
  have hl : (List.zipWith (· + ·) (r.take h) (((e.map (1 + ·)).take n).take h)).length = h := by
    simp; omega
  rw [hl]
  refine prod_congr rfl fun v hv ↦ ?_
  have hv' := mem_range.mp hv
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [List.getElem_zipWith, List.getElem_take, List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  ring

/-- The running product of the first `n - h` challenges. -/
theorem vt_cprod (pts : List E) {n h : ℕ} (hn : pts.length = n) (hh : h ≤ n) :
    (pts.take (n - h)).prod = ∏ k ∈ range (n - h), pts.reverse.getD (h + k) 0 := by
  rw [vt_list_prod_range, List.length_take, show min (n - h) pts.length = n - h by omega,
    ← prod_range_reflect]
  refine prod_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_take, List.getElem_reverse]
  congr 1
  omega

/-- **A table's weight** at the reversed challenges is the guest's `cprod · peq`. -/
theorem vt_weight (heights : List ℕ) (e pts : List E) {n t : ℕ} (hn : pts.length = n)
    (he : n ≤ e.length) (ht : t < heights.length) (hh : heights.getD t 0 ≤ n) :
    (tableWeights heights e pts.reverse).getD t 0 =
      (pts.take (n - heights.getD t 0)).prod *
        prefixProd 1 pts.reverse ((e.map (1 + ·)).take n) (heights.getD t 0) := by
  rw [getD_tableWeights _ _ _ _ ht, List.length_reverse, hn,
    vt_prefixProd _ _ (by simp [hn]) he hh, vt_cprod pts hn hh]
  set h := heights.getD t 0
  rw [show n = h + (n - h) by omega, prod_range_add, mul_comm]
  rw [show h + (n - h) - h = n - h by omega]
  congr 1
  · refine prod_congr rfl fun k _ ↦ ?_
    simp [weightFactor]
  · refine prod_congr rfl fun v hv ↦ ?_
    simp [weightFactor, mem_range.mp hv]

end
end LeanVM.Guest.B1.Tables

/-!
# The final check

`vt_weight_guest`: a table's weight at the reversed challenges is the guest's `cprod[g^n/τ]` times
`peq[τ]`. `vt_xi_pow`: the batching challenge's powers. `vt_asm_final_acc`: `termsPure`'s terminal
value over the six tables (the weights times the `JUMP` and `KECCAK` constraints and the three
forms, batched by `ξ⁰ .. ξ¹⁰` and `ξ¹¹, ξ¹², ξ¹³`) is the guest's `air_acc`, on the window `VtF` given what is read
outside it; `vt_asm_final`: it is the guest's value `claim`, the sumcheck's final claim it checks.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure length_tableWeights jumpConstraints_eq
  refNConstraints blockSel)

@[expose] public section

/-- **A table's weight**, the guest's way. -/
theorem vt_weight_guest {rd : Reader} {σ : Val} {point pts : List E} {n : ℕ}
    (hpl : pts.length = n) (hnp : n ≤ point.length)
    (hcp : ∀ j ≤ n, LoadHolds rd (σ (.n (val% «verify_tables» "zc_cprod"))) j (pts.take j).prod)
    (hpe : EqPrefix rd (σ (.n (val% «verify_tables» "zc_peq"))) 1 (σ (.n (val% «verify_tables» "chi"))) (σ (.n (val% «verify_tables» "zeta1"))) n)
    (hchi : ∀ i < n, LoadHolds rd (σ (.n (val% «verify_tables» "chi"))) (n - 1 - i) (pts.getD i 0))
    (hz1 : ReadsAt rd (σ (.n (val% «verify_tables» "zeta1"))) (point.map (1 + ·))) (hgn : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n)
    {heights : List ℕ} {t : ℕ} (ht : t < heights.length) (hh : heights.getD t 0 ≤ n)
    {x τv cp pe : E} (hx : σ (.n (val% «verify_tables» "g_zc_n")) = x * τv) (hτv : τv = gen ^ heights.getD t 0)
    (hcpL : LoadHolds rd (σ (.n (val% «verify_tables» "zc_cprod")) * x) 0 cp) (hpeL : LoadHolds rd (σ (.n (val% «verify_tables» "zc_peq")) * τv) 0 pe) :
    (tableWeights heights point pts.reverse).getD t 0 = cp * pe := by
  set hg := heights.getD t 0
  have hxv : x = gen ^ (n - hg) := by
    have e : x * gen ^ hg = gen ^ (n - hg) * gen ^ hg := by
      rw [← pow_add, Nat.sub_add_cancel hh, ← hgn, hx, hτv]
    exact mul_right_cancel₀ (pow_ne_zero _ gen_ne_zero) e
  rw [hxv, loadHolds_mul_gen_pow, Nat.add_zero] at hcpL
  have ecp := loadHolds_unique hcpL (hcp (n - hg) (by omega))
  rw [hτv, loadHolds_mul_gen_pow, Nat.add_zero] at hpeL
  obtain ⟨as, bs, hal, hbl, has, hbs, hpre⟩ := hpe
  have hchiR : ReadsAt rd (σ (.n (val% «verify_tables» "chi"))) pts.reverse := fun k hk ↦ by
    simp only [List.length_reverse] at hk
    have := hchi (n - 1 - k) (by omega)
    rw [show n - 1 - (n - 1 - k) = k by omega, List.getD_eq_getElem _ _ (by omega)] at this
    rw [List.getElem_reverse]
    convert this using 2
    omega
  have eas : as = pts.reverse := tbReadsAt_unique has hchiR (by simp; omega)
  have ebs : bs = (point.map (1 + ·)).take n :=
    tbReadsAt_unique hbs (tbReadsAt_take hz1 n) (by simp; omega)
  have epe := loadHolds_unique hpeL (hpre hg hh)
  rw [vt_weight heights point pts hpl hnp ht hh, ecp, epe, eas, ebs]

/-- The batching challenge's powers `ξ^0 .. ξ^13`. -/
theorem vt_xi_pow {rd : Reader} {σ : Val} (h : VtP rd σ) :
    ∀ k < 14, σ (.n ((val% «verify_tables» "zc_xi_pows[0]") + k)) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ k := by
  have a0 := h.atomAt 1911 (.const (.n (val% «verify_tables» "zc_xi_pows[0]")) (word 1 0)) (by decide +kernel)
  have a1 := h.atomAt 1912 (.mul (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "zc_xi_pows[0]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a2 := h.atomAt 1913 (.mul (.n (val% «verify_tables» "zc_xi_pows[2]")) (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a3 := h.atomAt 1914 (.mul (.n (val% «verify_tables» "zc_xi_pows[3]")) (.n (val% «verify_tables» "zc_xi_pows[2]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a4 := h.atomAt 1915 (.mul (.n (val% «verify_tables» "zc_xi_pows[4]")) (.n (val% «verify_tables» "zc_xi_pows[3]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a5 := h.atomAt 1916 (.mul (.n (val% «verify_tables» "zc_xi_pows[5]")) (.n (val% «verify_tables» "zc_xi_pows[4]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a6 := h.atomAt 1917 (.mul (.n (val% «verify_tables» "zc_xi_pows[6]")) (.n (val% «verify_tables» "zc_xi_pows[5]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a7 := h.atomAt 1918 (.mul (.n (val% «verify_tables» "zc_xi_pows[7]")) (.n (val% «verify_tables» "zc_xi_pows[6]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a8 := h.atomAt 1919 (.mul (.n (val% «verify_tables» "zc_xi_pows[8]")) (.n (val% «verify_tables» "zc_xi_pows[7]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a9 := h.atomAt 1920 (.mul (.n (val% «verify_tables» "zc_xi_pows[9]")) (.n (val% «verify_tables» "zc_xi_pows[8]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a10 := h.atomAt 1921 (.mul (.n (val% «verify_tables» "zc_xi_pows[10]")) (.n (val% «verify_tables» "zc_xi_pows[9]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a11 := h.atomAt 1922 (.mul (.n (val% «verify_tables» "zc_xi_pows[11]")) (.n (val% «verify_tables» "zc_xi_pows[10]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a12 := h.atomAt 1923 (.mul (.n (val% «verify_tables» "zc_xi_pows[12]")) (.n (val% «verify_tables» "zc_xi_pows[11]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a13 := h.atomAt 1924 (.mul (.n (val% «verify_tables» "zc_xi_pows[13]")) (.n (val% «verify_tables» "zc_xi_pows[12]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  simp only [Atom.Holds] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  have step : ∀ k < 13, σ (.n ((val% «verify_tables» "zc_xi_pows[0]") + (k + 1))) =
      σ (.n ((val% «verify_tables» "zc_xi_pows[0]") + k)) * σ (.n (val% «verify_tables» "nxt[0]@3")) := by
    intro k hk
    interval_cases k
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
    · exact a8
    · exact a9
    · exact a10
    · exact a11
    · exact a12
    · exact a13
  intro k hk
  induction k with
  | zero => simpa [word_one] using a0
  | succ k ih => rw [step k (by omega), ih (by omega), pow_succ]

theorem vt_tables_six : tables = [tables.getD 0 default, tables.getD 1 default,
    tables.getD 2 default, tables.getD 3 default, tables.getD 4 default, tables.getD 5 default] :=
  rfl

theorem vt_nConstraints_each : (tables.getD 0 default).nConstraints = 0 ∧
    (tables.getD 1 default).nConstraints = 0 ∧ (tables.getD 2 default).nConstraints = 0 ∧
    (tables.getD 3 default).nConstraints = 0 ∧ (tables.getD 4 default).nConstraints = 2 ∧
    (tables.getD 5 default).nConstraints = 9 := by
  have h := refNConstraints
  rw [vt_tables_six] at h
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem vt_constraints (ev : List E) : (tables.getD 0 default).constraints ev = [] ∧
    (tables.getD 1 default).constraints ev = [] ∧ (tables.getD 2 default).constraints ev = [] ∧
    (tables.getD 3 default).constraints ev = [] ∧
    (tables.getD 4 default).constraints ev = jumpConstraints ev ∧
    (tables.getD 5 default).constraints ev = keccakConstraints ev :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `KECCAK` table's constraints, column by column: the capacity lanes from column `33` follow
the previous row's from column `93` through the link of the flag columns `111` and `112`, and a
left node's lane `7` low half (column `137`) plus the previous row's piece (column `101`) vanishes
where the `nodeL` flag (column `116`) is set. -/
theorem vt_keccakConstraints (ev : List E) : keccakConstraints ev =
    [ev.getD 33 0 + (ev.getD 111 0 + ev.getD 112 0) * ev.getD 93 0,
      ev.getD 34 0 + (ev.getD 111 0 + ev.getD 112 0) * ev.getD 94 0,
      ev.getD 35 0 + (ev.getD 111 0 + ev.getD 112 0) * ev.getD 95 0,
      ev.getD 36 0 + (ev.getD 111 0 + ev.getD 112 0) * ev.getD 96 0,
      ev.getD 37 0 + (ev.getD 111 0 + ev.getD 112 0) * ev.getD 97 0,
      ev.getD 38 0 + (ev.getD 111 0 + ev.getD 112 0) * ev.getD 98 0,
      ev.getD 39 0 + (ev.getD 111 0 + ev.getD 112 0) * ev.getD 99 0,
      ev.getD 40 0 + (ev.getD 111 0 + ev.getD 112 0) * ev.getD 100 0,
      ev.getD 116 0 * (ev.getD 137 0 + ev.getD 101 0)] := by
  have h1 : keccakInw = 106 := by decide +kernel
  have h2 : keccakIn = 16 := by decide +kernel
  have h3 : keccakPrev = 76 := by decide +kernel
  have h4 : iwLo16In7 = 31 := by decide +kernel
  simp only [keccakConstraints, h1, h2, h3, h4, keccakFlagContEven, keccakFlagContOdd, keccakFlagNodeL,
    show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, Nat.reduceAdd]

/-- **The final check**: `termsPure`'s terminal value over the six tables is the guest's
`air_acc`. -/
theorem vt_asm_final_acc {rd : Reader} {σ : Val} (hV : VtF rd σ) (bc : List K)
    (hbc : bc.length = 2 ^ 23) {point : List E} {lm : ℕ} {rows : List ℕ} (hr : rows.length = 6)
    (hkbt : ∀ t < 6, σ (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ vtHt rows t)
    (hP : ∀ i < 38, σ (.n (vtPushPadData.getD i default).2.2.1) =
      blockSel (vtSizesP lm (vtHt rows)) point.length (3 + i) point)
    (hC : ∀ i < 32, σ (.n (vtCountPadData.getD i default).2.2.1) =
      blockSel (vtSizesC (vtHt rows)) point.length i point)
    (hpull : VtPullSelsH σ)
    (hz1 : ReadsAt rd (σ (.n (val% «verify_tables» "zeta1"))) (point.map (1 + ·)))
    (hxi : ∀ k < 14, σ (.n ((val% «verify_tables» "zc_xi_pows[0]") + k)) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ k)
    {weights : List E} (hwl : weights.length = 16)
    (hW : ReadsAt rd (σ (.n (val% «verify_tables» "fp_w"))) weights) {n : ℕ}
    (hgn : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hhn : ∀ t < 6, vtHt rows t ≤ n) (hnp : n ≤ point.length)
    {pts : List E} (hpl : pts.length = n)
    (hcp : ∀ j ≤ n, LoadHolds rd (σ (.n (val% «verify_tables» "zc_cprod"))) j (pts.take j).prod)
    (hpe : EqPrefix rd (σ (.n (val% «verify_tables» "zc_peq"))) 1 (σ (.n (val% «verify_tables» "chi"))) (σ (.n (val% «verify_tables» "zeta1"))) n)
    (hchi : ∀ i < n, LoadHolds rd (σ (.n (val% «verify_tables» "chi"))) (n - 1 - i) (pts.getD i 0)) :
    (termsPure ((powers (σ (.n (val% «verify_tables» "nxt[0]@3"))) 14).take 11) ((powers (σ (.n (val% «verify_tables» "nxt[0]@3"))) 14).drop 11) pts.reverse
      (List.zip (vtRows (tableHeightsOf rows)
        (vtAcc2 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point
          [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4")))
          (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s47.u0.s5#0"))) (σ (.n (val% «verify_tables» "s47.u1.s5#0")))
          (σ (.n (val% «verify_tables» "s47.u2.s5#0")))).1 point pts) (vtEvsT σ)) 0 0 []).1 =
      σ (.n (val% «verify_tables» "air_acc@6")) := by
  set F := (vtAcc2 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point
          [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4")))
          (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s47.u0.s5#0"))) (σ (.n (val% «verify_tables» "s47.u1.s5#0")))
          (σ (.n (val% «verify_tables» "s47.u2.s5#0")))).1 with hF
  have hFv : ∀ t < 6, (F.getD t []).map (·.evaluate ((vtEvT σ t).getD · 0)) =
      (vtFV.getD t []).map fun v ↦ σ (.n v) := fun t ht ↦
    vt_forms_val hV bc hbc hr hP hC hpull hwl hW ht
  have hF7 := (vt_forms3_shape bc lm hr weights (σ (.n (val% «verify_tables» "beta"))) point
    [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4")))
    (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s47.u0.s5#0"))) (σ (.n (val% «verify_tables» "s47.u1.s5#0"))) (σ (.n (val% «verify_tables» "s47.u2.s5#0")))).1
  have hH7 : (tableHeightsOf rows).length = 6 := vt_tableHeightsOf_length hr
  set Wt := tableWeights (tableHeightsOf rows) point pts.reverse with hWt
  have hW7 : Wt.length = 6 := by rw [hWt, length_tableWeights, hH7]
  -- the weights
  have hwt : ∀ t < 6, ∀ {x cp pe : E}, σ (.n (val% «verify_tables» "g_zc_n")) = x * σ (.n ((val% «verify_tables» "kb[2]") + t)) →
      LoadHolds rd (σ (.n (val% «verify_tables» "zc_cprod")) * x) 0 cp →
      LoadHolds rd (σ (.n (val% «verify_tables» "zc_peq")) * σ (.n ((val% «verify_tables» "kb[2]") + t))) 0 pe →
      Wt.getD t 0 = cp * pe := by
    intro t ht x cp pe hx hcpL hpeL
    exact vt_weight_guest hpl hnp hcp hpe hchi hz1 hgn (by rw [hH7]; exact ht) (hhn t ht) hx
      (hkbt t ht) hcpL hpeL
  obtain ⟨x0, c0, p0, v0⟩ := vtAir0 hV
  obtain ⟨x1, c1, p1, v1⟩ := vtAir1 hV
  obtain ⟨x2, c2, p2, v2⟩ := vtAir2 hV
  obtain ⟨x3, c3, p3, v3⟩ := vtAir3 hV
  obtain ⟨x4, c4, p4, v4⟩ := vtAir4 (ev := ((vtEvT σ 4).getD · 0)) hV (vt_hev4 σ)
  obtain ⟨x5, c5, p5, v5⟩ := vtAir5 (ev := ((vtEvT σ 5).getD · 0)) hV (vt_hev5 σ) (vt_hidx5 σ)
  have w0 := hwt 0 (by norm_num) x0 c0 p0
  have w1 := hwt 1 (by norm_num) x1 c1 p1
  have w2 := hwt 2 (by norm_num) x2 c2 p2
  have w3 := hwt 3 (by norm_num) x3 c3 p3
  have w4 := hwt 4 (by norm_num) x4 c4 p4
  have w5 := hwt 5 (by norm_num) x5 c5 p5
  have f0 := hFv 0 (by norm_num)
  have f1 := hFv 1 (by norm_num)
  have f2 := hFv 2 (by norm_num)
  have f3 := hFv 3 (by norm_num)
  have f4 := hFv 4 (by norm_num)
  have f5 := hFv 5 (by norm_num)
  simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
    List.map_nil] at f0 f1 f2 f3 f4 f5
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := vt_nConstraints_each
  have xp : ∀ k < 14, σ (.n ((val% «verify_tables» "zc_xi_pows[0]") + k)) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ k := hxi
  have y0 : σ (.n (val% «verify_tables» "zc_xi_pows[0]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 0 := xp 0 (by norm_num)
  have y1 : σ (.n (val% «verify_tables» "zc_xi_pows[1]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 1 := xp 1 (by norm_num)
  have y2 : σ (.n (val% «verify_tables» "zc_xi_pows[2]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 2 := xp 2 (by norm_num)
  have y3 : σ (.n (val% «verify_tables» "zc_xi_pows[3]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 3 := xp 3 (by norm_num)
  have y4 : σ (.n (val% «verify_tables» "zc_xi_pows[4]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 4 := xp 4 (by norm_num)
  have y5 : σ (.n (val% «verify_tables» "zc_xi_pows[5]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 5 := xp 5 (by norm_num)
  have y6 : σ (.n (val% «verify_tables» "zc_xi_pows[6]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 6 := xp 6 (by norm_num)
  have y7 : σ (.n (val% «verify_tables» "zc_xi_pows[7]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 7 := xp 7 (by norm_num)
  have y8 : σ (.n (val% «verify_tables» "zc_xi_pows[8]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 8 := xp 8 (by norm_num)
  have y9 : σ (.n (val% «verify_tables» "zc_xi_pows[9]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 9 := xp 9 (by norm_num)
  have y10 : σ (.n (val% «verify_tables» "zc_xi_pows[10]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 10 := xp 10 (by norm_num)
  have y11 : σ (.n (val% «verify_tables» "zc_xi_pows[11]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 11 := xp 11 (by norm_num)
  have y12 : σ (.n (val% «verify_tables» "zc_xi_pows[12]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 12 := xp 12 (by norm_num)
  have y13 : σ (.n (val% «verify_tables» "zc_xi_pows[13]")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 13 := xp 13 (by norm_num)
  rw [vtRows, ← hWt, vt_six Wt hW7 0, vt_tables_six, vt_six (tableHeightsOf rows) hH7 0,
    vt_six F hF7 [], vtEvsT, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, termsPure, f0,
    f1, f2, f3, f4, f5, w0, w1, w2, w3, w4, w5, n0, n1, n2, n3, n4, n5,
    (vt_constraints _).1, (vt_constraints _).2.1, (vt_constraints _).2.2.1,
    (vt_constraints _).2.2.2.1, (vt_constraints _).2.2.2.2.1, (vt_constraints _).2.2.2.2.2,
    jumpConstraints_eq, vt_keccakConstraints]
  rw [vt_air_acc hV, v0, v1, v2, v3, v4, v5]
  simp only [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13,
    word_one, powers, powersFrom, dot, List.take, List.drop, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.foldl_cons, List.foldl_nil]
  ring

section
variable {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ)
include hμ

/-- **The final check.** -/
theorem vt_asm_final {rd : Reader} (hrd : rd.read = Lm.read) {σ : Val} (h : VtH rd σ) (bc : List K)
    (hbc : bc.length = 2 ^ 23) {point : List E}
    (hz : ReadsAt rd (σ (.n (val% «verify_tables» "zeta"))) point) (hmu : σ (.n (val% «verify_tables» "g_bus_mu")) = gen ^ point.length)
    (hml : point.length < 33) (hE : ExpTablesAt rd (σ (.n (val% «verify_tables» "g_squares"))))
    (hidxc : ReadsAt rd (σ (.n (val% «verify_tables» "idxc_tab"))) idxcList) {lm : ℕ} (hlm : lm ≤ 32)
    {rows : List ℕ} (hr : rows.length = 6) (hτ : ∀ t < 6, vtHt rows t < 33)
    (hkb : ∀ i < 8, σ (.n ((val% «verify_tables» "kb[0]") + i)) =
      gen ^ ([0, lm] ++ vtTauList (vtHt rows)).getD i 0)
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σ (.n (val% «verify_tables» "fp_w"))) weights) {n : ℕ}
    (hgn : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hhn : ∀ t < 6, vtHt rows t ≤ n) (hnp : n ≤ point.length)
    {pts : List E} (hpl : pts.length = n)
    (hcp : ∀ j ≤ n, LoadHolds rd (σ (.n (val% «verify_tables» "zc_cprod"))) j (pts.take j).prod)
    (hpe : EqPrefix rd (σ (.n (val% «verify_tables» "zc_peq"))) 1 (σ (.n (val% «verify_tables» "chi"))) (σ (.n (val% «verify_tables» "zeta1"))) n)
    (hchi : ∀ i < n, LoadHolds rd (σ (.n (val% «verify_tables» "chi"))) (n - 1 - i) (pts.getD i 0)) :
    (termsPure ((powers (σ (.n (val% «verify_tables» "nxt[0]@3"))) 14).take 11) ((powers (σ (.n (val% «verify_tables» "nxt[0]@3"))) 14).drop 11) pts.reverse
      (List.zip (vtRows (tableHeightsOf rows)
        (vtAcc2 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point
          [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4")))
          (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s47.u0.s5#0"))) (σ (.n (val% «verify_tables» "s47.u1.s5#0")))
          (σ (.n (val% «verify_tables» "s47.u2.s5#0")))).1 point pts) (vtEvsT σ)) 0 0 []).1 =
      σ (.n (val% «verify_tables» "claim")) := by
  obtain ⟨-, -, -, -, -, -, -, -, hP, -, hC, -⟩ :=
    vt_sels hμ Lm hrd h hz hmu hml hE hidxc hlm hτ hkb
  have hkbt : ∀ t < 6, σ (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ vtHt rows t :=
    fun t ht => by
      have := hkb (2 + t) (by omega)
      rwa [show (val% «verify_tables» "kb[0]") + (2 + t) = (val% «verify_tables» "kb[2]") + t by omega,
        Nat.add_comm 2 t, vt_tau_getD lm _ ht] at this
  have hS := h.toP
  rw [vt_asm_final_acc h.toF bc hbc hr hkbt hP hC
      ⟨vtPullSels0 hS, vtPullSels1 hS, vtPullSels2 hS, vtPullSels3 hS, vtPullSels4 hS,
        vtPullSels5 hS⟩
      (vt_zeta1 h hz hmu (by omega)) (vt_xi_pow hS) hwl hW hgn hhn hnp hpl hcp hpe hchi,
    vt_air_acc h.toF, vt_air_total h]

end

end
end LeanVM.Guest.B1.Tables
