/-
  Guest.Functions.Tables.VerifyTablesComplete.FComplete

  `verify_tables`' table evaluations, forms, air terms and final check (statements
  `x@9 ..< nxt[0]@51`) complete: on the honest memory, every one holds of the honest valuation.
-/

module

import Guest.Functions.Tables.VerifyTables.AsmFinal
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
import Guest.StmtsAppend
public import Guest.Functions.Tables.VerifyTables.SpecLayout
public import Guest.Functions.Tables.VerifyTables.SpecPhase
public import Guest.Functions.Tables.VerifyTablesComplete.FData
public import Guest.Functions.Tables.VerifyTables.AsmForms
public import Guest.Functions.Eq.MeaningP
import Guest.Functions.Tables.VerifyTablesComplete.BMain
import Guest.Functions.Tables.VerifyTablesComplete.BGlue

/-!
# The table phase's evaluations and final check, complete

`vtF_complete`: the window (`vtF_window`) and the final check `assert air_acc == claim`, which
holds since `air_acc` (`air_acc@6`) is `termsPure`'s terminal value over the six tables
(`vt_asm_final_acc`) and the table sumcheck's final claim (`claim`) is it (`hfin`, the
specification's check of the honest run). It also gives what follows: the evaluations' values and
`VtF`.
-/

/-!
# The honest window

By kind (`vtF_cover`): what evaluation settles (`vsh_auto`); a read of `fp_w` (`vt_bufLoad`); an
evaluation's read at the cursor (`vtF_ev`); a permutation (`vtF_perm`, by evaluation); a read of
the table sumcheck's sponge pointer's cells `8 .. 12` (`vtF_cap`); a table's weight block
(`vtF_air`: `g^n = g^(n-τ)·g^τ` with `g^τ` the `kappa_base` frame variable `kb[2 + t]`,
`cprod[n-τ]`, `peq[τ]`). `vtF_window`: all of them.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

theorem vtF_mem {s : Stmt} (hs : s ∈ (vtPre.drop vtFLo).take (vtFHi - vtFLo)) : s ∈ vtPre :=
  List.mem_of_mem_drop (List.mem_of_mem_take hs)

/-- A read of a word the memory holds, by membership. -/
theorem vt_readM (hl : args.length = 18) {d p : V} {off : ℕ}
    (hs : Stmt.atom (.load d p off) ∈ vtPre) (hS : Atom.load d p off ∉ vtSL) {v : E}
    (hm : LoadHolds rd (vtσ rd w args p) off v) :
    vtσ rd w args d = v ∧ VSH (coreProgram.Rel rd) rd (vtσ rd w args) (.atom (.load d p off)) := by
  have h := vt_goodS (rd := rd) (w := w) hl hs
  simp only [fixNe, GoodS, Good] at h
  have e : vtσ rd w args d = v := by rw [h.resolve_left hS, rdAt, hm.2]; rfl
  refine ⟨e, ?_⟩
  show LoadHolds rd _ _ _
  rw [e]; exact hm

/-! ## The evaluations -/

/-- The cursor's read. -/
theorem vtF_evRead (hl : args.length = 18) {evs : List E}
    (hcur : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "cursor@5"))) evs) (hevl : vtNEv ≤ evs.length) {k : ℕ}
    (hk : k < vtNEv) :
    LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "cursor@5"))) k (evs.getD k 0) ∧
      vtσ rd w args (.n (vtEvB k)) = evs.getD k 0 := by
  have heq := vtEval_check k hk
  have hs : Stmt.atom (.load (.n (vtEvB k)) (.n (val% «verify_tables» "cursor@5")) k) ∈ vtPre :=
    vt_mem_slice (vtPre_drop _ ▸ heq) (by simp [vtEvalT, fsNextT, vtEvB_eq])
  obtain ⟨hm, hr⟩ := vt_bufLoad (p := val% «verify_tables» "cursor@5") (b := vtNEv) hl vtF_loadsBelow (by simp) hcur hevl
    (vtEvL_mem hs (fun _ _ _ h ↦ by cases h))
  exact ⟨hm, hr (not_mem_vtSL vtF_noStore.2.1 _ _)⟩

/-! ## The tables' weights -/

/-- Table `t`'s weight block's statements evaluation does not settle. -/
def vtAirRest (t : ℕ) : List Stmt :=
  [.atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (vtAirX t)) (.n (vtTauV t))),
    .atom (.load (.n (vtAirX t + 2)) (.n (vtAirX t + 1)) 0),
    .atom (.load (.n (vtAirX t + 4)) (.n (vtAirX t + 3)) 0)]

theorem vtAirT_rest : ∀ t < 6,
    stmtsEqb ((vtAirT t).filter fun s ↦ !autoB s) (vtAirRest t) = true := by
  decide +kernel

theorem vtAirX_gt : ∀ t < 6, val% «verify_tables» "zc_peq" < vtAirX t ∧ val% «verify_tables» "zc_cprod" < vtAirX t ∧
    val% «verify_tables» "g_zc_n" < vtAirX t ∧ vtTauV t < vtAirX t := by decide

/-- Table `t`'s weight block's equations: `x = g^n/g^τ`, the pointers `cprod·x`, `peq·g^τ`. -/
theorem vtF_airGood (hl : args.length = 18) {t : ℕ} (ht : t < 6) :
    vtσ rd w args (.n (vtAirX t)) =
        vtσ rd w args (.n (val% «verify_tables» "g_zc_n")) * (vtσ rd w args (.n (vtTauV t)))⁻¹ ∧
      vtσ rd w args (.n (vtAirX t + 1)) =
        vtσ rd w args (.n (val% «verify_tables» "zc_cprod")) * vtσ rd w args (.n (vtAirX t)) ∧
      vtσ rd w args (.n (vtAirX t + 3)) =
        vtσ rd w args (.n (val% «verify_tables» "zc_peq")) * vtσ rd w args (.n (vtTauV t)) := by
  have g := vt_goodL (rd := rd) (w := w) hl _ _ (vtPre_drop _ ▸ vtAirT_check t ht)
  obtain ⟨hpq, hcq, hx, hτx⟩ := vtAirX_gt t ht
  set σ := vtσ rd w args with hσ
  simp only [vtAirT, GoodL, fixNe, GoodS, Good] at g
  obtain ⟨gd, gp, -, gq, -, -⟩ := g
  simp only [V.n] at gd gp gq
  split_ifs at gd with hc
  · exact absurd hc.1 (by omega)
  split_ifs at gp with hc
  swap; · exact absurd ⟨by omega, by omega⟩ hc
  split_ifs at gq with hc
  swap; · exact absurd ⟨by omega, by omega⟩ hc
  exact ⟨gd, gp, gq⟩

/-- **Table `t`'s weight block**: `g^n = x·g^τ`, and `cprod`, `peq` read at `x`, `g^τ`. -/
theorem vtF_air (hl : args.length = 18) {τs : ℕ → ℕ}
    (hkbt : ∀ t < 6, vtσ rd w args (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τs t) {n : ℕ}
    (hgn : vtσ rd w args (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hτn : ∀ t < 6, τs t ≤ n) {cp pe : ℕ → E}
    (hcp : ∀ j ≤ n, LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "zc_cprod"))) j (cp j))
    (hpe : ∀ j ≤ n, LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "zc_peq"))) j (pe j)) {t : ℕ} (ht : t < 6) :
    ∀ s ∈ (vtAirT t).filter (fun s ↦ !autoB s),
      VSH (coreProgram.Rel rd) rd (vtσ rd w args) s := by
  have hτ : vtσ rd w args (.n (vtTauV t)) = gen ^ τs t := hkbt t ht
  have hchk := vtPre_drop _ ▸ vtAirT_check t ht
  obtain ⟨gd, gp, gq⟩ := vtF_airGood (rd := rd) (w := w) hl ht
  set σ := vtσ rd w args with hσ
  have hτ0 : gen ^ τs t ≠ 0 := pow_ne_zero _ gen_ne_zero
  have ex : σ (.n (vtAirX t)) = gen ^ (n - τs t) := by
    rw [gd, hgn, hτ, ← pow_sub₀ _ gen_ne_zero (hτn t ht)]
  have hs : ∀ s ∈ vtAirT t, s ∈ vtPre := fun s hs' ↦ vt_mem_slice (blk := vtAirT t) hchk hs'
  have hcpL : LoadHolds rd (σ (.n (vtAirX t + 1))) 0 (cp (n - τs t)) := by
    rw [gp, ex, loadHolds_mul_gen_pow, Nat.add_zero]; exact hcp _ (by omega)
  have hpeL : LoadHolds rd (σ (.n (vtAirX t + 3))) 0 (pe (τs t)) := by
    rw [gq, hτ, loadHolds_mul_gen_pow, Nat.add_zero]; exact hpe _ (hτn t ht)
  have hfilt := stmtsEqb_sound (vtAirT_rest t ht)
  rw [hfilt]
  intro s hs'
  simp only [vtAirRest, List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl | rfl
  · show σ (.n (val% «verify_tables» "g_zc_n")) = σ (.n (vtAirX t)) * σ (.n (vtTauV t))
    rw [gd, hτ, mul_assoc, inv_mul_cancel₀ hτ0, mul_one]
  · have hm := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hS := not_mem_vtSL (vtF_noStore.2.2 t ht).1 (.n (vtAirX t + 2)) 0
    exact (vt_readM (rd := rd) (w := w) hl hm hS hcpL).2
  · have hm := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hS := not_mem_vtSL (vtF_noStore.2.2 t ht).2 (.n (vtAirX t + 4)) 0
    exact (vt_readM (rd := rd) (w := w) hl hm hS hpeL).2

/-- Table `t`'s weight pointers: `cprod·g^(n-τ)` and `peq·g^τ`. -/
theorem vtF_airVals (hl : args.length = 18) {τs : ℕ → ℕ}
    (hkbt : ∀ t < 6, vtσ rd w args (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τs t) {n : ℕ}
    (hgn : vtσ rd w args (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hτn : ∀ t < 6, τs t ≤ n) {t : ℕ} (ht : t < 6) :
    vtσ rd w args (.n (vtAirX t + 1)) = vtσ rd w args (.n (val% «verify_tables» "zc_cprod")) * gen ^ (n - τs t) ∧
      vtσ rd w args (.n (vtAirX t + 3)) = vtσ rd w args (.n (val% «verify_tables» "zc_peq")) * gen ^ τs t := by
  have hτ : vtσ rd w args (.n (vtTauV t)) = gen ^ τs t := hkbt t ht
  obtain ⟨gd, gp, gq⟩ := vtF_airGood (rd := rd) (w := w) hl ht
  refine ⟨?_, by rw [gq, hτ]⟩
  rw [gp, gd, hgn, hτ, ← pow_sub₀ _ gen_ne_zero (hτn t ht)]

/-! ## An evaluation's statements -/

/-- **Evaluation `k`'s read holds.** -/
theorem vtF_ev (hl : args.length = 18) {evs : List E}
    (hcur : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "cursor@5"))) evs) (hevl : vtNEv ≤ evs.length) {k : ℕ}
    (hk : k < vtNEv) :
    ∀ s ∈ vtEvRest k, VSH (coreProgram.Rel rd) rd (vtσ rd w args) s := by
  obtain ⟨hm, hb⟩ := vtF_evRead (w := w) hl hcur hevl hk
  intro s hs
  simp only [vtEvRest, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  show LoadHolds rd _ _ _
  rw [hb]; exact hm

/-! ## The permutations -/

/-- The padding run's zeros. -/
theorem vtF_z (hl : args.length = 18) :
    vtσ rd w args (.n vtZ) = 0 ∧ vtσ rd w args (.n (vtZ + 1)) = 0 :=
  ⟨(vt_constAt hl 1606 (by decide +kernel)).trans word_zero,
    (vt_constAt hl 1607 (by decide +kernel)).trans word_zero⟩

/-- **Permutation `j` holds** by evaluation. -/
theorem vtF_perm (hl : args.length = 18) {j : ℕ} (hj : j < vtNPerm) :
    VSH (coreProgram.Rel rd) rd (vtσ rd w args) (vtPermT j) :=
  vtB_keccakAt (ins := rateIns 4 (vtRate (4 * j) 4) vtZ ++ vtStateIn j) (z := vtZ) hl _
    (vtPerm_check j hj)
    (by rw [List.length_append, length_rateIns (by norm_num) (by simp [vtRate, vtCells, List.range_succ])]
        simp [vtStateIn])
    (by simp) (vtF_z hl)

theorem vtF_spNoStore : noStoreB vtSp = true := by decide +kernel

/-- **The reads of the table sumcheck's sponge pointer hold** when the memory holds its cells
`8 .. 12`. -/
theorem vtF_cap (hl : args.length = 18)
    (hsp : ∀ i < 5, ∃ v, LoadHolds rd (vtσ rd w args (.n vtSp)) (8 + i) v) :
    ∀ s ∈ vtCapT, VSH (coreProgram.Rel rd) rd (vtσ rd w args) s := by
  have hs : ∀ s ∈ vtCapT, s ∈ vtPre := fun s hs ↦ vt_mem_slice (vtPre_drop _ ▸ vtCap_check) hs
  intro s hm
  have hm' := hs s hm
  simp only [vtCapT, stLoadT, List.mem_cons, List.not_mem_nil, or_false] at hm hm'
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨v, hv⟩ := hsp 0 (by norm_num)
    exact (vt_readM hl hm' (not_mem_vtSL vtF_spNoStore _ _) hv).2
  · obtain ⟨v, hv⟩ := hsp 1 (by norm_num)
    exact (vt_readM hl hm' (not_mem_vtSL vtF_spNoStore _ _) hv).2
  · obtain ⟨v, hv⟩ := hsp 2 (by norm_num)
    exact (vt_readM hl hm' (not_mem_vtSL vtF_spNoStore _ _) hv).2
  · obtain ⟨v, hv⟩ := hsp 3 (by norm_num)
    exact (vt_readM hl hm' (not_mem_vtSL vtF_spNoStore _ _) hv).2
  · obtain ⟨v, hv⟩ := hsp 4 (by norm_num)
    exact (vt_readM hl hm' (not_mem_vtSL vtF_spNoStore _ _) hv).2

/-! ## The window -/

/-- A read of `fp_w`. -/
theorem rdFpw_load {s : Stmt} (h : rdFpw s = true) :
    ∃ d off, s = .atom (.load d (.n (val% «verify_tables» "fp_w")) off) := by
  unfold rdFpw at h
  split at h
  · rename_i d p off
    exact ⟨d, off, by rw [beq_iff_eq.mp h]⟩
  · cases h

/-- **The honest window**: on a memory holding the evaluations `evs` at the cursor, `fp_w`'s first
16 words, the table sumcheck's sponge pointer's cells `8 .. 12`, the tables' `g^τ` in
`kappa_base`'s frame variables, `n ≥ τ` with `g^n`, and the challenges' products `cp` and the
equality prefix `pe` up to `n`, every statement of `x@9 ..< air_acc@6+1` holds. -/
theorem vtF_window (hl : args.length = 18) {evs : List E} (hevl : vtNEv ≤ evs.length)
    (hcur : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "cursor@5"))) evs)
    {W : List E} (hW : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "fp_w"))) W) (hWl : 16 ≤ W.length)
    {τs : ℕ → ℕ} (hkbt : ∀ t < 6, vtσ rd w args (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τs t)
    {n : ℕ} (hgn : vtσ rd w args (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hτn : ∀ t < 6, τs t ≤ n)
    {cp pe : ℕ → E} (hcp : ∀ j ≤ n, LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "zc_cprod"))) j (cp j))
    (hpe : ∀ j ≤ n, LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "zc_peq"))) j (pe j))
    (hsp : ∀ i < 5, ∃ v, LoadHolds rd (vtσ rd w args (.n vtSp)) (8 + i) v) :
    ∀ s ∈ (vtPre.drop vtFLo).take (vtFHi - vtFLo),
      VSH (coreProgram.Rel rd) rd (vtσ rd w args) s := by
  intro s hs
  cases ha : autoB s
  · cases hr : rdFpw s
    · have hm : s ∈ vtFTags.flatMap vtFTagT := by
        rw [← stmtsEqb_sound vtF_cover]
        exact List.mem_filter.mpr ⟨hs, by simp [ha, hr]⟩
      obtain ⟨q, hq, hsq⟩ := List.mem_flatMap.mp hm
      rcases vtFTags_spec q hq with ⟨h0, hk⟩ | ⟨h1, hj⟩ | rfl | ⟨h3, ht⟩
      · obtain ⟨a, k⟩ := q
        simp only at h0 hk
        subst h0
        exact vtF_ev hl hcur hevl hk s hsq
      · obtain ⟨a, j⟩ := q
        simp only at h1 hj
        subst h1
        simp only [vtFTagT, List.mem_cons, List.not_mem_nil, or_false] at hsq
        subst hsq
        exact vtF_perm hl hj
      · exact vtF_cap hl hsp s hsq
      · obtain ⟨a, t⟩ := q
        simp only at h3 ht
        subst h3
        exact vtF_air hl hkbt hgn hτn hcp hpe ht s hsq
    · obtain ⟨d, off, rfl⟩ := rdFpw_load hr
      obtain ⟨hm, hrd⟩ := vt_bufLoad (p := 9) (b := 16) hl vtF_loadsBelow (by simp) hW hWl
        (vtEvL_mem (vtF_mem hs) (fun _ _ _ h ↦ by cases h))
      show LoadHolds rd _ _ _
      rw [hrd (not_mem_vtSL vtF_noStore.1 _ _)]
      exact hm
  · exact vsh_auto hl (vtF_mem hs) ha

end

end
end LeanVM.Guest.Functions.Tables

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open LeanVM.Protocol.EndToEnd.Complete (blockSel termsPure)

@[expose] public section

theorem vtF_split : stmtsEqb ((vtPre.drop vtFLo).take (pos% «verify_tables» "nxt[0]@51" - vtFLo))
    ((vtPre.drop vtFLo).take (vtFHi - vtFLo) ⧺ [.atom (.assertEq (.n (val% «verify_tables» "air_acc@6")) (.n (val% «verify_tables» "claim")))]) =
      true := by
  simp only [vtPre_drop]; decide +kernel

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

/-- **Statements `x@9 ..< nxt[0]@51` complete**, and what they leave: `VtF`, the evaluations'
values and the final check. -/
theorem vtF_complete (hl : args.length = 18) (bc : List K) (hbc : bc.length = 2 ^ 23)
    {point : List E} {lm : ℕ} {rows : List ℕ} (hr : rows.length = 6)
    (hkbt : ∀ t < 6, vtσ rd w args (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ vtHt rows t)
    (hP : ∀ i < 55, vtσ rd w args (.n (vtPushPadData.getD i default).2.2.1) =
      blockSel (vtSizesP lm (vtHt rows)) point.length (3 + i) point)
    (hC : ∀ i < 49, vtσ rd w args (.n (vtCountPadData.getD i default).2.2.1) =
      blockSel (vtSizesC (vtHt rows)) point.length i point)
    (hpull : VtPullSelsH (vtσ rd w args))
    (hz1 : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "zeta1"))) (point.map (1 + ·)))
    (hxi : ∀ k < 5, vtσ rd w args (.n ((val% «verify_tables» "zc_xi_pows[0]") + k)) = vtσ rd w args (.n (val% «verify_tables» "nxt[0]@3")) ^ k)
    {weights : List E} (hwl : weights.length = 16)
    (hW : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "fp_w"))) weights) {n : ℕ}
    (hgn : vtσ rd w args (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hhn : ∀ t < 6, vtHt rows t ≤ n)
    (hnp : n ≤ point.length) {pts : List E} (hpl : pts.length = n)
    (hcp : ∀ j ≤ n, LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "zc_cprod"))) j (pts.take j).prod)
    (hpe : EqPrefix rd (vtσ rd w args (.n (val% «verify_tables» "zc_peq"))) 1 (vtσ rd w args (.n (val% «verify_tables» "chi")))
      (vtσ rd w args (.n (val% «verify_tables» "zeta1"))) n)
    (hchi : ∀ i < n, LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "chi"))) (n - 1 - i) (pts.getD i 0))
    (hsp : ∀ i < 5, ∃ v, LoadHolds rd (vtσ rd w args (.n vtSp)) (8 + i) v)
    {evs : List E} (hevl : evs.length = vtNEv)
    (hcur : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "cursor@5"))) evs)
    (hfin : (termsPure ((powers (vtσ rd w args (.n (val% «verify_tables» "nxt[0]@3"))) 5).take 2)
      ((powers (vtσ rd w args (.n (val% «verify_tables» "nxt[0]@3"))) 5).drop 2) pts.reverse
      (List.zip (vtRows (tableHeightsOf rows)
        (vtAcc2 (layoutOf bc lm rows) weights (vtσ rd w args (.n (val% «verify_tables» "beta"))) point
          [vtσ rd w args (.n (val% «verify_tables» "x@1")), vtσ rd w args (.n (val% «verify_tables» "x@2"))]
          (vtσ rd w args (.n (val% «verify_tables» "x@3"))) (vtσ rd w args (.n (val% «verify_tables» "x@4"))) (vtσ rd w args (.n (val% «verify_tables» "x@5")))
          (vtσ rd w args (.n (val% «verify_tables» "s46.u0.s5#0"))) (vtσ rd w args (.n (val% «verify_tables» "s46.u1.s5#0"))) (vtσ rd w args (.n (val% «verify_tables» "s46.u2.s5#0")))).1
            point pts) (vtEvsT (vtσ rd w args))) 0 0 []).1 = vtσ rd w args (.n (val% «verify_tables» "claim"))) :
    (∀ s ∈ (vtPre.drop (pos% «verify_tables» "x@9")).take (pos% «verify_tables» "nxt[0]@51" - pos% «verify_tables» "x@9"),
        VSH (coreProgram.Rel rd) rd (vtσ rd w args) s) ∧
      VtF rd (vtσ rd w args) ∧ vtEvs (vtσ rd w args) = evs ∧
      vtσ rd w args (.n (val% «verify_tables» "air_acc@6")) = vtσ rd w args (.n (val% «verify_tables» "claim")) := by
  obtain ⟨as, bs, -, -, -, -, hpre⟩ := id hpe
  have hwin := vtF_window (w := w) hl (by omega) hcur hW (by omega) hkbt hgn hhn hcp
    (pe := prefixProd 1 as bs) (fun j hj ↦ hpre j hj) hsp
  have hV := vtF_of_vsh hwin
  have hfinG := vt_asm_final_acc hV bc hbc hr hkbt hP hC hpull hz1 hxi hwl hW hgn hhn hnp hpl hcp
    hpe hchi
  have e6817 : vtσ rd w args (.n (val% «verify_tables» "air_acc@6")) = vtσ rd w args (.n (val% «verify_tables» "claim")) := hfinG.symm.trans hfin
  refine ⟨?_, hV, ?_, e6817⟩
  · rw [stmtsEqb_sound vtF_split]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hwin s hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      show vtσ rd w args (.n (val% «verify_tables» "air_acc@6")) + vtσ rd w args (.n (val% «verify_tables» "claim")) = 0
      rw [e6817]
      exact CharTwo.add_self_eq_zero _
  · apply List.ext_getElem (by rw [vtEvs_length, hevl])
    intro k h1 _
    have hk : k < vtNEv := by simpa [vtEvs] using h1
    rw [← List.getD_eq_getElem _ 0 h1, vtEvs_getD _ hk,
      (vtF_evRead (w := w) hl hcur (by omega) hk).2, List.getD_eq_getElem _ _ (by omega)]

end

end
end LeanVM.Guest.Functions.Tables
