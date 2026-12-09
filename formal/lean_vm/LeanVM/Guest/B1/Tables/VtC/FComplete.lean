/-
  LeanVM.Guest.B1.Tables.VtC.FComplete

  `verify_tables`' table evaluations, forms, air terms and final check (statements
  `x@9 ..< nxt[0]@58`) complete: on the honest memory, every one holds of the honest valuation.
-/

module

import LeanVM.Guest.B1.Tables.Vt.AsmFinal
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Tables.Vt.SpecLayout
public import LeanVM.Guest.B1.Tables.Vt.SpecPhase
public import LeanVM.Guest.B1.Tables.VtC.FData
public import LeanVM.Guest.B1.Tables.Vt.AsmForms
public import LeanVM.Guest.B1.Eq.MeaningP
import LeanVM.Guest.B1.Tables.VtC.BMain
import LeanVM.Guest.B1.Tables.VtC.BGlue

/-!
# The table phase's evaluations and final check, complete

`vtF_complete`: the window (`vtF_window`) and the final check `assert air_acc == claim`, which
holds since `air_acc` (`σ 5627`) is `termsPure`'s terminal value over the six tables
(`vt_asm_final_acc`) and the table sumcheck's final claim `σ 2336` is it (`hfin`, the
specification's check of the honest run). It also gives what follows: the evaluations' values,
the sponge after them (`vt_evals_fs`), and `VtF`.
-/

/-!
# The honest window

By kind (`vtF_cover`): what evaluation settles (`vsh_auto`); a read of `fp_w` (`vt_bufLoad`); an
evaluation's read at the cursor (`vtF_ev`); a permutation (`vtF_perm`, by its equations); a
table's weight block (`vtF_air`: `g^n = g^(n-τ)·g^τ` with `g^τ` the `kappa_base` frame variable
`σ (27 + t)`, `cprod[n-τ]`, `peq[τ]`). `vtF_window`: all of them.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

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

/-- **Permutation `j` holds**, on a free reader. -/
theorem vtF_perm (hf : rd.free = true) (hl : args.length = 18) {j : ℕ} (hj : j < vtNPerm) :
    VSH (coreProgram.Rel rd) rd (vtσ rd w args) (vtPermT j) :=
  vtB_keccakAt hf hl _ (vtPerm_check j hj)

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
16 words, the tables' `g^τ` in `kappa_base`'s frame variables, `n ≥ τ` with `g^n`, and the
challenges' products `cp` and the equality prefix `pe` up to `n`, every statement of
`x@9 ..< air_acc@6+1` holds. -/
theorem vtF_window (hf : rd.free = true) (hl : args.length = 18) {evs : List E} (hevl : vtNEv ≤ evs.length)
    (hcur : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "cursor@5"))) evs)
    {W : List E} (hW : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "fp_w"))) W) (hWl : 16 ≤ W.length)
    {τs : ℕ → ℕ} (hkbt : ∀ t < 6, vtσ rd w args (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τs t)
    {n : ℕ} (hgn : vtσ rd w args (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hτn : ∀ t < 6, τs t ≤ n)
    {cp pe : ℕ → E} (hcp : ∀ j ≤ n, LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "zc_cprod"))) j (cp j))
    (hpe : ∀ j ≤ n, LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "zc_peq"))) j (pe j))
    {chis : List E} (hchiR : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "chi"))) chis) (hk5 : τs 5 ≤ chis.length)
    (h34 : τs 5 < 34) (hidx : w (val% «verify_tables» "col_evals[105]") = indexMle (chis.take (τs 5))) :
    ∀ s ∈ (vtPre.drop vtFLo).take (vtFHi - vtFLo),
      VSH (coreProgram.Rel rd) rd (vtσ rd w args) s := by
  intro s hs
  cases ha : autoB s
  · cases hr : rdFpw s
    · have hm : s ∈ vtFTags.flatMap vtFTagT := by
        rw [← stmtsEqb_sound vtF_cover]
        exact List.mem_filter.mpr ⟨hs, by simp [ha, hr]⟩
      obtain ⟨q, hq, hsq⟩ := List.mem_flatMap.mp hm
      rcases vtFTags_spec q hq with ⟨h0, hk⟩ | ⟨h1, hj⟩ | ⟨h3, ht⟩ | rfl
      · obtain ⟨a, k⟩ := q
        simp only at h0 hk
        subst h0
        exact vtF_ev hl hcur hevl hk s hsq
      · obtain ⟨a, j⟩ := q
        simp only at h1 hj
        subst h1
        simp only [vtFTagT, List.mem_cons, List.not_mem_nil, or_false] at hsq
        subst hsq
        exact vtF_perm hf hl hj
      · obtain ⟨a, t⟩ := q
        simp only at h3 ht
        subst h3
        exact vtF_air hl hkbt hgn hτn hcp hpe ht s hsq
      · simp only [vtFTagT, List.mem_cons, List.not_mem_nil, or_false] at hsq
        subst hsq
        exact (vtB_indexArm (wo := w) hl (vtF_mem hs) (hkbt 5 (by norm_num)) h34 hk5 hchiR
          hidx).1
    · obtain ⟨d, off, rfl⟩ := rdFpw_load hr
      obtain ⟨hm, hrd⟩ := vt_bufLoad (p := 9) (b := 16) hl vtF_loadsBelow (by simp) hW hWl
        (vtEvL_mem (vtF_mem hs) (fun _ _ _ h ↦ by cases h))
      show LoadHolds rd _ _ _
      rw [hrd (not_mem_vtSL vtF_noStore.1 _ _)]
      exact hm
  · exact vsh_auto hl (vtF_mem hs) ha

end

end
end LeanVM.Guest.B1.Tables

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel termsPure)

@[expose] public section

theorem vtF_split : stmtsEqb ((vtPre.drop vtFLo).take (4943 - vtFLo))
    ((vtPre.drop vtFLo).take (vtFHi - vtFLo) ⧺ [.atom (.assertEq (.n (val% «verify_tables» "air_acc@6")) (.n (val% «verify_tables» "claim")))]) =
      true := by
  simp only [vtPre_drop]; decide +kernel

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

/-- **Statements `x@9 ..< nxt[0]@58` complete**, and what they leave: `VtF`, the evaluations' values
and the sponge after them. -/
theorem vtF_complete (hf : rd.free = true) (hl : args.length = 18) (bc : List K) (hbc : bc.length = 2 ^ 23)
    {point : List E} {lm : ℕ} {rows : List ℕ} (hr : rows.length = 6)
    (hkbt : ∀ t < 6, vtσ rd w args (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ vtHt rows t)
    (hP : ∀ i < 38, vtσ rd w args (.n (vtPushPadData.getD i default).2.2.1) =
      blockSel (vtSizesP lm (vtHt rows)) point.length (3 + i) point)
    (hC : ∀ i < 32, vtσ rd w args (.n (vtCountPadData.getD i default).2.2.1) =
      blockSel (vtSizesC (vtHt rows)) point.length i point)
    (hpull : VtPullSelsH (vtσ rd w args))
    (hz1 : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "zeta1"))) (point.map (1 + ·)))
    (hxi : ∀ k < 14, vtσ rd w args (.n ((val% «verify_tables» "zc_xi_pows[0]") + k)) = vtσ rd w args (.n (val% «verify_tables» "nxt[0]@3")) ^ k)
    {weights : List E} (hwl : weights.length = 16)
    (hW : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "fp_w"))) weights) {n : ℕ}
    (hgn : vtσ rd w args (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hhn : ∀ t < 6, vtHt rows t ≤ n)
    (hnp : n ≤ point.length) {pts : List E} (hpl : pts.length = n)
    (hcp : ∀ j ≤ n, LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "zc_cprod"))) j (pts.take j).prod)
    (hpe : EqPrefix rd (vtσ rd w args (.n (val% «verify_tables» "zc_peq"))) 1 (vtσ rd w args (.n (val% «verify_tables» "chi")))
      (vtσ rd w args (.n (val% «verify_tables» "zeta1"))) n)
    (hchi : ∀ i < n, LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "chi"))) (n - 1 - i) (pts.getD i 0))
    (h5 : vtHt rows 5 < 34)
    (hidx : w (val% «verify_tables» "col_evals[105]") = indexMle (pts.reverse.take (vtHt rows 5)))
    {evs : List E} (hevl : evs.length = vtNEv)
    (hcur : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "cursor@5"))) evs)
    (hfin : (termsPure ((powers (vtσ rd w args (.n (val% «verify_tables» "nxt[0]@3"))) 14).take 11)
      ((powers (vtσ rd w args (.n (val% «verify_tables» "nxt[0]@3"))) 14).drop 11) pts.reverse
      (List.zip (vtRows (tableHeightsOf rows)
        (vtAcc2 (layoutOf bc lm rows) weights (vtσ rd w args (.n (val% «verify_tables» "beta"))) point
          [vtσ rd w args (.n (val% «verify_tables» "x@1")), vtσ rd w args (.n (val% «verify_tables» "x@2"))]
          (vtσ rd w args (.n (val% «verify_tables» "x@3"))) (vtσ rd w args (.n (val% «verify_tables» "x@4"))) (vtσ rd w args (.n (val% «verify_tables» "x@5")))
          (vtσ rd w args (.n (val% «verify_tables» "s47.u0.s5#0"))) (vtσ rd w args (.n (val% «verify_tables» "s47.u1.s5#0"))) (vtσ rd w args (.n (val% «verify_tables» "s47.u2.s5#0")))).1
            point pts) (vtEvsT (vtσ rd w args))) 0 0 []).1 = vtσ rd w args (.n (val% «verify_tables» "claim"))) :
    (∀ s ∈ (vtPre.drop (pos% «verify_tables» "x@9")).take (pos% «verify_tables» "nxt[0]@58" - pos% «verify_tables» "x@9"),
        VSH (coreProgram.Rel rd) rd (vtσ rd w args) s) ∧
      VtF rd (vtσ rd w args) ∧ vtEvs (vtσ rd w args) = evs ∧
      vtσ rd w args (.n (val% «verify_tables» "air_acc@6")) = vtσ rd w args (.n (val% «verify_tables» "claim")) := by
  obtain ⟨as, bs, -, -, -, -, hpre⟩ := id hpe
  have hchiR : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "chi"))) pts.reverse := fun i hi ↦ by
    simp only [List.length_reverse] at hi
    rw [List.getElem_reverse, ← List.getD_eq_getElem _ 0]
    have := hchi (pts.length - 1 - i) (by omega)
    rwa [show n - 1 - (pts.length - 1 - i) = i by omega] at this
  have hwin := vtF_window (w := w) hf hl (by omega) hcur hW (by omega) hkbt hgn hhn hcp
    (pe := prefixProd 1 as bs) (fun j hj ↦ hpre j hj) hchiR (by simp; have := hhn 5 (by norm_num); omega) h5 hidx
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
end LeanVM.Guest.B1.Tables
