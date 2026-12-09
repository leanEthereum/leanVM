/-
  LeanVM.Guest.B1.Tables.VtC.AMain

  **`verify_tables` is complete at the `Rel` level**: on the honest memory, a free reader and the honest
  oracle `vtW`, every statement holds, its loads read inside the layout, its allocations are the
  allocator's and it returns the honest words.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ADefs
public import LeanVM.Guest.B1.Tables.VtC.AOracle
public import LeanVM.Guest.B1.Tables.VtC.SLoads
public import LeanVM.Guest.B1.Tables.VtC.AHon
public import LeanVM.Guest.B1.Tables.VtC.BBc
public import LeanVM.Guest.B1.Tables.Vt.AsmForms
public import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.B1.Tables.VtC.SAll
import LeanVM.Guest.B1.Tables.VtC.ZTail
import LeanVM.Guest.B1.Tables.VtC.ZInBuf
import LeanVM.Guest.B1.Tables.VtC.FComplete
import LeanVM.Guest.B1.Tables.VtC.BMain
import LeanVM.Guest.B1.Tables.VtC.ZSetup
import LeanVM.Guest.B1.Tables.VtC.FData
import LeanVM.Guest.B1.Tables.VtC.APull
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»
import LeanVM.Guest.B1.Fs.TailRoundP
import LeanVM.Guest.B1.Tables.Vt.SelsAll
import LeanVM.Guest.B1.Tables.Vt.AsmRun
import LeanVM.ToMathlib.List

/-!
# Between the ranges

`vt_xi_good`: `ξ`'s powers. `vt_leaves_good`: the three GKR leaf values are `gkr_leaves`' words.
`vt_bc_claim1`: the slot sumcheck's first claim and the cursor of its first tail round.
`vtF_loadsInBuf`: the window's loads land in buffers.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd
open LeanVM.Protocol.EndToEnd.Complete (sentVals sentOf termsPure blockSel)

@[expose] public section

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

/-- `ξ`'s fourteen powers' statements. -/
def vtXiBlk : List Stmt :=
  .atom (.const (.n (val% «verify_tables» "zc_xi_pows[0]")) (word 1 0)) :: (List.range 13).map fun k ↦
    .atom (.mul (.n ((val% «verify_tables» "zc_xi_pows[0]") + k + 1)) (.n ((val% «verify_tables» "zc_xi_pows[0]") + k))
      (.n (val% «verify_tables» "nxt[0]@3")))

theorem vtXiBlk_at :
    stmtsEqb vtXiBlk ((vtPre.drop (pos% «verify_tables» "zc_xi_pows[0]")).take vtXiBlk.length) = true := by
  rw [vtPre_drop]; decide +kernel

/-- **`ξ`'s powers**, honestly. -/
theorem vt_xi_good (hl : args.length = 18) :
    ∀ k < 14, σv (.n ((val% «verify_tables» "zc_xi_pows[0]") + k)) = σv (.n (val% «verify_tables» "nxt[0]@3")) ^ k := by
  have g : ∀ s ∈ vtXiBlk, GoodS rd vtSL w σv (fixNe s) := fun s hs ↦ vt_goodS hl (vt_mem_slice vtXiBlk_at hs)
  intro k hk
  induction k with
  | zero =>
    have := g _ List.mem_cons_self
    simp only [GoodS, fixNe, Good] at this
    rw [Nat.add_zero, this, word_one, pow_zero]
  | succ k ih =>
    have := g (.atom (.mul (.n ((val% «verify_tables» "zc_xi_pows[0]") + k + 1)) (.n ((val% «verify_tables» "zc_xi_pows[0]") + k))
      (.n (val% «verify_tables» "nxt[0]@3"))))
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))
    simp only [GoodS, fixNe, Good] at this
    rw [ite_pos' ⟨(by omega : (val% «verify_tables» "zc_xi_pows[0]") + k < (val% «verify_tables» "zc_xi_pows[0]") + k + 1),
      (by omega : val% «verify_tables» "nxt[0]@3" < (val% «verify_tables» "zc_xi_pows[0]") + k + 1)⟩] at this
    rw [← Nat.add_assoc, this, ih (by omega), pow_succ]

/-- **The GKR leaf values** are read from `gkr_leaves` (`args 14`). -/
theorem vt_leaves_good (hl : args.length = 18) {leaves : List E} (hll : leaves.length = 3)
    (h : ReadsAt rd (args.getD 14 0) leaves) :
    σv (.n (val% «verify_tables» "s47.u0.s5#0")) = leaves.getD 0 0 ∧
      σv (.n (val% «verify_tables» "s47.u1.s5#0")) = leaves.getD 1 0 ∧
      σv (.n (val% «verify_tables» "s47.u2.s5#0")) = leaves.getD 2 0 := by
  have r : ∀ i < 3, LoadHolds rd (σv (.n (val% «verify_tables» "gkr_leaves"))) i (leaves.getD i 0) := fun i hi ↦ by
    rw [vt_param (i := val% «verify_tables» "gkr_leaves") hl (by norm_num), List.getD_eq_getElem leaves 0 (by omega)]; exact h i (by omega)
  exact ⟨(vt_readAt (rd := rd) (w := w) hl (pos% «verify_tables» "s47.u0.s5#0") (d := .n (val% «verify_tables» "s47.u0.s5#0"))
      (p := .n (val% «verify_tables» "gkr_leaves")) (off := 0) (by decide +kernel) (by decide +kernel) (r 0 (by norm_num))).1,
    (vt_readAt (rd := rd) (w := w) hl (pos% «verify_tables» "s47.u1.s5#0") (d := .n (val% «verify_tables» "s47.u1.s5#0"))
      (p := .n (val% «verify_tables» "gkr_leaves")) (off := 1) (by decide +kernel) (by decide +kernel) (r 1 (by norm_num))).1,
    (vt_readAt (rd := rd) (w := w) hl (pos% «verify_tables» "s47.u2.s5#0") (d := .n (val% «verify_tables» "s47.u2.s5#0"))
      (p := .n (val% «verify_tables» "gkr_leaves")) (off := 2) (by decide +kernel) (by decide +kernel) (r 2 (by norm_num))).1⟩

/-- **The slot sumcheck's first claim**, `c0 + r (share + (1 + r) c2)` on the stream words, and the first
tail round's cursor, seven words on. -/
theorem vt_bc_claim1 (hl : args.length = 18) :
    σv (.n (val% «verify_tables» "bc_claim@1")) = σv (.n (val% «verify_tables» "x@6")) +
      σv (.n (val% «verify_tables» "nxt[0]@2")) * (σv (.n (val% «verify_tables» "x@5")) +
        (1 + σv (.n (val% «verify_tables» "nxt[0]@2"))) * σv (.n (val% «verify_tables» "x@7"))) ∧
    σv (.n (val% «verify_tables» "bfs0@1~5")) = σv (.n (val% «verify_tables» "cursor@1")) * gen ^ 7 := by
  have d6 := vt_copyAt (rd := rd) (w := w) hl 1333 (d := .n (val% «verify_tables» "bc_msg[0]"))
    (x := .n (val% «verify_tables» "x@5")) (by decide +kernel)
  have d7 := vt_copyAt (rd := rd) (w := w) hl 1337 (d := .n (val% «verify_tables» "bc_msg[1]"))
    (x := .n (val% «verify_tables» "x@6")) (by decide +kernel)
  have d8 := vt_copyAt (rd := rd) (w := w) hl 1341 (d := .n (val% «verify_tables» "bc_msg[2]"))
    (x := .n (val% «verify_tables» "x@7")) (by decide +kernel)
  have c1 := vt_constAt (rd := rd) (w := w) hl 1344 (d := .n (val% «verify_tables» "bc_claim@1~0")) (e := word 1 0)
    (by decide +kernel)
  have c2 := vt_addAt (rd := rd) (wo := w) hl 1345 (d := .n (val% «verify_tables» "bc_claim@1~1"))
    (x := .n (val% «verify_tables» "bc_claim@1~0")) (y := .n (val% «verify_tables» "nxt[0]@2")) (by decide +kernel)
  have c3 := vt_mulAt (rd := rd) (w := w) hl 1346 (d := val% «verify_tables» "bc_claim@1~2")
    (x := val% «verify_tables» "bc_claim@1~1") (y := val% «verify_tables» "bc_msg[2]") (by norm_num) (by norm_num)
    (by decide +kernel)
  have c4 := vt_addAt (rd := rd) (wo := w) hl 1347 (d := .n (val% «verify_tables» "bc_claim@1~3"))
    (x := .n (val% «verify_tables» "bc_msg[0]")) (y := .n (val% «verify_tables» "bc_claim@1~2")) (by decide +kernel)
  have c5 := vt_mulAt (rd := rd) (w := w) hl 1348 (d := val% «verify_tables» "bc_claim@1~4")
    (x := val% «verify_tables» "nxt[0]@2") (y := val% «verify_tables» "bc_claim@1~3") (by norm_num) (by norm_num)
    (by decide +kernel)
  have c6 := vt_addAt (rd := rd) (wo := w) hl 1349 (d := .n (val% «verify_tables» "bc_claim@1"))
    (x := .n (val% «verify_tables» "bc_msg[1]")) (y := .n (val% «verify_tables» "bc_claim@1~4")) (by decide +kernel)
  have c7 := vt_constAt (rd := rd) (w := w) hl 1350 (d := .n (val% «verify_tables» "bfs0@1~4")) (e := word 128 0)
    (by decide +kernel)
  have c8 := vt_mulAt (rd := rd) (w := w) hl 1351 (d := val% «verify_tables» "bfs0@1~5")
    (x := val% «verify_tables» "cursor@1") (y := val% «verify_tables» "bfs0@1~4") (by norm_num) (by norm_num)
    (by decide +kernel)
  refine ⟨?_, ?_⟩
  · rw [c6, c5, c4, c3, c2, c1, word_one, d6, d7, d8]
  · rw [c8, c7, show (128 : ℕ) = 2 ^ 7 by norm_num, word_two_pow (by norm_num)]

/-- The pointer `σ p` starts a run of `len` words inside one of the buffers. -/
def BufWin (σ : Val) (bufs : List (E × ℕ)) (p : V) (len : ℕ) : Prop :=
  ∃ q ∈ bufs, ∃ j : ℕ, σ p = q.1 * gen ^ j ∧ j + len ≤ q.2

theorem BufWin.inBuf {σ : Val} {bufs : List (E × ℕ)} {p : V} {len : ℕ}
    (h : BufWin σ bufs p len) {off : ℕ} (ho : off < len) : InBuf σ bufs p off := by
  obtain ⟨q, hq, j, e, hj⟩ := h
  exact ⟨q, hq, j, e, by omega⟩

/-- A run at `σ p'·g^m`, `m + 1` inside a run at `σ p'`. -/
theorem BufWin.shift {σ : Val} {bufs : List (E × ℕ)} {p p' : V} {len m : ℕ}
    (h : BufWin σ bufs p' len) (hm : m < len) (e : σ p = σ p' * gen ^ m) : InBuf σ bufs p 0 := by
  obtain ⟨q, hq, j, e', hj⟩ := h
  exact ⟨q, hq, j + m, by rw [e, e', mul_assoc, ← pow_add], by omega⟩

/-- **The window's loads land in buffers.** -/
theorem vtF_loadsInBuf (hl : args.length = 18) {bufs : List (E × ℕ)}
    (h13 : BufWin σv bufs (.n (val% «verify_tables» "fp_w")) 16)
    (hcur : BufWin σv bufs (.n (val% «verify_tables» "cursor@5")) vtNEv)
    {τs : ℕ → ℕ} (hkbt : ∀ t < 6, σv (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τs t)
    {n : ℕ} (hgn : σv (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hτn : ∀ t < 6, τs t ≤ n)
    (hcp : BufWin σv bufs (.n (val% «verify_tables» "zc_cprod")) (n + 1))
    (hpe : BufWin σv bufs (.n (val% «verify_tables» "zc_peq")) (n + 1)) :
    LoadsInBuf σv bufs ((vtPre.drop (pos% «verify_tables» "x@9")).take
      (pos% «verify_tables» "nxt[0]@58" - pos% «verify_tables» "x@9")) := by
  intro d p off hs
  rw [stmtsEqb_sound vtF_split] at hs
  rcases List.mem_append.mp hs with hs | hs
  swap
  · simp at hs
  cases hr : rdFpw (.atom (.load d p off))
  · have hf : Stmt.atom (.load d p off) ∈ vtFTags.flatMap vtFTagT := by
      rw [← stmtsEqb_sound vtF_cover]
      exact List.mem_filter.mpr ⟨hs, by simp [hr, autoB, Fwd.pureB, hintB]⟩
    obtain ⟨q, hq, hsq⟩ := List.mem_flatMap.mp hf
    rcases vtFTags_spec q hq with ⟨h0, hk⟩ | ⟨h1, -⟩ | ⟨h3, ht⟩ | h4
    · obtain ⟨a, k⟩ := q
      simp only at h0 hk
      subst h0
      simp only [vtFTagT, vtEvRest, List.mem_cons, List.not_mem_nil, or_false,
        Stmt.atom.injEq, Atom.load.injEq] at hsq
      obtain ⟨-, rfl, rfl⟩ := hsq
      exact hcur.inBuf hk
    · obtain ⟨a, j⟩ := q
      simp only at h1
      subst h1
      simp [vtFTagT, vtPermT, permA] at hsq
    · obtain ⟨a, t⟩ := q
      simp only at h3 ht
      subst h3
      obtain ⟨e1, e3⟩ := vtF_airVals (w := w) hl hkbt hgn hτn ht
      have hfilt := stmtsEqb_sound (vtAirT_rest t ht)
      simp only [vtFTagT] at hsq
      rw [hfilt] at hsq
      simp only [vtAirRest, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
        Atom.load.injEq, reduceCtorEq, false_or] at hsq
      rcases hsq with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact hcp.shift (by omega) e1
      · exact hpe.shift (by have := hτn t ht; omega) e3
    · subst h4
      simp [vtFTagT] at hsq
  · obtain ⟨d', off', e⟩ := rdFpw_load hr
    simp only [Stmt.atom.injEq, Atom.load.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hm : Stmt.atom (.load d (.n (val% «verify_tables» "fp_w")) off) ∈ vtEvL :=
      vtEvL_mem (vtF_mem hs) (fun _ _ _ h ↦ by cases h)
    have := List.all_eq_true.mp vtF_loadsBelow _ hm
    simp only at this
    have := List.all_eq_true.mp this (val% «verify_tables» "fp_w", 16) (by simp)
    exact h13.inBuf (by simpa using this)

end

/-! ## Facts of the data -/

/-- **The deployed shapes.** -/
structure VtShape (H : VtHonest) : Prop where
  hlm : H.lm ≤ 32
  hlmμ : H.lm ≤ H.point.length
  h19 : 19 ≤ H.point.length
  hμ33 : H.point.length < 33
  hr : H.rows.length = 6
  hτ31 : ∀ t < 6, vtHt H.rows t < 31
  hτμ : ∀ t < 6, vtHt H.rows t ≤ H.point.length
  hwl : H.weights.length = 16
  hll : H.values.length = 3
  hfitP : ((vtSizesP H.lm (vtHt H.rows)).map (2 ^ ·)).sum ≤ 2 ^ H.point.length
  hfitC : ((vtSizesC (vtHt H.rows)).map (2 ^ ·)).sum ≤ 2 ^ H.point.length
  hbc : H.bc.length = 2 ^ 23

theorem vtHt_eq {rows : List ℕ} (hr : rows.length = 6) {t : ℕ} (ht : t < 6) :
    vtHt rows t = max (log2Ceil (vtRw rows t)) (tableLogFloors.getD t 0) := by
  unfold vtHt vtRw tableHeightsOf
  rw [List.getD_eq_getElem _ _ (by simp [hr, tableLogFloors]; omega)]
  simp only [List.getElem_zipWith]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp [tableLogFloors]; omega)]

theorem vt_n_ge {H : VtHonest} (hr : H.rows.length = 6) {t : ℕ} (ht : t < 6) : H.τ t ≤ H.n := by
  have := (List.foldl_max_ge (tableHeightsOf H.rows) 0).2 (H.τ t) (by
    rw [vt_tableHeights_eq hr]; exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  exact this

theorem vt_n_ex {H : VtHonest} (hr : H.rows.length = 6) : ∃ t < 6, H.τ t = H.n := by
  rcases List.foldl_max_mem (tableHeightsOf H.rows) 0 with h | h
  · refine ⟨0, by norm_num, ?_⟩
    have := vt_n_ge hr (t := 0) (by norm_num)
    unfold VtHonest.n at this ⊢; rw [h] at this ⊢; omega
  · rw [vt_tableHeights_eq hr] at h
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    refine ⟨t, List.mem_range.mp ht, ?_⟩
    show vtHt H.rows t = (tableHeightsOf H.rows).foldl max 0
    rw [vt_tableHeights_eq hr]; exact e

theorem vt_target_eq (H : VtHonest) (ξ T0 T1 T2 : E)
    (h0 : T0 = H.busH.totals.getD 0 0) (h1 : T1 = H.busH.totals.getD 1 0)
    (h2 : T2 = H.busH.totals.getD 2 0) (hξ : ξ = H.ξ) :
    ξ ^ 11 * T0 + ξ ^ 12 * T1 + ξ ^ 13 * T2 = H.target := by
  subst h0 h1 h2 hξ
  simp only [VtHonest.target, VtHonest.nC, vt_nConstraints]
  rw [show 11 + nTrees = 14 from rfl, vt_powers_drop]
  simp only [VtHonest.busH, vtBus, dot, List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons,
    List.foldl_nil, List.getD_cons_zero, List.getD_cons_succ]
  ring

theorem vt_rowsT_length {H : VtHonest} (hr : H.rows.length = 6) : H.rowsT.length = 6 := by
  have hf : H.busH.forms.length = 6 :=
    (vt_forms3_shape H.bc H.lm hr H.weights H.beta H.point (H.xs4.take 2) (H.xs4.getD 2 0)
      (H.xs4.getD 3 0) H.share (H.values.getD 0 0) (H.values.getD 1 0) (H.values.getD 2 0)).1
  have hh : H.L.tableLogHeights.length = 6 := vt_tableHeightsOf_length hr
  have ht : tables.length = 6 := rfl
  simp only [VtHonest.rowsT, vtRows, List.length_zip, hh, hf, ht,
    LeanVM.Protocol.EndToEnd.Complete.length_tableWeights]
  rfl

theorem vt_rowsT_fst {H : VtHonest} (hr : H.rows.length = 6) : H.rowsT.map (·.1) = tables := by
  have hl := vt_rowsT_length hr
  unfold VtHonest.rowsT vtRows at hl ⊢
  exact List.map_fst_zip (by rw [List.length_zip] at hl; have : tables.length = 6 := rfl; omega)

theorem vt_rowsT_getD {H : VtHonest} (hr : H.rows.length = 6) {t : ℕ} (ht : t < 6) :
    (H.rowsT.getD t default).1 = tables.getD t default ∧ (H.rowsT.getD t default).2.1 = vtHt H.rows t := by
  have hl := vt_rowsT_length hr
  have e1 : (H.rowsT.getD t default).1 = tables.getD t default := by
    rw [← vt_rowsT_fst hr, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  refine ⟨e1, ?_⟩
  have hh : H.L.tableLogHeights = vtTauList (vtHt H.rows) := vt_tableHeights_eq hr
  unfold VtHonest.rowsT vtRows at hl ⊢
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [List.getElem_zip, hh]
  rw [← List.getD_eq_getElem _ 0, vtTauList_getD ht]

theorem vt_evsT_shape {H : VtHonest} (h : H.Ok) (hr : H.rows.length = 6) :
    H.evsT.length = 6 ∧ ∀ t < 6, (H.evsT.getD t []).length = vtWd.getD t 0 := by
  have hl := h.hevl
  rw [vt_rowsT_length hr] at hl
  refine ⟨hl, fun t ht ↦ ?_⟩
  have hz : (H.rowsT[t]'(by rw [vt_rowsT_length hr]; exact ht), H.evsT[t]'(by omega)) ∈
      List.zip H.rowsT H.evsT := by
    rw [List.mem_iff_getElem]
    exact ⟨t, by simp [vt_rowsT_length hr, hl, ht], by simp⟩
  have hw := (h.hevw _ hz).1
  simp only at hw
  have ht1 := (vt_rowsT_getD hr ht).1
  rw [List.getD_eq_getElem _ _ (by rw [vt_rowsT_length hr]; exact ht)] at ht1
  rw [List.getD_eq_getElem _ _ (by omega), hw, ht1, vtWd_eq t ht]

/-- A row of `w` evaluations, as `sentOf` sends it: the sent columns' words. -/
theorem sentVals_row (op m : ℕ) {e : List E} (he : e.length = m) :
    sentVals op (List.range m) e = ((List.range m).filter (sent op ·)).map (e.getD · 0) := by
  have : e = (List.range m).map (e.getD · 0) := by
    apply List.ext_getElem (by simp [he])
    intro i h1 _
    simp [List.getElem?_eq_getElem h1]
  conv_lhs => rw [this]
  exact vt_sentVals_map op _ _

/-- **Rows sending the same words** agree at every sent column. -/
theorem vt_rows_sent {X : List (Table × ℕ × List Form × E)} (hX : X.map (·.1) = tables)
    {A B : List (List E)} (hA : A.length = 6) (hB : B.length = 6)
    (hwA : ∀ t < 6, (A.getD t []).length = vtWd.getD t 0) (hwB : ∀ t < 6, (B.getD t []).length = vtWd.getD t 0)
    (h : (List.zip X A).flatMap sentOf = (List.zip X B).flatMap sentOf) :
    ∀ t < 6, ∀ c < vtWd.getD t 0, sent (tables.getD t default).opcode c = true →
      (A.getD t []).getD c 0 = (B.getD t []).getD c 0 := by
  have hXl : X.length = 6 := by simpa [tables] using congrArg List.length hX
  have key : ∀ (x : Table × ℕ × List Form × E) (a : List E) (t : ℕ), x.1 = tables.getD t default → t < 6 →
      a.length = vtWd.getD t 0 → sentOf (x, a) =
        ((List.range (vtWd.getD t 0)).filter (sent (tables.getD t default).opcode ·)).map (a.getD · 0) := by
    intro x a t hx ht ha
    simp only [sentOf]
    rw [hx, vtWd_eq t ht]
    exact sentVals_row _ _ ha
  match X, hXl, A, hA, B, hB with
  | [x0, x1, x2, x3, x4, x5], _, [a0, a1, a2, a3, a4, a5], _, [b0, b1, b2, b3, b4, b5], _ =>
    simp only [List.map_cons, List.map_nil] at hX
    have hx : x0.1 = tables.getD 0 default ∧ x1.1 = tables.getD 1 default ∧ x2.1 = tables.getD 2 default ∧
        x3.1 = tables.getD 3 default ∧ x4.1 = tables.getD 4 default ∧ x5.1 = tables.getD 5 default := by
      rw [← hX]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at h
    rw [key x0 a0 0 hx.1 (by norm_num) (hwA 0 (by norm_num)), key x0 b0 0 hx.1 (by norm_num) (hwB 0 (by norm_num)),
      key x1 a1 1 hx.2.1 (by norm_num) (hwA 1 (by norm_num)), key x1 b1 1 hx.2.1 (by norm_num) (hwB 1 (by norm_num)),
      key x2 a2 2 hx.2.2.1 (by norm_num) (hwA 2 (by norm_num)),
      key x2 b2 2 hx.2.2.1 (by norm_num) (hwB 2 (by norm_num)),
      key x3 a3 3 hx.2.2.2.1 (by norm_num) (hwA 3 (by norm_num)),
      key x3 b3 3 hx.2.2.2.1 (by norm_num) (hwB 3 (by norm_num)),
      key x4 a4 4 hx.2.2.2.2.1 (by norm_num) (hwA 4 (by norm_num)),
      key x4 b4 4 hx.2.2.2.2.1 (by norm_num) (hwB 4 (by norm_num)),
      key x5 a5 5 hx.2.2.2.2.2 (by norm_num) (hwA 5 (by norm_num)),
      key x5 b5 5 hx.2.2.2.2.2 (by norm_num) (hwB 5 (by norm_num))] at h
    obtain ⟨e0, h⟩ := List.append_inj h (by simp)
    obtain ⟨e1, h⟩ := List.append_inj h (by simp)
    obtain ⟨e2, h⟩ := List.append_inj h (by simp)
    obtain ⟨e3, h⟩ := List.append_inj h (by simp)
    obtain ⟨e4, e5⟩ := List.append_inj h (by simp)
    intro t ht c hc hs
    have hm : c ∈ (List.range (vtWd.getD t 0)).filter (sent (tables.getD t default).opcode ·) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hc, hs⟩
    interval_cases t
    · exact List.map_inj_left.mp e0 c hm
    · exact List.map_inj_left.mp e1 c hm
    · exact List.map_inj_left.mp e2 c hm
    · exact List.map_inj_left.mp e3 c hm
    · exact List.map_inj_left.mp e4 c hm
    · exact List.map_inj_left.mp e5 c hm

/-- **The evaluations the guest reads are the honest ones**: those the proof sends are the stream's, and
`KECCAK`'s row index the verifier computes is the one every accepting run has. -/
theorem vt_evsT_eq {H : VtHonest} (h : H.Ok) (hr : H.rows.length = 6) {σ : Val}
    (hs : vtEvs σ = H.sentW)
    (hidx : σ (.n (val% «verify_tables» "col_evals[105]")) = indexMle (H.pts.reverse.take (vtHt H.rows 5))) :
    vtEvsT σ = H.evsT := by
  obtain ⟨hA, hwA⟩ := vt_evsT_shape h hr
  have hX := vt_rowsT_fst hr
  have hwB : ∀ t < 6, ((vtEvsT σ).getD t []).length = vtWd.getD t 0 := fun t ht ↦ by
    simp [vtEvsT, vtEvT, List.getD_eq_getElem?_getD, ht]
  have hsent := vt_rows_sent hX hA (vtEvsT_length σ) hwA hwB
    (by rw [vt_evsT_sent σ H.rowsT hX, hs]; rfl)
  apply List.ext_getElem (by rw [vtEvsT_length, hA])
  intro t h1 h2
  have ht : t < 6 := by simpa [vtEvsT] using h1
  rw [← List.getD_eq_getElem _ [] h1, ← List.getD_eq_getElem _ [] h2]
  apply List.ext_getElem (by rw [hwA t ht, hwB t ht])
  intro c c1 c2
  have hc : c < vtWd.getD t 0 := by rw [hwB t ht] at c1; exact c1
  rw [← List.getD_eq_getElem _ 0 c1, ← List.getD_eq_getElem _ 0 c2]
  cases hsc : sent (tables.getD t default).opcode c
  · -- `KECCAK`'s row index
    have hk : t = 5 ∧ c = 105 := by
      simp only [sent, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hsc
      constructor
      · interval_cases t <;> first | rfl | exact absurd hsc.1 (by decide)
      · exact hsc.2.trans vtKIdx_eq.2.symm
    obtain ⟨rfl, rfl⟩ := hk
    have hz : (H.rowsT.getD 5 default, H.evsT.getD 5 []) ∈ List.zip H.rowsT H.evsT := by
      rw [List.getD_eq_getElem _ _ (by rw [vt_rowsT_length hr]; norm_num),
        List.getD_eq_getElem _ _ (by rw [hA]; norm_num), List.mem_iff_getElem]
      exact ⟨5, by simp [vt_rowsT_length hr, hA], by simp⟩
    obtain ⟨-, hrow⟩ := h.hevw _ hz
    obtain ⟨r1, r2⟩ := vt_rowsT_getD hr (t := 5) (by norm_num)
    have hA5 := hwA 5 (by norm_num)
    have hw5 : (H.rowsT.getD 5 default).1.width = 159 := by rw [r1, vtWd_eq 5 (by norm_num)]; rfl
    have hl5 : (H.evsT.getD 5 []).length = 159 := hA5
    have hv := hrow 105 ((H.evsT.getD 5 []).getD 105 0) (by
      rw [hw5, List.mem_iff_getElem]
      refine ⟨105, by rw [List.length_zip, List.length_range, hl5]; norm_num, ?_⟩
      rw [List.getElem_zip, List.getElem_range, List.getD_eq_getElem (H.evsT.getD 5 []) 0 (by rw [hl5]; norm_num)])
      (by rw [r1]; exact hsc)
    rw [hv, r2, show (vtEvsT σ).getD 5 [] = vtEvT σ 5 by simp [vtEvsT, List.getD_eq_getElem?_getD],
      vt_evT_getD σ 5 105 (by decide)]
    simp [vtEvAt, hidx]
  · exact (hsent t ht c hc hsc).symm

theorem shW_length (H : VtHonest) : H.shW.length = 12 := by
  simp [VtHonest.shW]

theorem ownW_length (H : VtHonest) (B : VtBases) : (H.ownW B).length = 95 := by
  simp [VtHonest.ownW, shW_length]

theorem ownB_length (H : VtHonest) (B : VtBases) : (H.ownB B).length = 95 := by
  simp [VtHonest.ownB, VtHonest.sizes, VtHonest.shSizes, LeanVM.Guest.Memory.length_bases]

/-- The own buffers' honest words fill their allocations. -/
theorem ownW_lengths (H : VtHonest) (B : VtBases) : (H.ownW B).map List.length = H.sizes := by
  have r : ∀ (m : ℕ) (f : ℕ → List E) (k : ℕ), (∀ i, (f i).length = k) →
      ((List.range m).map f).map List.length = List.replicate m k := fun m f k hf ↦ by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [hf]
  have hsh : H.shW.map List.length = H.shSizes := by
    simp only [VtHonest.shW, VtHonest.shSizes, List.map_flatMap, List.map_cons, List.map_nil,
      vtShEqW_length, vtShGW_length, VtHonest.μ]
  simp only [VtHonest.ownW, VtHonest.sizes, List.map_append, hsh,
    r 3 _ 34 (fun _ ↦ offBits_length _), r 38 _ 9 (fun _ ↦ offDigits_length _ _),
    r 32 _ 9 (fun _ ↦ offDigits_length _ _)]
  rw [show List.replicate 70 9 = List.replicate 38 9 ++ List.replicate 32 9 from
    (List.replicate_add 38 32 9).symm]
  simp [VtHonest.μ, vtGKeyW, vtGSizeW, vtGBaseW, vtGOrdW, vtIdxBufW, zcRoundsW_len, zcCprodW, zcRkW]
  omega

/-- Honest words padded to their allocation read their own prefix. -/
theorem tbReads_unpad {rd : Reader} {p : E} {l pad : List E} {m : ℕ} (h : ReadsAt rd p (l.take m ++ pad))
    (hl : l.length ≤ m) : ReadsAt rd p l := by
  rw [List.take_of_length_le hl] at h; exact (tbReadsAt_append.mp h).1

theorem tb_load_of {rd : Reader} {p : E} {l : List E} (h : ReadsAt rd p l) {k : ℕ}
    (hk : k < l.length) : LoadHolds rd p k (l.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

theorem vtAllocVars_head : vtAllocVars.getD 0 0 = val% «verify_tables» "group_key" ∧
    vtAllocVars.getD 1 0 = val% «verify_tables» "group_size" ∧ vtAllocVars.getD 2 0 = val% «verify_tables» "group_base" ∧
    vtAllocVars.getD 3 0 = val% «verify_tables» "group_order" ∧ vtAllocVars.getD 16 0 = val% «verify_tables» "zeta1" ∧
    vtAllocVars.getD 17 0 = val% «verify_tables» "block_index_mle" := by decide
theorem vtAllocVars_Sh : ∀ t < 6, vtAllocVars.getD (4 + 2 * t) 0 = vtShV t + 11 ∧
    vtAllocVars.getD (5 + 2 * t) 0 = vtShV t + 15 := by decide
theorem vtAllocVars_F : ∀ b < 3, vtAllocVars.getD (18 + b) 0 = vtFwW b + 6 := by decide
theorem vtAllocVars_P : ∀ i < 38, vtAllocVars.getD (21 + i) 0 = (vtPushSel.getD i default).2.2.1 := by
  decide
theorem vtAllocVars_C : ∀ i < 32, vtAllocVars.getD (59 + i) 0 =
    (vtCountSel.getD i default).2.2.1 := by decide
theorem vtAllocVars_Z : vtAllocVars.getD 91 0 = val% «verify_tables» "zc_rounds" ∧
    vtAllocVars.getD 92 0 = val% «verify_tables» "zc_cprod" ∧
    vtAllocVars.getD 93 0 = val% «verify_tables» "zc_rk" ∧ vtAllocVars.getD 94 0 = val% «verify_tables» "zc_peq" := by
  decide

/-- A list index bound, by the lists' lengths. -/
local macro "len_omega" : tactic => `(tactic| (simp (config := { failIfUnchanged := false }) only
  [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, shW_length]; omega))

section
variable (H : VtHonest) (B : VtBases)

theorem ownW_getD_head {j : ℕ} (hj : j < 4) : (H.ownW B).getD j [] =
    [vtGKeyW H.lm H.τ, vtGSizeW H.lm H.τ, vtGBaseW H.lm H.τ, vtGOrdW H.lm H.τ].getD j [] := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by len_omega)]

theorem ownW_getD_sh {t : ℕ} (ht : t < 6) : (H.ownW B).getD (4 + 2 * t) [] = vtShEqW H.point H.τ t ∧
    (H.ownW B).getD (5 + 2 * t) [] = vtShGW H.point H.τ t := by
  have e : ∀ k < 12, (H.ownW B).getD (4 + k) [] = H.shW.getD k [] := by
    intro k hk
    unfold VtHonest.ownW
    simp only [List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append _ _ _ _ (by len_omega)]
    simp
  rw [show 5 + 2 * t = 4 + (2 * t + 1) by omega, e _ (by omega), e _ (by omega)]
  simp only [VtHonest.shW]
  interval_cases t <;> exact ⟨rfl, rfl⟩

theorem ownW_getD_mid {k : ℕ} (hk : k < 2) : (H.ownW B).getD (16 + k) [] =
    [H.point.map (1 + ·), vtIdxBufW H.point H.lm].getD k [] := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append _ _ _ _ (by len_omega)]
  simp [shW_length, show 16 + k - 4 - 12 = k by omega]

theorem ownW_getD_F {b : ℕ} (hb : b < 3) : (H.ownW B).getD (18 + b) [] = offBits (H.offP.getD b 0) := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega), List.getD_append _ _ _ _ (by len_omega)]
  simp [List.getD_eq_getElem?_getD, shW_length, show 18 + b - 4 - 12 - 2 = b by omega, hb]

theorem ownW_getD_P {i : ℕ} (hi : i < 38) : (H.ownW B).getD (21 + i) [] =
    offDigits (H.offP.getD (3 + i) 0) (H.τ (vtPushSel.getD i default).2.2.2.1) := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append _ _ _ _ (by len_omega)]
  simp [List.getD_eq_getElem?_getD, shW_length, show 21 + i - 4 - 12 - 2 - 3 = i by omega, hi]

theorem ownW_getD_C {i : ℕ} (hi : i < 32) : (H.ownW B).getD (59 + i) [] =
    offDigits (H.offC.getD i 0) (H.τ (vtCountSel.getD i default).2.2.2.1) := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append _ _ _ _ (by len_omega)]
  simp [List.getD_eq_getElem?_getD, shW_length, show 59 + i - 4 - 12 - 2 - 3 - 38 = i by omega, hi]

theorem ownW_getD_Z {k : ℕ} (_hk : k < 4) : (H.ownW B).getD (91 + k) [] =
    [(zcRoundsW (fun _ ↦ 0) H.Sz H.target (vtCurZ B) H.xsR H.n).take 105 ++
        List.replicate (105 - 3 * (H.n + 1)) 0,
      (zcCprodW H.Sz H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0,
      (zcRkW H.Sz H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0,
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
        List.replicate (35 - (H.n + 1)) 0].getD k [] := by
  unfold VtHonest.ownW
  rw [List.getD_append_right _ _ _ _ (by len_omega)]
  congr 1
  simp [shW_length]

end

theorem loadsInBuf_mono {σ : Val} {b1 b2 : List (E × ℕ)} {blk : List Stmt}
    (hsub : ∀ q ∈ b1, ∃ q' ∈ b2, q'.1 = q.1 ∧ q.2 ≤ q'.2) (h : LoadsInBuf σ b1 blk) :
    LoadsInBuf σ b2 blk := by
  intro d p off hm
  obtain ⟨q, hq, j, hp, hj⟩ := h d p off hm
  obtain ⟨q', hq', e1, e2⟩ := hsub q hq
  exact ⟨q', hq', j, by rw [e1]; exact hp, by omega⟩

theorem vt_alloc_vals {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 18) :
    ∀ x ∈ vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz, vtσ rd w args x.1 = w x.1.idx := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  have hg := vt_goodS (rd := rd) (w := w) hl hs
  cases s with
  | atom a =>
    cases a with
    | hint hk =>
      cases hk with
      | alloc d n =>
        simp only [LeanVM.Guest.Memory.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx; exact hg
      | allocDyn d n =>
        simp only [LeanVM.Guest.Memory.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx; exact hg
      | _ => simp [LeanVM.Guest.Memory.Stmt.allocSz] at hsx
    | _ => simp [LeanVM.Guest.Memory.Stmt.allocSz] at hsx
  | _ => simp [LeanVM.Guest.Memory.Stmt.allocSz] at hsx

theorem vt_alloc_var {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 18) {v : ℕ}
    (hv : v ∈ vtAllocVars) : vtσ rd w args (.n v) = w v := by
  have : V.n v ∈ (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map (fun x ↦ x.1) := by
    rw [vt_allocs]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.mp this
  have := vt_alloc_vals (rd := rd) (w := w) hl x hx
  rw [e] at this
  exact this

theorem word_g34 : word 17179869184 0 = gen ^ 34 := by
  rw [word_eOfNat, gen_pow_eq_ofK]
  show ofK (K.ofBits 17179869184) = ofK (Parameters.addressOfIndex 34)
  rw [show K.ofBits 17179869184 = Parameters.addressOfIndex 34 by decide +kernel]

theorem logG_gen_pow {e : ℕ} (he : e < 2 ^ 64 - 1) : LeanVM.Guest.Memory.logG (gen ^ e) = e := by
  rw [gen_pow_eq_ofK]; exact LeanVM.Guest.Memory.logG_spec he

/-- **The body, by its five ranges.** -/
theorem forall_vtPre {P : Stmt → Prop}
    (h1 : ∀ s ∈ (vtPre.drop 0).take (pos% «verify_tables» "block_index_mle"), P s)
    (h2 : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "block_index_mle")).take
      (span% «verify_tables» "block_index_mle" "g_zc_n"), P s)
    (h3 : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "g_zc_n")).take 129, P s)
    (h4 : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "x@9")).take
      (pos% «verify_tables» "nxt[0]@58" - pos% «verify_tables» "x@9"), P s)
    (h5 : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "nxt[0]@58")).take 27, P s) : ∀ s ∈ vtPre, P s := by
  have hlen : vtPre.length = pos% «verify_tables» "nxt[0]@58" + 27 := by decide +kernel
  have h := forall_slice_join (a := 0) (l1 := pos% «verify_tables» "block_index_mle") h1
    (forall_slice_join (l1 := span% «verify_tables» "block_index_mle" "g_zc_n") h2
      (forall_slice_join (l1 := 129) h3 (forall_slice_join (l1 := pos% «verify_tables» "nxt[0]@58" -
        pos% «verify_tables» "x@9") h4 h5)))
  intro s hs
  apply h
  rw [List.drop_zero, List.take_of_length_le (by rw [hlen])]
  exact hs

set_option maxRecDepth 100000 in
theorem vt_allocSz : (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map (fun x ↦ x.2) =
    ([.inl 24, .inl 24, .inl 24, .inl 24] : List (ℕ ⊕ V)) ++
      ((List.range 6).flatMap fun t ↦ ([.inr (.n (vtShV t + 10)), .inr (.n (vtShV t + 14))] : List (ℕ ⊕ V))) ++
      ([.inr (.n (val% «verify_tables» "g_bus_mu")), .inl 114,
      .inr (.n (val% «verify_tables» "offset_bits@1~0")), .inr (.n (val% «verify_tables» "offset_bits@2~0")),
      .inr (.n (val% «verify_tables» "offset_bits@3~0"))] : List (ℕ ⊕ V)) ++
      List.replicate 70 (Sum.inl 9 : ℕ ⊕ V) ++ ([.inl 105, .inl 35, .inl 34, .inl 35] : List (ℕ ⊕ V)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vt_bits_consts : stmtsEqb [.atom (.const (.n (val% «verify_tables» "offset_bits@1~0")) (word 17179869184 0))]
      ((vtPre.drop (pos% «verify_tables» "offset_bits@1~0")).take 1) = true ∧
    stmtsEqb [.atom (.const (.n (val% «verify_tables» "offset_bits@2~0")) (word 17179869184 0))]
      ((vtPre.drop (pos% «verify_tables» "offset_bits@2~0")).take 1) = true ∧
    stmtsEqb [.atom (.const (.n (val% «verify_tables» "offset_bits@3~0")) (word 17179869184 0))]
      ((vtPre.drop (pos% «verify_tables» "offset_bits@3~0")).take 1) = true := by
  simp only [vtPre_drop]; decide +kernel

section
variable {H : VtHonest} {B : VtBases} {rd : Reader}

theorem vt_lin_reads (hm : MemLay rd (H.linL B ++ H.ownL B)) {q : ℕ × List E}
    (hq : q ∈ H.linL B) : ReadsAt rd (ofK (addressOfIndex q.1)) q.2 :=
  hm q (List.mem_append_left _ hq)

theorem vt_own_mem {j : ℕ} (hj : j < 95) :
    ((H.ownB B).getD j 0, (H.ownW B).getD j []) ∈ H.ownL B := by
  have hb := ownB_length H B
  have ho := ownW_length H B
  rw [VtHonest.ownL, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact List.mem_iff_getElem.mpr ⟨j, by simp [hb, ho]; omega, by simp⟩

theorem vt_own_memX {j : ℕ} (hj : j < 95) (h91 : j ≠ 91) :
    ((H.ownB B).getD j 0, (H.ownW B).getD j []) ∈ (H.ownL B).eraseIdx 91 := by
  have hb := ownB_length H B
  have ho := ownW_length H B
  rw [VtHonest.ownL, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact List.mem_eraseIdx_iff_getElem?.mpr ⟨j, h91, by
    rw [List.getElem?_zip_eq_some, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    exact ⟨rfl, rfl⟩⟩

theorem vt_own_reads (hm : MemLay rd (H.linL B ++ H.ownL B)) {j : ℕ} (hj : j < 95) :
    ReadsAt rd (vtW H B (vtAllocVars.getD j 0)) ((H.ownW B).getD j []) := by
  rw [vtW_alloc H B hj]
  exact hm _ (List.mem_append_right _ (vt_own_mem hj))

theorem vt_own_reads' (hm : MemLay rd (H.linL B ++ H.ownL B)) {j v : ℕ}
    (hj : j < 95) (hv : vtAllocVars.getD j 0 = v) {ws : List E} (he : (H.ownW B).getD j [] = ws) :
    ReadsAt rd (vtW H B v) ws := hv ▸ he ▸ vt_own_reads hm hj

end

/-- The buffers the loads read: the layout's, and the exponent table's window section. -/
noncomputable def VtHonest.bufs (H : VtHonest) (B : VtBases) : List (E × ℕ) :=
  (H.linL B ++ H.ownL B).map fun q ↦ (ofK (addressOfIndex q.1), q.2.length)

/-- The buffers the loads not through the round records' pointers read: the layout's but the round records'
(`91`). -/
noncomputable def VtHonest.bufsX (H : VtHonest) (B : VtBases) : List (E × ℕ) :=
  (H.linL B ++ (H.ownL B).eraseIdx 91).map fun q ↦ (ofK (addressOfIndex q.1), q.2.length)

/-- **`verify_tables`' loads**: in the caller's or its own buffers but the round records', or a record's first three
words through `zc_rounds` or `zc_last`. -/
def VtLoadsX (H : VtHonest) (B : VtBases) (σ : Val) : Prop :=
  σ (.n (val% «verify_tables» "zc_rounds")) = vtW H B (val% «verify_tables» "zc_rounds") ∧
    σ (.n (val% «verify_tables» "zc_last")) = vtW H B (val% «verify_tables» "zc_rounds") * gen ^ (3 * H.n) ∧
    ∀ d p off, Stmt.atom (.load d p off) ∈ vtPre → InBuf σ (H.bufsX B) p off ∨
      ((p = .n (val% «verify_tables» "zc_rounds") ∨ p = .n (val% «verify_tables» "zc_last")) ∧ off ≤ 2)

/-- The honest returns: the token (free, `0`), the cursor past the stream, `g^n`, the bytecode value, the
public input's challenge and the evaluations' cursor (`col_eval_words`). -/
noncomputable def VtHonest.retsH (H : VtHonest) (B : VtBases) : List E :=
  [0, ofK (addressOfIndex B.cur) * gen ^ 13 * gen ^ 2 * gen ^ (3 * H.n) * gen ^ 219,
    gen ^ H.n, H.bv, H.rm, ofK (addressOfIndex B.cur) * gen ^ 13 * gen ^ 2 * gen ^ (3 * H.n)]

/-- What the calls' placement reads of the valuation: `kappa_base` and the shared lengths. -/
def VtKbSh (H : VtHonest) (σ : Val) : Prop :=
  (∀ i < 8, σ (.n ((val% «verify_tables» "kb[0]") + i)) = gen ^ ([0, H.lm] ++ vtTauList H.τ).getD i 0) ∧
    ∀ t < 6, σ (.n (vtShLen t)) = gen ^ (H.μ - H.τ t)

theorem take2_eq {xs : List E} (h : xs.length = 4) : xs.take 2 = [xs.getD 0 0, xs.getD 1 0] := by
  match xs, h with
  | [a, b, c, d], _ => rfl

theorem list4_eq {xs : List E} (h : xs.length = 4) :
    xs = [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0] := by
  match xs, h with
  | [a, b, c, d], _ => rfl

/-- `bcRec`'s next claim, in the tail round's form. -/
theorem bcRec_succ_snd (S : Fs) (cl : E) (ws : List E) (j : ℕ) :
    (bcRec S cl ws (j + 1)).2 = ws.getD (2 * j) 0 + bcCh S cl ws j *
      ((bcRec S cl ws j).2 + (1 + bcCh S cl ws j) * ws.getD (2 * j + 1) 0) := by
  rw [tail_eval]; rfl

/-- The sent words of six rows of the tables' widths: `N_COL_EVALS`. -/
theorem vt_sent_length {X : List (Table × ℕ × List Form × E)} (hX : X.map (·.1) = tables)
    {A : List (List E)} (hA : A.length = 6) (hwA : ∀ t < 6, (A.getD t []).length = vtWd.getD t 0) :
    ((List.zip X A).flatMap sentOf).length = vtNEv := by
  have hB := vt_evsT_sent (fun _ ↦ 0) X hX
  have hBl : (vtEvs fun _ ↦ 0).length = vtNEv := vtEvs_length _
  rw [← hB] at hBl
  rw [← hBl]
  have hXl : X.length = 6 := by simpa [tables] using congrArg List.length hX
  have hwB : ∀ t < 6, ((vtEvsT fun _ ↦ 0).getD t []).length = vtWd.getD t 0 := fun t ht ↦ by
    simp [vtEvsT, vtEvT, List.getD_eq_getElem?_getD, ht]
  have key : ∀ (x : Table × ℕ × List Form × E) (a : List E) (t : ℕ), x.1 = tables.getD t default → t < 6 →
      a.length = vtWd.getD t 0 → (sentOf (x, a)).length =
        ((List.range (vtWd.getD t 0)).filter (sent (tables.getD t default).opcode ·)).length := by
    intro x a t hx ht ha
    simp only [sentOf]
    rw [hx, vtWd_eq t ht, sentVals_row _ _ ha, List.length_map]
  have hBl6 := vtEvsT_length (fun _ ↦ 0)
  generalize vtEvsT (fun _ ↦ 0) = Bv at hwB hBl6 ⊢
  match X, hXl, A, hA, Bv, hBl6 with
  | [x0, x1, x2, x3, x4, x5], _, [a0, a1, a2, a3, a4, a5], _, [b0, b1, b2, b3, b4, b5], _ =>
    simp only [List.map_cons, List.map_nil] at hX
    have hx : x0.1 = tables.getD 0 default ∧ x1.1 = tables.getD 1 default ∧ x2.1 = tables.getD 2 default ∧
        x3.1 = tables.getD 3 default ∧ x4.1 = tables.getD 4 default ∧ x5.1 = tables.getD 5 default := by
      rw [← hX]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    rw [key x0 a0 0 hx.1 (by norm_num) (hwA 0 (by norm_num)), key x0 b0 0 hx.1 (by norm_num) (hwB 0 (by norm_num)),
      key x1 a1 1 hx.2.1 (by norm_num) (hwA 1 (by norm_num)), key x1 b1 1 hx.2.1 (by norm_num) (hwB 1 (by norm_num)),
      key x2 a2 2 hx.2.2.1 (by norm_num) (hwA 2 (by norm_num)),
      key x2 b2 2 hx.2.2.1 (by norm_num) (hwB 2 (by norm_num)),
      key x3 a3 3 hx.2.2.2.1 (by norm_num) (hwA 3 (by norm_num)),
      key x3 b3 3 hx.2.2.2.1 (by norm_num) (hwB 3 (by norm_num)),
      key x4 a4 4 hx.2.2.2.2.1 (by norm_num) (hwA 4 (by norm_num)),
      key x4 b4 4 hx.2.2.2.2.1 (by norm_num) (hwB 4 (by norm_num)),
      key x5 a5 5 hx.2.2.2.2.2 (by norm_num) (hwA 5 (by norm_num)),
      key x5 b5 5 hx.2.2.2.2.2 (by norm_num) (hwB 5 (by norm_num))]

/-! ## The bytecode share on the honest oracle -/

section
variable {H : VtHonest} {B : VtBases} {rd : Reader}

local notation "σh" => vtσ rd (vtW H B) (H.args B)

/-- **The bytecode share's hypotheses** on the honest oracle and a free reader: `bc_point` holds the slot point
the permutation and the tail rounds return, each tail round's returns are its meaning, the last claim is the
accepted one, and the cursor ends thirteen words on. -/
theorem vt_bcHyp (h : H.Ok) (hf : rd.free = true) (mCur : ReadsAt rd (ofK (addressOfIndex B.cur)) H.curW)
    (mBcp : ReadsAt rd (ofK (addressOfIndex B.bcp)) H.slots) :
    ReadsAt rd (σh (.n (val% «verify_tables» "bc_point"))) (vtBcSlots σh) ∧
    MeaningOpeningTailRound rd [σh (.n (val% «verify_tables» "nxt[2]@2")), σh (.n (val% «verify_tables» "bfs0@1~5")), σh (.n (val% «verify_tables» "bc_claim@1")), σh (.n (val% «verify_tables» "tabs"))]
      [σh (.n (val% «verify_tables» "bfs0@1")), σh (.n (val% «verify_tables» "cursor@2")), σh (.n (val% «verify_tables» "bc_claim@2")), σh (.n (val% «verify_tables» "bc_r@1"))] ∧
    MeaningOpeningTailRound rd [σh (.n (val% «verify_tables» "bfs0@1")), σh (.n (val% «verify_tables» "cursor@2")), σh (.n (val% «verify_tables» "bc_claim@2")), σh (.n (val% «verify_tables» "tabs"))]
      [σh (.n (val% «verify_tables» "bfs0@2")), σh (.n (val% «verify_tables» "cursor@3")), σh (.n (val% «verify_tables» "bc_claim@3")), σh (.n (val% «verify_tables» "bc_r@2"))] ∧
    MeaningOpeningTailRound rd [σh (.n (val% «verify_tables» "bfs0@2")), σh (.n (val% «verify_tables» "cursor@3")), σh (.n (val% «verify_tables» "bc_claim@3")), σh (.n (val% «verify_tables» "tabs"))]
      [σh (.n (val% «verify_tables» "bfs0@3")), σh (.n (val% «verify_tables» "cursor@4")), σh (.n (val% «verify_tables» "bc_claim@4")), σh (.n (val% «verify_tables» "bc_r@3"))] ∧
    σh (.n (val% «verify_tables» "bc_claim@4")) = dot (eqKernel (vtBcSlots σh)) H.weights * σh (.n (val% «verify_tables» "x@8")) ∧
    σh (.n (val% «verify_tables» "cursor@4")) = (H.args B).getD 1 0 * gen ^ 13 ∧ σh (.n (val% «verify_tables» "x@8")) = H.bcW.getD 9 0 := by
  have hl : (H.args B).length = 18 := rfl
  set c := ofK (addressOfIndex B.cur) with hc
  obtain ⟨a0, a1, a2, a3, hxa⟩ : ∃ a0 a1 a2 a3, H.xs4 = [a0, a1, a2, a3] := by
    match H.xs4, h.hx4 with
    | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, H.bcW = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
    match H.bcW, h.hbcW with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩
  -- the stream's first fifteen words
  have mPre : ReadsAt rd c (H.xs4 ++ H.bcW ++ [H.nc]) := by
    have := mCur
    rw [VtHonest.curW, VtHonest.words, tbReadsAt_append, tbReadsAt_append] at this
    exact this.1.1
  rw [hxa, hb] at mPre
  simp only [List.cons_append, List.nil_append] at mPre
  have rd1 : ∀ (a : ℕ) (x : E), LoadHolds rd c a x → LoadHolds rd (c * gen ^ a) 0 x := fun a x hx ↦ by
    rw [loadHolds_mul_gen_pow]; exact hx
  have rd2 : ∀ (a : ℕ) (x y : E), LoadHolds rd c a x → LoadHolds rd c (a + 1) y →
      ReadsAt rd (c * gen ^ a) [x, y] := fun a x y hx hy ↦ tbReadsAt_gen_pow_mul.mpr fun k hk ↦ by
    match k, hk with
    | 0, _ => exact hx
    | 1, _ => exact hy
  -- the oracle's words and the valuation's
  obtain ⟨w0, wc2, wl2, wr1, wc3, wl3, wr2, wc4, wl4, wr3⟩ := vtW_bc H B
  have pc : σh (.n (val% «verify_tables» "cursor@1")) = c := vt_param hl (by norm_num)
  have k2 := vt_goodAt (rd := rd) (w := vtW H B) hl 1342 (.atom (.keccak [.n (val% «verify_tables» "rate[0]@2"), .n (val% «verify_tables» "rate[1]@2"), .n (val% «verify_tables» "rate[2]@2"), .n (val% «verify_tables» "rate[3]@2"), .n (val% «verify_tables» "rate[4]@2"), .n (val% «verify_tables» "rate[5]@2"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]")] (.n (val% «verify_tables» "nxt[2]@1")) [.n (val% «verify_tables» "nxt[0]@2"), .n (val% «verify_tables» "nxt[1]@2"), .n (val% «verify_tables» "nxt[2]@2")] 0 (.ofBits { w0 := true, w1 := true, more := true, cont := true })))
    (by decide +kernel)
  simp only [GoodS, fixNe, Good] at k2
  have g1 := vt_goodAt (rd := rd) (w := vtW H B) hl 1352 (.call 9 [.n (val% «verify_tables» "nxt[2]@2"), .n (val% «verify_tables» "bfs0@1~5"), .n (val% «verify_tables» "bc_claim@1"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "bc_r@1")])
    (by decide +kernel)
  have g2 := vt_goodAt (rd := rd) (w := vtW H B) hl 1354 (.call 9 [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "bc_r@2")])
    (by decide +kernel)
  have g3 := vt_goodAt (rd := rd) (w := vtW H B) hl 1356 (.call 9 [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@3"), .n (val% «verify_tables» "cursor@4"), .n (val% «verify_tables» "bc_claim@4"), .n (val% «verify_tables» "bc_r@3")])
    (by decide +kernel)
  simp only [GoodS, fixNe] at g1 g2 g3
  have s0 : σh (.n (val% «verify_tables» "nxt[0]@2")) = H.slots.getD 0 0 := (k2.2.2 _ (by simp)).trans w0
  have vc2 : σh (.n (val% «verify_tables» "cursor@2")) = c * gen ^ 9 := (g1 _ (by simp)).trans wc2
  have vl2 := (g1 (.n (val% «verify_tables» "bc_claim@2")) (by simp)).trans wl2
  have vr1 : σh (.n (val% «verify_tables» "bc_r@1")) = H.slots.getD 1 0 := (g1 _ (by simp)).trans wr1
  have vc3 : σh (.n (val% «verify_tables» "cursor@3")) = c * gen ^ 11 := (g2 _ (by simp)).trans wc3
  have vl3 := (g2 (.n (val% «verify_tables» "bc_claim@3")) (by simp)).trans wl3
  have vr2 : σh (.n (val% «verify_tables» "bc_r@2")) = H.slots.getD 2 0 := (g2 _ (by simp)).trans wr2
  have vc4 : σh (.n (val% «verify_tables» "cursor@4")) = c * gen ^ 13 := (g3 _ (by simp)).trans wc4
  have vl4 := (g3 (.n (val% «verify_tables» "bc_claim@4")) (by simp)).trans wl4
  have vr3 : σh (.n (val% «verify_tables» "bc_r@3")) = H.slots.getD 3 0 := (g3 _ (by simp)).trans wr3
  -- the stream words read
  have x5 := (vt_readAt (rd := rd) (w := vtW H B) hl 1330 (d := (.n (val% «verify_tables» "x@5"))) (p := (.n (val% «verify_tables» "cursor@1"))) (off := 4)
    (by decide +kernel) (by decide +kernel) (by rw [pc]; exact (mPre 4 (by norm_num) : LoadHolds rd c 4 b0))).1
  have x6 := (vt_readAt (rd := rd) (w := vtW H B) hl 1334 (d := (.n (val% «verify_tables» "x@6"))) (p := (.n (val% «verify_tables» "cursor@1"))) (off := 5)
    (by decide +kernel) (by decide +kernel) (by rw [pc]; exact (mPre 5 (by norm_num) : LoadHolds rd c 5 b1))).1
  have x7 := (vt_readAt (rd := rd) (w := vtW H B) hl 1338 (d := (.n (val% «verify_tables» "x@7"))) (p := (.n (val% «verify_tables» "cursor@1"))) (off := 6)
    (by decide +kernel) (by decide +kernel) (by rw [pc]; exact (mPre 6 (by norm_num) : LoadHolds rd c 6 b2))).1
  have x8 := (vt_readAt (rd := rd) (w := vtW H B) hl 1358 (d := (.n (val% «verify_tables» "x@8"))) (p := (.n (val% «verify_tables» "cursor@4"))) (off := 0)
    (by decide +kernel) (by decide +kernel) (by rw [vc4]; exact rd1 13 b9 (mPre 13 (by norm_num)))).1
  obtain ⟨cl1, bf5⟩ := vt_bc_claim1 (rd := rd) (w := vtW H B) hl
  -- the slot sumcheck, honestly
  have hsl : ∀ k < 4, bcCh (bcS0 H.s1 H.bcW) (H.bcW.getD 0 0) (bcWs H.bcW) k = H.slots.getD k 0 := by
    intro k hk
    interval_cases k <;> rfl
  have hws : bcWs H.bcW = [b1, b2, b3, b4, b5, b6, b7, b8] := by rw [hb]; rfl
  have hcl : H.bcW.getD 0 0 = b0 := by rw [hb]; rfl
  have e1 : σh (.n (val% «verify_tables» "bc_claim@1")) = (bcRec (bcS0 H.s1 H.bcW) (H.bcW.getD 0 0) (bcWs H.bcW) 1).2 := by
    rw [cl1, x5, x6, x7, s0, bcRec_succ_snd _ _ _ 0, hsl 0 (by norm_num), hws, hcl]; rfl
  have hslots : vtBcSlots σh = H.slots := by
    rw [vtBcSlots, s0, vr1, vr2, vr3]; rfl
  refine ⟨by rw [vt_param (i := val% «verify_tables» "bc_point") hl (by norm_num), hslots]; exact mBcp, ?_, ?_, ?_, ?_, vc4, x8.trans (by rw [hb]; rfl)⟩
  · simp only [MeaningOpeningTailRound]
    refine ⟨b3, b4, by rw [bf5, pc]; exact rd2 7 b3 b4 (mPre 7 (by norm_num)) (mPre 8 (by norm_num)),
      σh (.n (val% «verify_tables» "bc_r@1")), 0, σh (.n (val% «verify_tables» "bfs0@1")), PermR.free hf _ _ _ _ _, ?_⟩
    rw [vc2, bf5, pc, vl2, vr1, e1, bcRec_succ_snd _ _ _ 1, hsl 1 (by norm_num), hws]
    simp only [List.cons.injEq, true_and, and_true]
    exact ⟨by rw [mul_assoc, ← pow_add], rfl⟩
  · simp only [MeaningOpeningTailRound]
    refine ⟨b5, b6, by rw [vc2]; exact rd2 9 b5 b6 (mPre 9 (by norm_num)) (mPre 10 (by norm_num)),
      σh (.n (val% «verify_tables» "bc_r@2")), 0, σh (.n (val% «verify_tables» "bfs0@2")), PermR.free hf _ _ _ _ _, ?_⟩
    rw [vc3, vc2, vl3, vr2, vl2, bcRec_succ_snd _ _ _ 2, hsl 2 (by norm_num), hws]
    simp only [List.cons.injEq, true_and, and_true]
    exact ⟨by rw [mul_assoc, ← pow_add], rfl⟩
  · simp only [MeaningOpeningTailRound]
    refine ⟨b7, b8, by rw [vc3]; exact rd2 11 b7 b8 (mPre 11 (by norm_num)) (mPre 12 (by norm_num)),
      σh (.n (val% «verify_tables» "bc_r@3")), 0, σh (.n (val% «verify_tables» "bfs0@3")), PermR.free hf _ _ _ _ _, ?_⟩
    rw [vc4, vc3, vl4, vr3, vl3, bcRec_succ_snd _ _ _ 3, hsl 3 (by norm_num), hws]
    simp only [List.cons.injEq, true_and, and_true]
    exact ⟨by rw [mul_assoc, ← pow_add], rfl⟩
  · rw [vl4, hslots, x8]
    have := (vt_spec h).1
    rw [show H.bv = b9 by rw [VtHonest.bv, hb]; rfl] at this
    exact this

end

/-! ## `verify_tables`, completely -/

set_option maxRecDepth 20000 in
/-- **`verify_tables` is complete at the `Rel` level**, with `kappa_base` and the shared lengths: on a free
reader of a memory defined below `2^14` holding the caller's and the own buffers, on the honest oracle. -/
theorem vt_rel_completeF {H : VtHonest} (h : H.Ok) (hs : VtShape H) (B : VtBases) {rd : Reader}
    (hlow : LowDef 14 rd) (hm : MemLay rd (H.linL B ++ H.ownL B)) :
    ((∀ s ∈ vtPre, VSH (coreProgram.Rel rd) rd (vtσ rd (vtW H B) (H.args B)) s) ∧
      VtLoadsX H B (vtσ rd (vtW H B) (H.args B)) ∧
      (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map
        (fun x ↦ x.2.elim id fun s ↦ LeanVM.Guest.Memory.logG (vtσ rd (vtW H B) (H.args B) s)) = H.sizes ∧
      ((vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map Prod.fst).map (vtσ rd (vtW H B) (H.args B)) =
        (H.ownB B).map (fun b ↦ ofK (addressOfIndex b)) ∧
      vtRets.map (vtσ rd (vtW H B) (H.args B)) = H.retsH B) ∧ VtKbSh H (vtσ rd (vtW H B) (H.args B)) := by
  obtain ⟨hlm, hlmμ, h19, hμ33, hr, hτ31, hτμ, hwl, hll, hfitP, hfitC, hbc⟩ := hs
  have hf : rd.free = true := hlow.free_eq
  have hτ33 : ∀ t < 6, vtHt H.rows t < 33 := fun t ht ↦ by have := hτ31 t ht; omega
  have hnμ : H.n ≤ H.point.length := by
    obtain ⟨t, ht, e⟩ := vt_n_ex (H := H) hr; rw [← e]; exact hτμ t ht
  have hn34 : H.n ≤ 34 := by omega
  have hl : (H.args B).length = 18 := rfl
  have hx4 := h.hx4
  have hbcW := h.hbcW
  -- the caller's buffers
  have mCur : ReadsAt rd (ofK (addressOfIndex B.cur)) H.curW :=
    vt_lin_reads (q := (B.cur, H.curW)) hm (by simp [VtHonest.linL])
  have mZeta : ReadsAt rd (ofK (addressOfIndex B.zeta)) H.point :=
    vt_lin_reads (q := (B.zeta, H.point)) hm (by simp [VtHonest.linL])
  have mDims : ReadsAt rd (ofK (addressOfIndex B.dims)) H.dimsW :=
    vt_lin_reads (q := (B.dims, H.dimsW)) hm (by simp [VtHonest.linL])
  have mRows : ReadsAt rd (ofK (addressOfIndex B.rows)) (H.rows.map eOfNat) :=
    vt_lin_reads (q := (B.rows, H.rows.map eOfNat)) hm (by simp [VtHonest.linL])
  have mSq : ReadsAt rd (ofK (addressOfIndex B.sq)) expTableWordsW :=
    vt_lin_reads (q := (B.sq, expTableWordsW)) hm (by simp [VtHonest.linL])
  have mFpw : ReadsAt rd (ofK (addressOfIndex B.fpw)) H.weights :=
    vt_lin_reads (q := (B.fpw, H.weights)) hm (by simp [VtHonest.linL])
  have mPool : ReadsAt rd (ofK (addressOfIndex B.pool)) H.poolW :=
    vt_lin_reads (q := (B.pool, H.poolW)) hm (by simp [VtHonest.linL])
  have mChi : ReadsAt rd (ofK (addressOfIndex B.chi)) H.chiW :=
    vt_lin_reads (q := (B.chi, H.chiW)) hm (by simp [VtHonest.linL])
  have mIdxc : ReadsAt rd (ofK (addressOfIndex B.idxc)) vtIdxcW :=
    vt_lin_reads (q := (B.idxc, vtIdxcW)) hm (by simp [VtHonest.linL])
  have mLeaves : ReadsAt rd (ofK (addressOfIndex B.leaves)) H.values :=
    vt_lin_reads (q := (B.leaves, H.values)) hm (by simp [VtHonest.linL])
  have mBcp : ReadsAt rd (ofK (addressOfIndex B.bcp)) H.slots :=
    vt_lin_reads (q := (B.bcp, H.slots)) hm (by simp [VtHonest.linL])
  -- the stream
  have mW := mCur
  rw [VtHonest.curW, VtHonest.words, tbReadsAt_append, tbReadsAt_append, tbReadsAt_append,
    tbReadsAt_append] at mW
  obtain ⟨⟨⟨⟨mX4, mBc⟩, mNc⟩, mXR⟩, mSent⟩ := mW
  simp only [List.length_append, hx4, hbcW, h.hxR, List.length_cons, List.length_nil] at mBc mNc mXR mSent
  -- the bytecode share and the oracle
  obtain ⟨bPt, bT1, bT2, bT3, bAcc, bC4, bX8⟩ := vt_bcHyp (B := B) h hf mCur mBcp
  have wPad := fun t (ht : t < 6) ↦ vtW_pad H B ht
  obtain ⟨w704, wgn, wI1, wI2⟩ := vtW_misc H B
  have wF := fun b (hb : b < 3) ↦ vtW_fw H B hb
  have wP := fun i (hi : i < 38) ↦ vtW_push H B hi
  have wC := fun i (hi : i < 32) ↦ vtW_count H B hi
  obtain ⟨wxi, wrm⟩ := vtW_chal H B
  obtain ⟨wcell, widx, wwin⟩ := vtW_grind H B
  have wpow := vtW_pow H B h
  obtain ⟨wtok3, wtok58⟩ := vtW_tok H B
  have hd := fun j (hj : j < 4) ↦ ownW_getD_head H B hj
  have hdm := fun k (hk : k < 2) ↦ ownW_getD_mid H B hk
  obtain ⟨a0, a1, a2, a3, a16, a17⟩ := vtAllocVars_head
  generalize hw : vtW H B = w at *
  have p : ∀ i < 18, (vtσ rd w (H.args B)) (.n i) = (H.args B).getD i 0 := fun i hi ↦ vt_param hl hi
  -- the own buffers
  have own : ∀ {j v : ℕ}, j < 95 → vtAllocVars.getD j 0 = v → ∀ {ws : List E}, (H.ownW B).getD j [] = ws →
      ReadsAt rd (w v) ws := fun hj hv _ he ↦ hw ▸ vt_own_reads' hm hj hv he
  have o0 : ReadsAt rd (w (val% «verify_tables» "group_key")) (vtGKeyW H.lm H.τ) := own (j := 0) (by norm_num) a0 (hd 0 (by norm_num))
  have o1 : ReadsAt rd (w (val% «verify_tables» "group_size")) (vtGSizeW H.lm H.τ) := own (j := 1) (by norm_num) a1 (hd 1 (by norm_num))
  have o2 : ReadsAt rd (w (val% «verify_tables» "group_base")) (vtGBaseW H.lm H.τ) := own (j := 2) (by norm_num) a2 (hd 2 (by norm_num))
  have o3 : ReadsAt rd (w (val% «verify_tables» "group_order")) (vtGOrdW H.lm H.τ) := own (j := 3) (by norm_num) a3 (hd 3 (by norm_num))
  have oZ1 : ReadsAt rd (w (val% «verify_tables» "zeta1")) (H.point.map (1 + ·)) := own (j := 16) (by norm_num) a16 (hdm 0 (by norm_num))
  have oIdx : ReadsAt rd (w (val% «verify_tables» "block_index_mle")) (vtIdxBufW H.point H.lm) :=
    own (j := 17) (by norm_num) a17 (hdm 1 (by norm_num))
  have oSh : ∀ t < 6, ReadsAt rd (w (vtShV t + 11)) (vtShEqW H.point H.τ t) ∧
      ReadsAt rd (w (vtShV t + 15)) (vtShGW H.point H.τ t) := fun t ht ↦
    ⟨own (j := 4 + 2 * t) (by omega) (vtAllocVars_Sh t ht).1 (ownW_getD_sh H B ht).1,
      own (j := 5 + 2 * t) (by omega) (vtAllocVars_Sh t ht).2 (ownW_getD_sh H B ht).2⟩
  have oF : ∀ b < 3, ReadsAt rd (w (vtFwW b + 6)) (offBits (H.offP.getD b 0)) := fun b hb ↦
    own (j := 18 + b) (by omega) (vtAllocVars_F b hb) (ownW_getD_F H B hb)
  have oP : ∀ i < 38, ReadsAt rd (w (vtPushSel.getD i default).2.2.1)
      (offDigits (H.offP.getD (3 + i) 0) (H.τ (vtPushSel.getD i default).2.2.2.1)) := fun i hi ↦
    own (j := 21 + i) (by omega) (vtAllocVars_P i hi) (ownW_getD_P H B hi)
  have oC : ∀ i < 32, ReadsAt rd (w (vtCountSel.getD i default).2.2.1)
      (offDigits (H.offC.getD i 0) (H.τ (vtCountSel.getD i default).2.2.2.1)) := fun i hi ↦
    own (j := 59 + i) (by omega) (vtAllocVars_C i hi) (ownW_getD_C H B hi)
  obtain ⟨z91, z92, z93, z94⟩ := vtAllocVars_Z
  have oR : ReadsAt rd (w (val% «verify_tables» "zc_rounds")) (zcRoundsW (fun _ ↦ 0) H.Sz H.target (vtCurZ B) H.xsR H.n) := by
    have := own (j := 91) (by norm_num) z91 (ownW_getD_Z H B (k := 0) (by norm_num))
    simp only [List.getD_cons_zero] at this
    exact tbReads_unpad this (by rw [zcRoundsW_len]; omega)
  have oCp : ReadsAt rd (w (val% «verify_tables» "zc_cprod")) (zcCprodW H.Sz H.target H.xsR H.n) := by
    have := own (j := 92) (by norm_num) z92 (ownW_getD_Z H B (k := 1) (by norm_num))
    simp only [List.getD_cons_zero, List.getD_cons_succ] at this
    exact tbReads_unpad this (by simp [zcCprodW]; omega)
  have oRk : ReadsAt rd (w (val% «verify_tables» "zc_rk")) (zcRkW H.Sz H.target H.xsR H.n) := by
    have := own (j := 93) (by norm_num) z93 (ownW_getD_Z H B (k := 2) (by norm_num))
    simp only [List.getD_cons_zero, List.getD_cons_succ] at this
    exact tbReads_unpad this (by simp [zcRkW]; omega)
  have oPe : ReadsAt rd (w (val% «verify_tables» "zc_peq"))
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))) := by
    have := own (j := 94) (by norm_num) z94 (ownW_getD_Z H B (k := 3) (by norm_num))
    simp only [List.getD_cons_zero, List.getD_cons_succ] at this
    exact tbReads_unpad this (by simp; omega)
  have hrows : ∀ t < 6, LoadHolds rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "table_rows"))) t (eOfNat (vtRw H.rows t)) := by
    intro t ht
    rw [p 7 (by norm_num)]
    have := tb_load_of mRows (k := t) (by simp [hr]; omega)
    rwa [List.getD_eq_getElem _ _ (by simp [hr]; omega), List.getElem_map,
      ← List.getD_eq_getElem _ 0 (by omega)] at this
  have hrun : ∀ t < 6, RunTables rd (w (vtShV t + 11)) (w (vtShV t + 15))
      (H.point.length - H.τ t) (H.point.drop (H.τ t)) ((H.point.map (1 + ·)).drop (H.τ t))
      ((gSquaresList.drop (H.τ t)).take (H.point.length - H.τ t)) :=
    fun t ht ↦ vt_runTables hμ33 (oSh t ht).1 (oSh t ht).2
  have hpad : ∀ t < 6, RunPads rd (w (vtShV t + 11)) (w (vtShV t + 15))
      (H.point.length - H.τ t) (H.point.drop (H.τ t)) :=
    fun t ht ↦ vt_runPads hμ33 (oSh t ht).1 (oSh t ht).2
  -- statements `0 ..< block_index_mle`
  obtain ⟨sV, skb, sGrp, sP, sC, sPad, sSh, s699, sSz, sSp⟩ :=
    vtS_complete (rd := rd) (w := w) (args := H.args B) hl hlow.low hlm H.point hμ33 H.τ (vtRw H.rows)
      (fun t ht ↦ vtHt_eq hr ht) hτ31 hτμ (by rw [p 4 (by norm_num)]; exact mZeta)
      (p 5 (by norm_num)) (by rw [p 6 (by norm_num)]; exact mDims) hrows
      (by rw [p 8 (by norm_num)]; exact vt_expTablesAt mSq) o0 o1 o2 o3 oZ1 hrun hpad wPad w704
  rw [vt_sizesP_eq] at sP
  rw [vt_sizesC_eq] at sC
  have hkbt : ∀ t < 6, (vtσ rd w (H.args B)) (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ H.τ t := by
    intro t ht
    have := skb (2 + t) (by omega)
    rw [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by omega] at this
    rw [this, show 2 + t = t + 1 + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
    rw [vtTauList_getD ht]
  -- statements `block_index_mle ..< g_zc_n`
  have hpool4 : ∀ i < 4, LoadHolds rd ((H.args B).getD 11 0) i (H.xs4.getD i 0) := by
    intro i hi
    have := tb_load_of mPool (k := i) (by simp [VtHonest.poolW, VtHonest.pcW, hx4]; omega)
    rwa [VtHonest.poolW, List.append_assoc, List.getD_append _ _ _ _ (by omega)] at this
  have HB : VtBHyp rd w (H.args B) ⟨H.point, H.lm, H.rows, H.weights, H.xs4, H.bcW, H.values, H.bc⟩ :=
    { hl := hl, hlow := hlow.low, hml := hμ33, hlmμ := hlmμ, h19 := h19, hr := hr, hτμ := hτμ,
      hmu := rfl, hz := mZeta, hwl := hwl, hW := mFpw, hxl := hx4, hbl := hbcW,
      hcur := tbReadsAt_append.mpr ⟨mX4, by rw [hx4]; exact mBc⟩,
      hpool := hpool4, hll := hll, hleaves := mLeaves, hidxc := mIdxc, hpt := bPt,
      ekb := skb, eoP := sP, eoC := sC, eSh := sSh, e699 := s699, eSp := sSp, hpw := sPad,
      hz1 := oZ1, hrun := hrun, hidxB := oIdx, hfitP := hfitP, hfitC := hfitC, hbitsF := oF,
      hdigP := oP, hdigC := oC, hwF := wF, hwP := wP, hwC := wC, hwI := ⟨wI1, wI2⟩,
      hT1 := bT1, hT2 := bT2, hT3 := bT3, hacc := bAcc, hc4 := bC4, hf := hf, hbc := hbc }
  obtain ⟨bV, bLd, bXs, b5, -, bT0, bT1', bT2', -, -, -, -, -, -, bP, bC⟩ := vtB_complete HB
  have h4 : (vtσ rd w (H.args B)) (.n (val% «verify_tables» "cursor@4")) = ofK (addressOfIndex B.cur) * gen ^ 13 := bC4
  have hXs := bXs
  rw [list4_eq hx4] at hXs
  simp only [List.cons.injEq, and_true] at hXs
  obtain ⟨ex1, ex2, ex3, ex4⟩ := hXs
  have hzt : zTarget (vtσ rd w (H.args B)) (w (val% «verify_tables» "nxt[0]@3")) = H.target := by
    unfold zTarget
    refine vt_target_eq H _ _ _ _ ?_ ?_ ?_ wxi
    · rw [bT0]; simp only [VtHonest.busH, vtBus, List.getD_cons_zero, take2_eq hx4]; rfl
    · rw [bT1']; simp only [VtHonest.busH, vtBus, List.getD_cons_succ, List.getD_cons_zero, take2_eq hx4]; rfl
    · rw [bT2']; simp only [VtHonest.busH, vtBus, List.getD_cons_succ, List.getD_cons_zero, take2_eq hx4]; rfl
  -- statements `g_zc_n ..< x@9`
  have hnc : LoadHolds rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "cursor@4"))) 1 H.nc := by
    rw [h4, loadHolds_mul_gen_pow]
    have := mNc 0 (by simp)
    rwa [loadHolds_mul_gen_pow] at this
  have hxs : ReadsAt rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "cursor@4")) * gen ^ 2) H.xsR := by
    rw [h4, mul_assoc, ← pow_add]; exact mXR
  obtain ⟨zV, zOut⟩ := vtZ_complete (rd := rd) hf (w := w) hl (m := H.point.length) (n := H.n)
    (τ := H.τ) (fun t ht ↦ vt_n_ge hr ht) (vt_n_ex hr) hnμ (by omega) (p 5 (by norm_num)) hkbt
    (fun i hi ↦ hlow.low i (by norm_num; omega)) wgn hnc (gcRc_of_lowDef (by norm_num) hlow)
    (by rw [p 15 (by norm_num)]; exact (vt_expTablesAt mSq).2.2.2) (by rw [wcell]; exact wwin) wpow (S0 := H.Sz)
    (tr := fun _ ↦ 0) wtok3.symm h.hxR hxs
    (by rw [hzt, h4]; exact oR) (by rw [hzt]; exact oCp) (by rw [hzt]; exact oRk)
    (by rw [hzt, p 12 (by norm_num)]; exact mChi)
    (zs1 := H.point.map (1 + ·)) (by rw [s699]; exact oZ1) (by simpa using hnμ) (by rw [hzt]; exact oPe)
  obtain ⟨zgn, zxi, -, -, -, zCp, -, zPe, -, zc5, zcl⟩ := zOut
  rw [hzt] at zcl
  -- statements `x@9 ..< nxt[0]@58`
  have hsentL : H.sentW.length = vtNEv :=
    vt_sent_length (vt_rowsT_fst hr) (vt_evsT_shape h hr).1 (vt_evsT_shape h hr).2
  have hevC : ReadsAt rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "cursor@5"))) H.sentW := by
    rw [zc5, h4, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
      show 13 + (2 + 3 * H.n) = 4 + 10 + (0 + 1) + 3 * H.n by omega]; exact mSent
  have hevs : vtEvs (vtσ rd w (H.args B)) = H.sentW := by
    apply List.ext_getElem (by rw [vtEvs_length, hsentL])
    intro k h1 _
    have hk : k < vtNEv := by simpa [vtEvs] using h1
    rw [← List.getD_eq_getElem _ 0 h1, vtEvs_getD _ hk, (vtF_evRead (w := w) hl hevC (by omega) hk).2,
      List.getD_eq_getElem _ _ (by omega)]
  have hidxσ : (vtσ rd w (H.args B)) (.n (val% «verify_tables» "col_evals[105]")) = indexMle (H.pts.reverse.take (vtHt H.rows 5)) := by
    have hm5 : Stmt.dispatch (.n (vtTauV 5)) vtImNames [.n (val% «verify_tables» "chi")] [.n (val% «verify_tables» "col_evals[105]")] ∈ vtPre :=
      vtF_mem (List.mem_of_mem_filter (by
        rw [stmtsEqb_sound vtF_cover]
        exact List.mem_flatMap.mpr ⟨(4, 5), by decide +kernel, by simp [vtFTagT]⟩))
    have g := vt_goodS (rd := rd) (w := w) hl hm5
    simp only [GoodS, fixNe] at g
    exact (g _ (by simp)).trans widx
  have hevsT := vt_evsT_eq h hr hevs hidxσ
  obtain ⟨eL0, eL1, eL2⟩ := vt_leaves_good (rd := rd) (w := w) hl hll mLeaves
  have z1 : ReadsAt rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "zeta1"))) (H.point.map (1 + ·)) := by rw [s699]; exact oZ1
  have hpts : H.pts.length = H.n := by simp [VtHonest.pts]
  obtain ⟨fV, -, -, -⟩ := vtF_complete (rd := rd) (w := w) hf hl H.bc hbc hr hkbt bP bC
    (vt_pull_good hl) z1 (vt_xi_good hl) hwl (by rw [p 9 (by norm_num)]; exact mFpw)
    zgn (fun t ht ↦ vt_n_ge hr ht) hnμ hpts
    (by
      intro j hj
      rw [zCp]
      have := tb_load_of oCp (k := j) (by simp [zcCprodW]; omega)
      rw [zcCprodW, List.getD_eq_getElem _ _ (by simp; omega)] at this
      simpa [VtHonest.pts, ← List.map_take, List.take_range, min_eq_left hj] using this)
    (by
      refine ⟨H.chiW, (H.point.map (1 + ·)).take H.n, by simp [VtHonest.chiW, zcChis, zcRkW],
        by simp; omega, by rw [p 12 (by norm_num)]; exact mChi, tbReadsAt_take z1 _, fun j hj ↦ ?_⟩
      rw [zPe]
      have := tb_load_of oPe (k := j) (by simp; omega)
      simpa [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hj] using this)
    (by
      intro i hi
      rw [p 12 (by norm_num)]
      show LoadHolds rd (ofK (addressOfIndex B.chi)) _ _
      have := tb_load_of mChi (k := H.n - 1 - i) (by simp [VtHonest.chiW, zcChis, zcRkW]; omega)
      simpa [VtHonest.chiW, zcChis, zcRkW, VtHonest.pts, List.getD_eq_getElem?_getD, List.getElem?_reverse,
        hi, show H.n - 1 - (H.n - 1 - i) = i by omega, show H.n - 1 - i < H.n by omega] using this)
    (by have := hτ31 5 (by norm_num); omega) widx hsentL hevC
    (by
      rw [zxi, wxi, hevsT, zcl, p 10 (by norm_num), ex1, ex2, ex3, ex4, b5, eL0, eL1, eL2, ← take2_eq hx4]
      have hf' := (vt_spec h).2.2.1
      unfold VtHonest.terms VtHonest.nC at hf'
      rw [vt_nConstraints] at hf'
      exact hf')
  -- statements `nxt[0]@58 ..< ret`
  have hnce : nColEvals = 219 := by decide
  have hpc : ∀ i < 2, LoadHolds rd (ofK (addressOfIndex B.pool)) (223 + i) (H.pcW.getD i 0) := by
    intro i hi
    have := tb_load_of mPool (k := 223 + i)
      (by simp [VtHonest.poolW, VtHonest.pcW, hx4, hnce]; omega)
    rw [VtHonest.poolW, List.getD_append_right _ _ _ _ (by simp [hx4, hnce])] at this
    simp only [List.length_append, hx4, List.length_replicate] at this
    rwa [show 223 + i - (4 + nColEvals) = i by rw [hnce]; omega] at this
  obtain ⟨tV, tOut⟩ := vtZt_complete (rd := rd) hf (w := w) hl
    (by rw [p 11 (by norm_num), p 2 (by norm_num), p 3 (by norm_num), wrm]; exact hpc 0 (by norm_num))
    (by rw [p 11 (by norm_num), p 2 (by norm_num), p 3 (by norm_num), wrm]; exact hpc 1 (by norm_num))
  obtain ⟨-, t0, t1, t2, t3, t4, t5⟩ := tOut
  have LX : VtLoadsX H B (vtσ rd w (H.args B)) := by
    have mem : ∀ q ∈ H.linL B ++ (H.ownL B).eraseIdx 91, (ofK (addressOfIndex q.1), q.2.length) ∈ H.bufsX B :=
      fun q hq ↦ List.mem_map.mpr ⟨q, hq, rfl⟩
    have lin : ∀ q ∈ H.linL B, (ofK (addressOfIndex q.1), q.2.length) ∈ H.bufsX B :=
      fun q hq ↦ mem q (List.mem_append_left _ hq)
    have ownb : ∀ j < 95, j ≠ 91 → ∀ v, vtAllocVars.getD j 0 = v → ∀ ws, (H.ownW B).getD j [] = ws →
        (w v, ws.length) ∈ H.bufsX B := by
      intro j hj h91 v e ws e'
      rw [← e, ← e', ← hw, vtW_alloc H B hj]
      exact mem _ (List.mem_append_right _ (vt_own_memX hj h91))
    have conv : ∀ {blk : List Stmt}, LoadsInBuf (vtσ rd w (H.args B)) (H.bufsX B) blk →
        ∀ s ∈ blk, ∀ d p' off, s = .atom (.load d p' off) → InBuf (vtσ rd w (H.args B)) (H.bufsX B) p' off ∨
          ((p' = .n (val% «verify_tables» "zc_rounds") ∨ p' = .n (val% «verify_tables» "zc_last")) ∧
            off ≤ 2) :=
      fun h s hs d p' off e ↦ Or.inl (h d p' off (e ▸ hs))
    have lCu : H.curW.length = 15 + 3 * H.n + vtNEv := by
      simp only [VtHonest.curW, VtHonest.words, List.length_append, hx4, hbcW, h.hxR, hsentL,
        List.length_cons, List.length_nil]
    have mD := lin (B.dims, H.dimsW) (by simp [VtHonest.linL])
    have mR := lin (B.rows, H.rows.map eOfNat) (by simp [VtHonest.linL])
    have mS := lin (B.sq, expTableWordsW) (by simp [VtHonest.linL])
    have mF := lin (B.fpw, H.weights) (by simp [VtHonest.linL])
    have mP := lin (B.pool, H.poolW) (by simp [VtHonest.linL])
    have mCu := lin (B.cur, H.curW) (by simp [VtHonest.linL])
    have mL := lin (B.leaves, H.values) (by simp [VtHonest.linL])
    have mB := lin (B.bcp, H.slots) (by simp [VtHonest.linL])
    have lP : H.poolW.length = 225 := by simp [VtHonest.poolW, VtHonest.pcW, hx4, hnce]
    have lS : expTableWordsW.length = winTabAt + 2 ^ winTabBits := length_expTableWordsW
    simp only [lP, lS, lCu, hwl, hll] at mP mS mCu mF mL
    have lD : H.dimsW.length = 7 := by simp [VtHonest.dimsW, vtTauList]
    have lR : (H.rows.map eOfNat).length = 6 := by simp [hr]
    have lB : H.slots.length = 4 := by simp [VtHonest.slots, bcSlots, busBits]
    rw [lD] at mD; rw [lR] at mR; rw [lB] at mB
    have gb : ∀ i < 4,
        ((vtσ rd w (H.args B)) (.n ((val% «verify_tables» "group_key") + i)), 24) ∈ H.bufsX B := by
      intro i hi
      have e : vtAllocVars.getD i 0 = val% «verify_tables» "group_key" + i := by interval_cases i <;> rfl
      have hlen : ((H.ownW B).getD i []).length = 24 := by
        rw [hd i hi]; interval_cases i <;> simp [vtGKeyW, vtGSizeW, vtGBaseW, vtGOrdW]
      rw [sGrp i hi, ← hlen]; exact ownb i (by omega) (by omega) _ e _ rfl
    have hdimsS : ReadsAt rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "dims_g"))) (gen ^ H.lm :: (vtTauList H.τ).map (gen ^ ·)) := by
      rw [p 6 (by norm_num)]; exact mDims
    have hordS : ReadsAt rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "group_order"))) (vtGOrdW H.lm H.τ) := by
      have e := sGrp 3 (by norm_num)
      rw [show val% «verify_tables» "group_key" + 3 = val% «verify_tables» "group_order" from rfl] at e
      rw [e]; exact o3
    have LS0 : LoadsInBuf (vtσ rd w (H.args B))
        (vtBufsSIdx.map fun q ↦ ((vtσ rd w (H.args B)) (.n q.1), q.2)) ((vtPre.drop 0).take (pos% «verify_tables» "block_index_mle")) :=
      vtS_loads sV (fun q hq ↦ List.mem_map_of_mem hq) hlm hτ33 hdimsS hordS
    have LS : LoadsInBuf (vtσ rd w (H.args B)) (H.bufsX B)
        ((vtPre.drop 0).take (pos% «verify_tables» "block_index_mle")) := by
      refine loadsInBuf_mono (fun q hq ↦ ?_) LS0
      simp only [vtBufsSIdx, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, mD, by simp only [p 6 (by norm_num)]; rfl, le_rfl⟩
      · exact ⟨_, mR, by simp only [p 7 (by norm_num)]; rfl, le_rfl⟩
      · exact ⟨_, mS, by simp only [p 8 (by norm_num)]; rfl, by simp only; decide⟩
      · exact ⟨_, gb 0 (by norm_num), rfl, le_rfl⟩
      · exact ⟨_, gb 1 (by norm_num), rfl, le_rfl⟩
      · exact ⟨_, gb 2 (by norm_num), rfl, le_rfl⟩
      · exact ⟨_, gb 3 (by norm_num), rfl, le_rfl⟩
    have LB : LoadsInBuf (vtσ rd w (H.args B)) (H.bufsX B)
        ((vtPre.drop (pos% «verify_tables» "block_index_mle")).take
          (span% «verify_tables» "block_index_mle" "g_zc_n")) := by
      refine loadsInBuf_mono (fun q hq ↦ ?_) bLd
      simp only [vtBufsB, vtBufsBIdx, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, mCu, by simp only [p 1 (by norm_num)]; rfl, by simp only; omega⟩
      · exact ⟨_, mF, by simp only [p 9 (by norm_num)]; rfl, le_rfl⟩
      · exact ⟨_, mP, by simp only [p 11 (by norm_num)]; rfl, by simp only; omega⟩
      · refine ⟨_, ownb 17 (by norm_num) (by norm_num) _ a17 _ (hdm 1 (by norm_num)), ?_, by simp [vtIdxBufW]⟩
        simp only [vt_alloc_var hl (v := val% «verify_tables» "block_index_mle") (by unfold vtAllocVars; simp)]
      · exact ⟨_, mL, by simp only [p 14 (by norm_num)]; rfl, le_rfl⟩
      · exact ⟨_, mB, by simp only [p 16 (by norm_num)]; rfl, le_rfl⟩
    have mR92 : (w (val% «verify_tables» "zc_cprod"), 35) ∈ H.bufsX B := by
      have := ownb 92 (by norm_num) (by norm_num) _ z92 _ (ownW_getD_Z H B (k := 1) (by norm_num))
      have e : min 35 (H.n + 1) + (34 - H.n) = 35 := by omega
      simpa [zcCprodW, List.length_take, e] using this
    have mR94 : (w (val% «verify_tables» "zc_peq"), 35) ∈ H.bufsX B := by
      have := ownb 94 (by norm_num) (by norm_num) _ z94 _ (ownW_getD_Z H B (k := 3) (by norm_num))
      have e : min 35 (H.n + 1) + (34 - H.n) = 35 := by omega
      simpa [List.length_take, e] using this
    obtain ⟨vR, vL, LZ⟩ := vtZ_inBufX (rd := rd) hl wgn (bufs := H.bufsX B) mR92
      ⟨_, mCu, 13, by rw [h4], by omega⟩
      ⟨_, mS, winTabAt, by rw [p 15 (by norm_num)]; rfl, by simp only; decide⟩
      (gcRc_of_lowDef (by norm_num) hlow) (by rw [p 15 (by norm_num)]; exact (vt_expTablesAt mSq).2.2.2) (by rw [wcell]; exact wwin)
    have LF := vtF_loadsInBuf (rd := rd) (w := w) hl (bufs := H.bufsX B)
      ⟨_, mF, 0, by rw [p 9 (by norm_num), pow_zero, mul_one]; rfl, by omega⟩
      ⟨_, mCu, 15 + 3 * H.n, by
        rw [zc5, h4, mul_assoc, mul_assoc, ← pow_add, ← pow_add, show 13 + (2 + 3 * H.n) = 15 + 3 * H.n by omega],
        by omega⟩
      hkbt zgn (fun t ht ↦ vt_n_ge hr ht)
      ⟨_, mR92, 0, by rw [zCp]; simp, by omega⟩ ⟨_, mR94, 0, by rw [zPe]; simp, by omega⟩
    have LT := vtZt_inBuf (rd := rd) (w := w) (args := H.args B) (bufs := H.bufsX B)
      (by rw [p 11 (by norm_num)]; exact mP)
    refine ⟨by rw [hw]; exact vR, by rw [hw]; exact vL, fun d p' off hs ↦ ?_⟩
    exact forall_vtPre (P := fun s ↦ ∀ d p' off, s = .atom (.load d p' off) →
      InBuf (vtσ rd w (H.args B)) (H.bufsX B) p' off ∨
        ((p' = .n (val% «verify_tables» "zc_rounds") ∨ p' = .n (val% «verify_tables» "zc_last")) ∧ off ≤ 2))
      (conv LS) (conv LB) LZ (conv LF) (conv LT) _ hs d p' off rfl
  refine ⟨⟨forall_vtPre sV bV zV fV tV, LX, ?_, ?_, ?_⟩, skb, sSh⟩
  · -- the sizes
    have hm1 : (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map
        (fun x ↦ x.2.elim id fun s ↦ LeanVM.Guest.Memory.logG ((vtσ rd w (H.args B)) s)) =
        ((vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map (fun x ↦ x.2)).map
          (fun y ↦ y.elim id fun s ↦ LeanVM.Guest.Memory.logG ((vtσ rd w (H.args B)) s)) := by
      rw [List.map_map]; rfl
    rw [hm1, vt_allocSz]
    obtain ⟨c1', c2', c3'⟩ := vt_bits_consts
    have hb : ∀ (v n : ℕ), stmtsEqb [.atom (.const (.n v) (word 17179869184 0))]
        ((vtPre.drop n).take 1) = true → LeanVM.Guest.Memory.logG ((vtσ rd w (H.args B)) (.n v)) = 34 := by
      intro v n hc
      have g := (vt_goodL (rd := rd) (w := w) hl _ _ hc).1
      simp only [GoodS, fixNe, Good] at g
      rw [g, word_g34, logG_gen_pow (by norm_num)]
    have hsh : ((List.range 6).flatMap fun t ↦ [(Sum.inr (V.n (vtShV t + 10)) : ℕ ⊕ V),
        Sum.inr (V.n (vtShV t + 14))]).map (fun y ↦ y.elim id fun s ↦
          LeanVM.Guest.Memory.logG ((vtσ rd w (H.args B)) s)) = H.shSizes := by
      rw [List.map_flatMap, VtHonest.shSizes]
      refine List.flatMap_congr fun t ht ↦ ?_
      have ht6 := List.mem_range.mp ht
      obtain ⟨e1, e2⟩ := sSz t ht6
      have h1 := hτμ t ht6
      simp only [List.map_cons, List.map_nil, Sum.elim_inr]
      rw [e1, e2, logG_gen_pow (by omega), logG_gen_pow (by omega)]
      rfl
    simp only [List.map_append, hsh, List.map_cons, List.map_nil, List.map_replicate, Sum.elim_inl,
      Sum.elim_inr, id]
    rw [hb _ _ c1', hb _ _ c2', hb _ _ c3', p 5 (by norm_num)]
    simp only [VtHonest.args, List.getD_cons_succ, List.getD_cons_zero]
    rw [logG_gen_pow (e := H.μ) (by unfold VtHonest.μ; omega)]
    rfl
  · -- the allocations' pointers
    rw [show (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map Prod.fst =
      vtAllocVars.map V.n from vt_allocs]
    apply List.ext_getElem (by simp [vtAllocVars_length, ownB_length])
    intro j h1 h2
    have hj : j < 95 := by simpa [vtAllocVars_length] using h1
    simp only [List.getElem_map]
    rw [vt_alloc_var hl (List.getElem_mem _), ← List.getD_eq_getElem _ 0 (by
      simpa [vtAllocVars_length] using h1), ← hw, vtW_alloc H B hj, List.getD_eq_getElem _ _ (by
      rw [ownB_length]; exact hj)]
  · -- the returns
    rw [VtHonest.retsH]
    simp only [vtRets, List.map_cons, List.map_nil]
    rw [t0, wtok58, t1, zc5, h4, t2, zgn, t3, bX8, t4, wrm, t5, zc5, h4]
    rfl


/-- **`verify_tables`' loads read its buffers**: those but the records', or the records' first words. -/
theorem vt_loadsInBuf {H : VtHonest} {B : VtBases} {σ : Val} (hX : VtLoadsX H B σ) (hn : H.n ≤ 34) :
    LoadsInBuf σ (H.bufs B) vtPre := by
  obtain ⟨vR, vL, hX⟩ := hX
  have mR91 : (vtW H B (val% «verify_tables» "zc_rounds"), 105) ∈ H.bufs B := by
    obtain ⟨z91, -, -, -⟩ := vtAllocVars_Z
    have e1 : vtW H B (val% «verify_tables» "zc_rounds") = ofK (addressOfIndex ((H.ownB B).getD 91 0)) := by
      rw [← z91]; exact vtW_alloc H B (by norm_num)
    have e2 : ((H.ownW B).getD 91 []).length = 105 := by
      rw [ownW_getD_Z H B (k := 0) (by norm_num)]
      have e : min 105 (3 * (H.n + 1)) + (105 - 3 * (H.n + 1)) = 105 := by omega
      simpa [zcRoundsW_len, List.length_take] using e
    have hm := List.mem_map_of_mem (f := fun q : ℕ × List E ↦ (ofK (addressOfIndex q.1), q.2.length))
      (List.mem_append_right (H.linL B) (vt_own_mem (H := H) (B := B) (j := 91) (by norm_num)))
    rw [e1, ← e2]
    exact hm
  intro d p off hs
  rcases hX d p off hs with ⟨q, hq, j, hj, hjq⟩ | ⟨hp, hoff⟩
  · refine ⟨q, ?_, j, hj, hjq⟩
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    refine List.mem_map.mpr ⟨q', ?_, rfl⟩
    rcases List.mem_append.mp hq' with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_eraseIdx h)
  · rcases hp with rfl | rfl
    · exact ⟨_, mR91, 0, by rw [vR]; simp, by omega⟩
    · exact ⟨_, mR91, 3 * H.n, by rw [vL], by omega⟩
end

end LeanVM.Guest.B1.Tables
