/-
  LeanVM.Guest.B1.Tables.Vt.SpecTotals

  The specification's bus result on the layout of the announced sizes: each side's total (the
  tree value, the framework blocks, the unused leaves, the padding rows) and each table's form
  on each side, in terms of the selectors and the guest's sums.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.SpecBus
public import LeanVM.Protocol.EndToEnd.Complete.BusTables
public import LeanVM.Guest.B1.Tables.Vt.SpecLayout
public import LeanVM.Guest.B1.Tables.Vt.FormsVal
public import LeanVM.Guest.B1.Tables.Vt.FormsTie5
import LeanVM.Guest.LitRef
import LeanVM.Facts.LanesOf

/-!
# The forms

`accumulateSide` adds each block's form, scaled by its selector, to its owner's form of the side
(`accFold_spec`): evaluated at a table's row, the owner's form is the sum over its blocks of the
selector times `blockVal`. `vt_tie_sum` (and `vt_count_sum`): over the side's
blocks with the guest's selectors, the blocks of table `t` sum to `vtSideVal` of the table's baked
terms, by the kernel-checked tie of the flushes and the baked terms (`vtTie00` to
`vtTie15`, `Vt/FormsTie*.lean`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Core LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (canon refSideC FormC)

@[expose] public section

theorem vtTie03 : vtTieCheck (refSideC 3 .push) vtBTerms03 = true := by decide +kernel

theorem vtTie13 : vtTieCheck (refSideC 3 .pull) vtBTerms13 = true := by decide +kernel

theorem vtTie04 : vtTieCheck (refSideC 4 .push) vtBTerms04 = true := by decide +kernel

theorem vtTie14 : vtTieCheck (refSideC 4 .pull) vtBTerms14 = true := by decide +kernel

theorem vtTie02 : vtTieCheck (refSideC 2 .push) vtBTerms02 = true := by decide +kernel

theorem vtTie12 : vtTieCheck (refSideC 2 .pull) vtBTerms12 = true := by decide +kernel

theorem vtTie01 : vtTieCheck (refSideC 1 .push) vtBTerms01 = true := by decide +kernel

theorem vtTie11 : vtTieCheck (refSideC 1 .pull) vtBTerms11 = true := by decide +kernel

end
end LeanVM.Guest.B1.Tables

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (refSide refSide_eq refSideC FormC canon termsEval blockVal
  evaluate_eq_sum)

@[expose] public section

/-- The baked terms of side `sd`, table `t`. -/
def vtBT (sd t : ℕ) : List (List (List (List ℕ × ℕ))) :=
  ([[vtBTerms00, vtBTerms01, vtBTerms02, vtBTerms03, vtBTerms04, vtBTerms05],
    [vtBTerms10, vtBTerms11, vtBTerms12, vtBTerms13, vtBTerms14, vtBTerms15],
    [vtBTerms20, vtBTerms21, vtBTerms22, vtBTerms23, vtBTerms24, vtBTerms25]].getD sd
    []).getD t []

theorem vt_tie_push : ∀ t : Fin 6, vtTieCheck (refSideC t .push) (vtBT 0 t) = true
  | 0 => vtTie00 | 1 => vtTie01 | 2 => vtTie02 | 3 => vtTie03 | 4 => vtTie04 | 5 => vtTie05

theorem vt_tie_pull : ∀ t : Fin 6, vtTieCheck (refSideC t .pull) (vtBT 1 t) = true
  | 0 => vtTie10 | 1 => vtTie11 | 2 => vtTie12 | 3 => vtTie13 | 4 => vtTie14 | 5 => vtTie15

theorem vt_bt_count : ∀ t : Fin 6, vtBT 2 t = (vtCountCols.getD t []).map fun l ↦ [[([l], 1)]] := by
  decide

/-- A tie of lists, one entry at a time. -/
theorem vtTieCheck_cons (s : List FormC) (ss : List (List FormC)) (b : List (List (List ℕ × ℕ)))
    (bs : List (List (List (List ℕ × ℕ)))) (h : vtTieCheck (s :: ss) (b :: bs) = true) :
    (s.length = b.length ∧ ∀ q ∈ List.zip s b, canon q.1.termsK = canon (vtTermsK q.2)) ∧
      vtTieCheck ss bs = true := by
  simp only [vtTieCheck, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
    decide_eq_true_eq, Nat.add_right_cancel_iff, List.all_eq_true] at h ⊢
  exact ⟨⟨h.2.1.1, h.2.1.2⟩, h.1, h.2.2⟩

theorem vtTieCheck_length {spec : List (List FormC)} {baked : List (List (List (List ℕ × ℕ)))}
    (h : vtTieCheck spec baked = true) : spec.length = baked.length := by
  simp only [vtTieCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- A coordinate tied to its baked terms evaluates to their value. -/
theorem vt_coord_evaluate (f : FormC) (c : List (List ℕ × ℕ))
    (h : canon f.termsK = canon (vtTermsK c)) (col : ℕ → E) :
    f.toForm.evaluate col = vtCoordVal col c := by
  rw [toForm_evaluate, ← termsEval_liftT_canon, h, termsEval_liftT_canon]
  rfl

theorem vt_coords_sum (W : List E) (col : ℕ → E) :
    ∀ (s : List FormC) (b : List (List (List ℕ × ℕ))), s.length = b.length →
      (∀ q ∈ List.zip s b, canon q.1.termsK = canon (vtTermsK q.2)) → ∀ n,
      (((s.map FormC.toForm).zipIdx n).map fun cs ↦ W.getD cs.2 0 * cs.1.evaluate col).sum =
        ((b.zipIdx n).map fun cs ↦ W.getD cs.2 0 * vtCoordVal col cs.1).sum
  | [], [], _, _, _ => rfl
  | f :: s, c :: b, hl, hq, n => by
    simp only [List.map_cons, List.zipIdx_cons, List.sum_cons]
    rw [vt_coord_evaluate f c (hq (f, c) (by simp)) col,
      vt_coords_sum W col s b (by simpa using hl) (fun q hq' ↦ hq q (by simp [hq'])) (n + 1)]
  | [], _ :: _, hl, _, _ => absurd hl (by simp)
  | _ :: _, [], hl, _, _ => absurd hl (by simp)

/-- **A side's blocks of one table**, tied to the baked terms, with their selectors. -/
theorem vt_tie_sum (h n o : ℕ) (β : E) (W : List E) (col : ℕ → E) :
    ∀ (sels : List E) (spec : List (List FormC)) (baked : List (List (List (List ℕ × ℕ)))),
      vtTieCheck spec baked = true →
      ((sels.zip (spec.map fun s ↦ (⟨h, n, s.map FormC.toForm, o⟩ : BusBlock))).map
          fun x ↦ x.1 * blockVal β W x.2 col).sum =
        vtSideVal sels β (W.getD · 0) col (baked.take sels.length)
  | [], _, _, _ => by simp [vtSideVal]
  | _ :: _, [], baked, ht => by
    have := vtTieCheck_length ht
    simp only [List.length_nil] at this
    obtain rfl : baked = [] := List.length_eq_zero_iff.mp this.symm
    simp [vtSideVal]
  | x :: sels, s :: spec, [], ht => absurd (vtTieCheck_length ht) (by simp)
  | x :: sels, s :: spec, b :: baked, ht => by
    obtain ⟨⟨hl, hq⟩, ht'⟩ := vtTieCheck_cons s spec b baked ht
    have ih := vt_tie_sum h n o β W col sels spec baked ht'
    simp only [vtSideVal, List.map_cons, List.zip_cons_cons, List.sum_cons, List.length_cons,
      List.take_succ_cons, List.zipWith_cons_cons] at ih ⊢
    rw [ih, blockVal, vtBlockVal]
    exact congrArg (fun v ↦ x * (β + v) + _) (vt_coords_sum W col s b hl hq 0)

/-- The count side's blocks of one table, with their selectors. -/
theorem vt_count_sum (h n o : ℕ) (col : ℕ → E) :
    ∀ (sels : List E) (cols : List ℕ), sels.length = cols.length →
      ((sels.zip (cols.map fun l ↦ (⟨h, n, [Form.col l], o⟩ : BusBlock))).map
          fun x ↦ x.1 * blockVal 0 [1] x.2 col).sum =
        vtSideVal sels 0 (fun _ ↦ 1) col (cols.map fun l ↦ [[([l], 1)]])
  | [], [], _ => by simp [vtSideVal]
  | x :: sels, l :: cols, hl => by
    have ih := vt_count_sum h n o col sels cols (by simpa using hl)
    simp only [vtSideVal, List.map_cons, List.zip_cons_cons, List.sum_cons,
      List.zipWith_cons_cons] at ih ⊢
    rw [ih]
    simp [blockVal, vtBlockVal_eq, vtSlots, vtCoordVal_cons, vtCoordVal_nil, evaluate_eq_sum,
      Form.col, Verifier.gpow, vt_ofK_ofBits_one]
  | [], _ :: _, hl => absurd hl (by simp)
  | _ :: _, [], hl => absurd hl (by simp)

/-- Filtering a zip by its second component's owner. -/
theorem vt_zip_filter {α : Type} (g : α → E) (key : α → ℕ) (t : ℕ) :
    ∀ (data : List α) (blocks : List BusBlock), blocks.map (·.owner) = data.map key →
      ((data.map g).zip blocks).filter (fun x ↦ x.2.owner = t) =
        ((data.filter fun d ↦ key d = t).map g).zip (blocks.filter fun b ↦ b.owner = t)
  | [], [], _ => rfl
  | d :: data, b :: blocks, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, h.1]
    split_ifs <;> simp [vt_zip_filter g key t data blocks h.2]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

theorem vt_push_owners (rows : List ℕ) :
    (vtPushBlocks rows).map (·.owner) = vtPushPadData.map (·.2.1) := by
  simp only [vtPushBlocks, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.map_append, List.map_map]
  rfl

theorem vt_pull_owners (rows : List ℕ) :
    (vtPullBlocks rows).map (·.owner) = vtPushPadData.map (·.2.1) := by
  simp only [vtPullBlocks, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.map_append, List.map_map]
  rfl

theorem vt_count_owners (rows : List ℕ) :
    (vtCountBlocks rows).map (·.owner) = vtCountPadData.map (·.2.1) := by
  simp only [vtCountBlocks, vt_countColumns, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
    List.flatten_nil, List.map_append, List.map_map]
  rfl

theorem vt_push_filter (rows : List ℕ) (t : Fin 6) :
    (vtPushBlocks rows).filter (fun b ↦ b.owner = (t : ℕ)) =
      (refSide t .push).map fun c ↦ (⟨vtHt rows t, vtRw rows t, c, t⟩ : BusBlock) := by
  fin_cases t <;>
    simp [vtPushBlocks, List.ofFn_succ, List.filter_append, List.filter_map, Function.comp_def]

theorem vt_pull_filter (rows : List ℕ) (t : Fin 6) :
    (vtPullBlocks rows).filter (fun b ↦ b.owner = (t : ℕ)) =
      (refSide t .pull).map fun c ↦ (⟨vtHt rows t, vtRw rows t, c, t⟩ : BusBlock) := by
  fin_cases t <;>
    simp [vtPullBlocks, List.ofFn_succ, List.filter_append, List.filter_map, Function.comp_def]

theorem vt_count_filter (rows : List ℕ) (t : Fin 6) :
    (vtCountBlocks rows).filter (fun b ↦ b.owner = (t : ℕ)) =
      (vtCountCols.getD t []).map fun l ↦ (⟨vtHt rows t, vtRw rows t, [Form.col l], t⟩ : BusBlock) := by
  rw [← vt_countColumns]
  fin_cases t <;>
    simp [vtCountBlocks, List.ofFn_succ, List.filter_append, List.filter_map, Function.comp_def]

end
end LeanVM.Guest.B1.Tables

/-!
# The padding sums

`accumulateSide`'s `padding_rows` adds, per table block, its selector times the padding weight of
its owner's rows times its form at the owner's padding row, plus one (`padSum`). By the
kernel-checked tie of the flushes at the padding rows (`vtPadTie0` to `vtPadTie5`), a block's form
there is `β + Σ_slot w_slot·pad_slot`, the baked padding values; split by table, the sum is the
guest's `vtPadSum` (`vt_padSum_push`, `vt_padSum_pull`, `vt_padSum_count`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (refSide refSide_eq refSideC FormC termsEval blockVal padSum
  evaluate_eq_sum termsEval_cons termsEval_nil)
open Finset

@[expose] public section

/-- A side's sum split by the owner of its blocks. -/
theorem vt_split_owner {α : Type} (g : α → E) (key : α → ℕ) :
    ∀ l : List α, (∀ x ∈ l, key x < 6) →
      (l.map g).sum = ∑ t ∈ range 6, ((l.filter fun x ↦ key x = t).map g).sum
  | [], _ => by simp
  | x :: l, hl => by
    rw [List.map_cons, List.sum_cons, vt_split_owner g key l fun y hy ↦ hl y (by simp [hy])]
    have hx := hl x (by simp)
    simp only [List.filter_cons]
    have : ∀ t, ((if decide (key x = t) = true then x :: l.filter (fun y ↦ key y = t)
        else l.filter (fun y ↦ key y = t)).map g).sum =
        (if key x = t then g x else 0) + ((l.filter fun y ↦ key y = t).map g).sum := by
      intro t; split_ifs <;> simp_all
    simp only [this, sum_add_distrib, sum_ite_eq, mem_range, hx, ↓reduceIte]

/-- The terms' value through `ofK`. -/
theorem vt_termsEval_ofK (r : ℕ → K) :
    ∀ l : List (List ℕ × K), termsEval (fun c ↦ ofK (r c)) (liftT l) = ofK (termsEval r l)
  | [] => by simp [liftT]
  | u :: l => by
    have hp : ∀ m : List ℕ, (m.map fun c ↦ ofK (r c)).prod = ofK (m.map r).prod := by
      intro m
      induction m with
      | nil => simp
      | cons a m ih => simp [ih, ofK_mul]
    simp only [liftT, List.map_cons, termsEval_cons] at *
    rw [show termsEval (fun c ↦ ofK (r c)) (l.map fun u ↦ (u.1, ofK u.2)) =
      termsEval (fun c ↦ ofK (r c)) (liftT l) from rfl, vt_termsEval_ofK r l, hp, ofK_add, ofK_mul]

/-- A coordinate's value on a padding row. -/
theorem vt_pad_coord (f : FormC) (row : List K) :
    f.toForm.evaluate ((row.map ofK).getD · 0) = ofK (termsEval (row.getD · 0) f.termsK) := by
  rw [toForm_evaluate]
  simp only [getD_map_ofK]
  exact vt_termsEval_ofK _ _

/-- The nonzero baked padding values of a block: `(slot, value)`. -/
def vtNz (pads : List ℕ) : List (ℕ × ℕ) :=
  ((pads.zipIdx).filter fun x ↦ x.1 ≠ 0).map fun x ↦ (x.2, x.1)

theorem vt_pad_coords (W : List E) (row : List K) :
    ∀ (s : List FormC) (pads : List ℕ), s.length = pads.length →
      (∀ q ∈ List.zip s pads, K.ofBits q.2 = termsEval (row.getD · 0) q.1.termsK) → ∀ n,
      (((s.map FormC.toForm).zipIdx n).map fun cs ↦
          W.getD cs.2 0 * cs.1.evaluate ((row.map ofK).getD · 0)).sum =
        ((((pads.zipIdx n).filter fun x ↦ x.1 ≠ 0).map fun x ↦ (x.2, x.1)).map
          fun ic ↦ W.getD ic.1 0 * word ic.2 0).sum
  | [], [], _, _, _ => rfl
  | f :: s, v :: pads, hl, hq, n => by
    have hv := hq (f, v) (by simp)
    have ih := vt_pad_coords W row s pads (by simpa using hl)
      (fun q hq' ↦ hq q (by simp [hq'])) (n + 1)
    simp only [List.map_cons, List.zipIdx_cons, List.sum_cons, List.filter_cons]
    rw [vt_pad_coord, ← hv, ih]
    by_cases h0 : v = 0
    · subst h0; simp [vt_ofK_ofBits_zero]
    · simp [h0, vt_word_ofK]
  | [], _ :: _, hl, _, _ => absurd hl (by simp)
  | _ :: _, [], hl, _, _ => absurd hl (by simp)

theorem vtPadTieCheck_cons (s : List FormC) (ss : List (List FormC)) (p : List ℕ)
    (ps : List (List ℕ)) (row : List K) (h : vtPadTieCheck (s :: ss) (p :: ps) row = true) :
    (s.length = p.length ∧ ∀ q ∈ List.zip s p, K.ofBits q.2 = termsEval (row.getD · 0) q.1.termsK) ∧
      vtPadTieCheck ss ps row = true := by
  simp only [vtPadTieCheck, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
    decide_eq_true_eq, Nat.add_right_cancel_iff, List.all_eq_true] at h ⊢
  exact ⟨⟨h.2.1.1, h.2.1.2⟩, h.1, h.2.2⟩

theorem vtPadTieCheck_length {spec : List (List FormC)} {pads : List (List ℕ)} {row : List K}
    (h : vtPadTieCheck spec pads row = true) : spec.length = pads.length := by
  simp only [vtPadTieCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- **A table's blocks' padding terms.** -/
theorem vt_pad_table (h n o : ℕ) (β pw : E) (W : List E) (row : List K) (S : ℕ → E) :
    ∀ (dataT : List (ℕ × ℕ × ℕ × List (ℕ × ℕ))) (spec : List (List FormC)) (pads : List (List ℕ)),
      vtPadTieCheck spec pads row = true → dataT.map (·.2.2.2) = pads.map vtNz →
      (((dataT.map fun x ↦ S x.2.2.1).zip (spec.map fun s ↦
          (⟨h, n, s.map FormC.toForm, o⟩ : BusBlock))).map fun x ↦
          x.1 * pw * (blockVal β W x.2 ((row.map ofK).getD · 0) + 1)).sum =
        pw * (dataT.map fun x ↦ S x.2.2.1 * ((β + 1) +
          (x.2.2.2.map fun ic ↦ W.getD ic.1 0 * word ic.2 0).sum)).sum
  | [], _, _, _, _ => by simp
  | _ :: _, [], pads, ht, hd => by
    have := vtPadTieCheck_length ht
    obtain rfl : pads = [] := List.length_eq_zero_iff.mp (by simpa using this.symm)
    simp at hd
  | x :: dataT, s :: spec, [], ht, _ => absurd (vtPadTieCheck_length ht) (by simp)
  | x :: dataT, s :: spec, p :: pads, ht, hd => by
    obtain ⟨⟨hl, hq⟩, ht'⟩ := vtPadTieCheck_cons s spec p pads row ht
    simp only [List.map_cons, List.cons.injEq] at hd
    have ih := vt_pad_table h n o β pw W row S dataT spec pads ht' hd.2
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons] at ih ⊢
    rw [ih, blockVal, hd.1, vtNz]
    have e := vt_pad_coords W row s p hl hq 0
    simp only at e ⊢
    rw [e]
    ring

/-- The baked padding values of side `sd`'s table `t`. -/
def vtPadsT (t : ℕ) : List (List ℕ) :=
  [vtPads00, vtPads01, vtPads02, vtPads03, vtPads04, vtPads05].getD t []

theorem vt_padTie_push : ∀ t : Fin 6,
    vtPadTieCheck (refSideC t .push) (vtPadsT t) (paddingRowK (tables.getD t default)) = true
  | 0 => vtPadTie0.1 | 1 => vtPadTie1.1 | 2 => vtPadTie2.1 | 3 => vtPadTie3.1 | 4 => vtPadTie4.1
  | 5 => vtPadTie5.1

theorem vt_padTie_pull : ∀ t : Fin 6,
    vtPadTieCheck (refSideC t .pull) (vtPadsT t) (paddingRowK (tables.getD t default)) = true
  | 0 => vtPadTie0.2 | 1 => vtPadTie1.2 | 2 => vtPadTie2.2 | 3 => vtPadTie3.2 | 4 => vtPadTie4.2
  | 5 => vtPadTie5.2

theorem vt_pushPad_data : ∀ t : Fin 6,
    (vtPushPadData.filter fun x ↦ x.2.1 = (t : ℕ)).map (·.2.2.2) = (vtPadsT t).map vtNz := by
  decide

theorem vt_padding (t : ℕ) :
    (tables.getD t default).padding = (paddingRowK (tables.getD t default)).map ofK := by
  rw [padding_eq, paddingRow_eq]

theorem vt_blocks_owner_lt (rows : List ℕ) :
    (∀ b ∈ vtPushBlocks rows, b.owner < 6) ∧ (∀ b ∈ vtPullBlocks rows, b.owner < 6) ∧
      ∀ b ∈ vtCountBlocks rows, b.owner < 6 := by
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩ <;>
  · obtain ⟨l, hl, hbl⟩ := List.mem_flatten.mp hb
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hbl
    exact t.isLt

/-- A guest padding sum, as a sum over the tables. -/
theorem vt_padSum_range (eqc pw W : ℕ → E) (β1 : E) (data : List (ℕ × ℕ × ℕ × List (ℕ × ℕ))) :
    vtPadSum eqc pw W β1 data = ∑ t ∈ range 6, pw t * vtPadTable eqc W β1 data t := by
  simp [vtPadSum, sum_range_succ]

/-- **The push side's padding sum.** -/
theorem vt_padSum_push (rows : List ℕ) (p : List E) (β : E) (W : List E) (S pw : ℕ → E)
    (hpw : ∀ t < 6, paddingWeight (p.take (vtHt rows t)) (vtRw rows t) = pw t) :
    padSum W β p ((vtPushPadData.map fun x ↦ S x.2.2.1).zip (vtPushBlocks rows)) =
      vtPadSum S pw (W.getD · 0) (β + 1) vtPushPadData := by
  have hown := vt_push_owners rows
  rw [padSum, vt_split_owner _ (fun x ↦ x.2.owner) _ (fun x hx ↦
    (vt_blocks_owner_lt rows).1 _ (List.of_mem_zip hx).2), vt_padSum_range]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht6 := mem_range.mp ht
  rw [vt_zip_filter _ _ _ _ _ hown]
  obtain ⟨t, rfl⟩ : ∃ t' : Fin 6, (t' : ℕ) = t := ⟨⟨t, ht6⟩, rfl⟩
  rw [vt_push_filter, refSide_eq, List.map_map]
  simp only [Function.comp_def]
  have e := vt_pad_table (vtHt rows t) (vtRw rows t) t β (pw t) W
    (paddingRowK (tables.getD t default)) S _ _ _ (vt_padTie_push t) (vt_pushPad_data t)
  rw [List.map_congr_left (g := fun x ↦ x.1 * pw t * (blockVal β W x.2
    (((paddingRowK (tables.getD t default)).map ofK).getD · 0) + 1)) ?_]
  · rw [e, vtPadTable]
  · intro x hx
    obtain ⟨c, -, hc⟩ := List.mem_map.mp (List.of_mem_zip hx).2
    rw [← hc, hpw t ht6, vt_padding]

/-- **The pull side's padding sum**: the push side's, its blocks' forms taking the push side's
values on the padding rows. -/
theorem vt_padSum_pull (rows : List ℕ) (p : List E) (β : E) (W : List E) (S pw : ℕ → E)
    (hpw : ∀ t < 6, paddingWeight (p.take (vtHt rows t)) (vtRw rows t) = pw t) :
    padSum W β p ((vtPushPadData.map fun x ↦ S x.2.2.1).zip (vtPullBlocks rows)) =
      vtPadSum S pw (W.getD · 0) (β + 1) vtPushPadData := by
  have hown := vt_pull_owners rows
  rw [padSum, vt_split_owner _ (fun x ↦ x.2.owner) _ (fun x hx ↦
    (vt_blocks_owner_lt rows).2.1 _ (List.of_mem_zip hx).2), vt_padSum_range]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht6 := mem_range.mp ht
  rw [vt_zip_filter _ _ _ _ _ hown]
  obtain ⟨t, rfl⟩ : ∃ t' : Fin 6, (t' : ℕ) = t := ⟨⟨t, ht6⟩, rfl⟩
  rw [vt_pull_filter, refSide_eq, List.map_map]
  simp only [Function.comp_def]
  have e := vt_pad_table (vtHt rows t) (vtRw rows t) t β (pw t) W
    (paddingRowK (tables.getD t default)) S _ _ _ (vt_padTie_pull t) (vt_pushPad_data t)
  rw [List.map_congr_left (g := fun x ↦ x.1 * pw t * (blockVal β W x.2
    (((paddingRowK (tables.getD t default)).map ofK).getD · 0) + 1)) ?_]
  · rw [e, vtPadTable]
  · intro x hx
    obtain ⟨c, -, hc⟩ := List.mem_map.mp (List.of_mem_zip hx).2
    rw [← hc, hpw t ht6, vt_padding]

theorem vt_countPad_data : ∀ t : Fin 6,
    (vtCountPadData.filter fun x ↦ x.2.1 = (t : ℕ)).map (·.2.2.2) =
      (vtCountCols.getD t []).map fun _ ↦ [] := by
  decide

theorem vt_countPad_zero : ∀ t : Fin 6, ∀ l ∈ vtCountCols.getD t [],
    (paddingRowK (tables.getD t default)).getD l 0 = 0 := by
  have h := vtPadCount
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  intro t l hl
  exact h t t.isLt l hl

/-- A count table's blocks' padding terms. -/
theorem vt_count_pad_table (h n o : ℕ) (pw : E) (row : List K) (S W : ℕ → E) :
    ∀ (dataT : List (ℕ × ℕ × ℕ × List (ℕ × ℕ))) (cols : List ℕ),
      dataT.map (·.2.2.2) = cols.map (fun _ ↦ []) → (∀ l ∈ cols, row.getD l 0 = 0) →
      (((dataT.map fun x ↦ S x.2.2.1).zip (cols.map fun l ↦
          (⟨h, n, [Form.col l], o⟩ : BusBlock))).map fun x ↦
          x.1 * pw * (blockVal 0 [1] x.2 ((row.map ofK).getD · 0) + 1)).sum =
        pw * (dataT.map fun x ↦ S x.2.2.1 * (1 +
          (x.2.2.2.map fun ic ↦ W ic.1 * word ic.2 0).sum)).sum
  | [], _, _, _ => by simp
  | _ :: _, [], hd, _ => by simp at hd
  | x :: dataT, l :: cols, hd, hz => by
    simp only [List.map_cons, List.cons.injEq] at hd
    have ih := vt_count_pad_table h n o pw row S W dataT cols hd.2
      fun l' hl' ↦ hz l' (by simp [hl'])
    have hzl : (row.map ofK).getD l 0 = 0 := by rw [getD_map_ofK, hz l (by simp), ofK_zero]
    have hb : blockVal 0 [1] ⟨h, n, [Form.col l], o⟩ ((row.map ofK).getD · 0) = 0 := by
      simp only [blockVal, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, evaluate_eq_sum, Form.col, List.prod_cons, List.prod_nil, hzl]
      ring
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons] at ih ⊢
    rw [ih, hd.1, hb]
    simp only [List.map_nil, List.sum_nil]
    ring

/-- **The count side's padding sum.** -/
theorem vt_padSum_count (rows : List ℕ) (p : List E) (S pw W : ℕ → E)
    (hpw : ∀ t < 6, paddingWeight (p.take (vtHt rows t)) (vtRw rows t) = pw t) :
    padSum [1] 0 p ((vtCountPadData.map fun x ↦ S x.2.2.1).zip (vtCountBlocks rows)) =
      vtPadSum S pw W 1 vtCountPadData := by
  have hown := vt_count_owners rows
  rw [padSum, vt_split_owner _ (fun x ↦ x.2.owner) _ (fun x hx ↦
    (vt_blocks_owner_lt rows).2.2 _ (List.of_mem_zip hx).2), vt_padSum_range]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht6 := mem_range.mp ht
  rw [vt_zip_filter _ _ _ _ _ hown]
  obtain ⟨t, rfl⟩ : ∃ t' : Fin 6, (t' : ℕ) = t := ⟨⟨t, ht6⟩, rfl⟩
  rw [vt_count_filter]
  have e := vt_count_pad_table (vtHt rows t) (vtRw rows t) t (pw t)
    (paddingRowK (tables.getD t default)) S W _ _ (vt_countPad_data t) (vt_countPad_zero t)
  rw [List.map_congr_left (g := fun x ↦ x.1 * pw t * (blockVal 0 [1] x.2
    (((paddingRowK (tables.getD t default)).map ofK).getD · 0) + 1)) ?_]
  · rw [e, vtPadTable]
  · intro x hx
    obtain ⟨c, -, hc⟩ := List.mem_map.mp (List.of_mem_zip hx).2
    rw [← hc, hpw t ht6, vt_padding]

end
end LeanVM.Guest.B1.Tables

/-!
# The bus result's totals and forms

On `layoutOf bc lm rows` (a bytecode of `2^23` words, six row counts), with the selectors of the
push side's blocks `a₀, a₁, a₂, a₃` (framework) and `S c` (table blocks, by the guest's copy cell `c`)
and the count side's `S c`:

* `vt_total0`, `vt_total1`, `vt_total2`: the sides' totals;
* `vt_forms`: table `t`'s form on each side, at any row, is the guest's
  `vtSideVal` of the table's selectors and baked terms.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (refSide refSide_eq refSideC sideSizes sideSels blockSel
  blockVal padSum accFold accFold_spec accumulateSide_fst accumulateSide_snd)

@[expose] public section

section
variable (bc : List K) (lm : ℕ) (rows : List ℕ)

theorem vt_pushBlocks_length (rows : List ℕ) : (vtPushBlocks rows).length = lit% nTableBlocks := by
  have := congrArg List.length (vt_push_owners rows); simpa [vtPushPadData_length] using this

theorem vt_pullBlocks_length (rows : List ℕ) : (vtPullBlocks rows).length = lit% nTableBlocks := by
  have := congrArg List.length (vt_pull_owners rows); simpa [vtPushPadData_length] using this

theorem vt_countBlocks_length (rows : List ℕ) : (vtCountBlocks rows).length = lit% nCountBlocks := by
  have := congrArg List.length (vt_count_owners rows); simpa [vtCountPadData_length] using this

/-- The table blocks' selectors, through the guest's copy cells. -/
theorem vt_tSels {fw : List ℕ} {blocks : List BusBlock} {p : List E} {k : ℕ} {sizes : List ℕ}
    (hsz : sideSizes fw blocks = sizes) {data : List (ℕ × ℕ × ℕ × List (ℕ × ℕ))}
    (hl : blocks.length = data.length) (S : ℕ → E)
    (hS : ∀ i < data.length, S (data.getD i default).2.2.1 = blockSel sizes p.length (k + i) p) :
    sideSels fw blocks p k blocks.length = data.map fun x ↦ S x.2.2.1 := by
  apply List.ext_getElem (by simp [sideSels, hl])
  intro i h1 h2
  simp only [sideSels, List.getElem_map, List.getElem_range, hsz]
  have hi : i < data.length := by simpa using h2
  rw [← hS i hi, List.getD_eq_getElem _ _ hi]

variable {bc lm rows}

theorem vt_foldl_add (l : List E) (c : E) : l.foldl (· + ·) c = c + l.sum := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons]; ring

/-- The framework blocks' selectors of a side. -/
theorem vt_fwSels {blocks : List BusBlock} {p : List E} {a0 a1 a2 a3 : E}
    (hsz : sideSizes [0, 1, lm, 19] blocks = vtSizesP lm (vtHt rows))
    (h0 : blockSel (vtSizesP lm (vtHt rows)) p.length 0 p = a0)
    (h1 : blockSel (vtSizesP lm (vtHt rows)) p.length 1 p = a1)
    (h2 : blockSel (vtSizesP lm (vtHt rows)) p.length 2 p = a2)
    (h3 : blockSel (vtSizesP lm (vtHt rows)) p.length 3 p = a3) :
    sideSels [0, 1, lm, 19] blocks p 0 4 = [a0, a1, a2, a3] := by
  simp only [sideSels, hsz]
  simp [List.range_succ, h0, h1, h2, h3]

/-- A side's total from `accumulateSide_snd`, four framework blocks and the table blocks'
selectors. -/
theorem vt_side_total (tv β : E) (fps : List E) (hf : fps.length = 4) (a0 a1 a2 a3 T pad : E) :
    tv + dot [a0, a1, a2, a3] (fps.map (β + ·)) + (sumE ([a0, a1, a2, a3] ++ [T]) + 1) + pad =
      tv + (a0 * (β + fps.getD 0 0) + a1 * (β + fps.getD 1 0) + a2 * (β + fps.getD 2 0) +
        a3 * (β + fps.getD 3 0)) + (a0 + a1 + a2 + a3 + T + 1) + pad := by
  match fps, hf with
  | [f0, f1, f2, f3], _ =>
    simp only [dot, sumE, List.map_cons, List.map_nil, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.foldl_cons, List.foldl_nil, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ]
    ring

theorem vt_sumE_sels (fw tb : List E) : sumE (fw ++ tb) = sumE (fw ++ [tb.sum]) := by
  simp only [sumE, List.foldl_append, vt_foldl_add, List.sum_cons, List.sum_nil, add_zero]

theorem vt_fpPush_length (L : Layout) (weights p input memory : List E) (share : E) :
    (vtFpPush L weights p input memory share).length = 4 := rfl

theorem vt_fpPull_length (L : Layout) (weights p input memory : List E) (mf bf share : E) :
    (vtFpPull L weights p input memory mf bf share).length = 4 := rfl

/-- **The push side's total.** -/
theorem vt_total0 (hbc : bc.length = 2 ^ 23) (weights : List E) (β : E) (p input memory : List E)
    (share tv : E) (a0 a1 a2 a3 : E) (S pw : ℕ → E)
    (h0 : blockSel (vtSizesP lm (vtHt rows)) p.length 0 p = a0)
    (h1 : blockSel (vtSizesP lm (vtHt rows)) p.length 1 p = a1)
    (h2 : blockSel (vtSizesP lm (vtHt rows)) p.length 2 p = a2)
    (h3 : blockSel (vtSizesP lm (vtHt rows)) p.length 3 p = a3)
    (hS : ∀ i < lit% nTableBlocks, S (vtPushPadData.getD i default).2.2.1 =
      blockSel (vtSizesP lm (vtHt rows)) p.length (4 + i) p)
    (hpw : ∀ t < 6, paddingWeight (p.take (vtHt rows t)) (vtRw rows t) = pw t)
    (hr : rows.length = 6) :
    (vtAcc0 (layoutOf bc lm rows) weights β p input memory share tv).2 =
      tv + (a0 * (β + (vtFpPush (layoutOf bc lm rows) weights p input memory share).getD 0 0) +
        a1 * (β + (vtFpPush (layoutOf bc lm rows) weights p input memory share).getD 1 0) +
        a2 * (β + (vtFpPush (layoutOf bc lm rows) weights p input memory share).getD 2 0) +
        a3 * (β + (vtFpPush (layoutOf bc lm rows) weights p input memory share).getD 3 0)) +
      (a0 + a1 + a2 + a3 + (vtPushPadData.map fun x ↦ S x.2.2.1).sum + 1) +
      vtPadSum S pw (weights.getD · 0) (β + 1) vtPushPadData := by
  have hL := (vt_layout_blocks bc lm hr).1
  rw [vtAcc0, hL, vt_layout_logBytecode bc lm rows hbc, vt_layout_logMemory,
    accumulateSide_snd]
  have hts := vt_tSels (fw := [0, 1, lm, 19]) (blocks := vtPushBlocks rows) (p := p)
    (data := vtPushPadData) (k := 4) (vt_sizes_push lm)
    (by rw [vt_pushBlocks_length, vtPushPadData_length]) S (by rw [vtPushPadData_length]; exact hS)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [hts, vt_padSum_push rows p β _ S pw hpw, vt_fwSels (vt_sizes_push lm) h0 h1 h2 h3,
    vt_sumE_sels, vt_side_total _ _ _ (vt_fpPush_length ..)]

/-- **The pull side's total.** -/
theorem vt_total1 (hbc : bc.length = 2 ^ 23) (weights : List E) (β : E) (p input memory : List E)
    (mf bf share tv0 tv : E) (a0 a1 a2 a3 : E) (S pw : ℕ → E)
    (h0 : blockSel (vtSizesP lm (vtHt rows)) p.length 0 p = a0)
    (h1 : blockSel (vtSizesP lm (vtHt rows)) p.length 1 p = a1)
    (h2 : blockSel (vtSizesP lm (vtHt rows)) p.length 2 p = a2)
    (h3 : blockSel (vtSizesP lm (vtHt rows)) p.length 3 p = a3)
    (hS : ∀ i < lit% nTableBlocks, S (vtPushPadData.getD i default).2.2.1 =
      blockSel (vtSizesP lm (vtHt rows)) p.length (4 + i) p)
    (hpw : ∀ t < 6, paddingWeight (p.take (vtHt rows t)) (vtRw rows t) = pw t)
    (hr : rows.length = 6) :
    (vtAcc1 (layoutOf bc lm rows) weights β p input memory mf bf share tv0 tv).2 =
      tv + (a0 * (β + (vtFpPull (layoutOf bc lm rows) weights p input memory mf bf share).getD 0 0) +
        a1 * (β + (vtFpPull (layoutOf bc lm rows) weights p input memory mf bf share).getD 1 0) +
        a2 * (β + (vtFpPull (layoutOf bc lm rows) weights p input memory mf bf share).getD 2 0) +
        a3 * (β + (vtFpPull (layoutOf bc lm rows) weights p input memory mf bf share).getD 3 0)) +
      (a0 + a1 + a2 + a3 + (vtPushPadData.map fun x ↦ S x.2.2.1).sum + 1) +
      vtPadSum S pw (weights.getD · 0) (β + 1) vtPushPadData := by
  have hL := (vt_layout_blocks bc lm hr).2.1
  rw [vtAcc1, hL, vt_layout_logBytecode bc lm rows hbc, vt_layout_logMemory,
    accumulateSide_snd]
  have hts := vt_tSels (fw := [0, 1, lm, 19]) (blocks := vtPullBlocks rows) (p := p)
    (data := vtPushPadData) (k := 4) (vt_sizes_pull lm)
    (by rw [vt_pullBlocks_length, vtPushPadData_length]) S (by rw [vtPushPadData_length]; exact hS)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [hts, vt_padSum_pull rows p β _ S pw hpw, vt_fwSels (vt_sizes_pull lm) h0 h1 h2 h3,
    vt_sumE_sels, vt_side_total _ _ _ (vt_fpPull_length ..)]

/-- **The count side's total.** -/
theorem vt_total2 (weights : List E) (β : E) (p input memory : List E)
    (mf bf share tv0 tv1 tv : E) (S pw W : ℕ → E)
    (hS : ∀ i < lit% nCountBlocks, S (vtCountPadData.getD i default).2.2.1 =
      blockSel (vtSizesC (vtHt rows)) p.length i p)
    (hpw : ∀ t < 6, paddingWeight (p.take (vtHt rows t)) (vtRw rows t) = pw t)
    (hr : rows.length = 6) :
    (vtAcc2 (layoutOf bc lm rows) weights β p input memory mf bf share tv0 tv1 tv).2 =
      tv + ((vtCountPadData.map fun x ↦ S x.2.2.1).sum + 1) +
      vtPadSum S pw W 1 vtCountPadData := by
  have hL := (vt_layout_blocks bc lm hr).2.2
  rw [vtAcc2, hL, accumulateSide_snd]
  have hts := vt_tSels (fw := []) (blocks := vtCountBlocks rows) (p := p)
    (data := vtCountPadData) (k := 0) vt_sizes_count
    (by rw [vt_countBlocks_length, vtCountPadData_length]) S
    (by rw [vtCountPadData_length]; simpa using hS)
  simp only [List.length_nil]
  rw [hts, vt_padSum_count rows p S pw W hpw]
  simp only [sideSels, List.range_zero, List.map_nil, dot, sumE, List.zipWith_nil_left,
    List.foldl_nil, List.nil_append, vt_foldl_add]
  ring

theorem vt_forms0_shape : (tables.map fun _ ↦ ([{}, {}, {}] : List Form)).length = 6 ∧
    ∀ t < 6, ((tables.map fun _ ↦ ([{}, {}, {}] : List Form)).getD t []).length = 3 := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [tables]; omega)]
  simp

theorem vt_forms0_eval (t sd : ℕ) (col : ℕ → E) :
    (((tables.map fun _ ↦ ([{}, {}, {}] : List Form)).getD t []).getD sd {}).evaluate col = 0 := by
  have hL : ∀ sd, (([{}, {}, {}] : List Form).getD sd {}) = {} := by
    intro sd; rcases sd with _ | _ | _ | sd <;> rfl
  have hX : (tables.map fun _ ↦ ([{}, {}, {}] : List Form)).getD t [] = [{}, {}, {}] ∨
      (tables.map fun _ ↦ ([{}, {}, {}] : List Form)).getD t [] = [] := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (tables.map fun _ ↦ ([{}, {}, {}] : List Form))[t]? with
    | none => exact Or.inr rfl
    | some a =>
      left
      obtain ⟨b, -, hb⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      simp [← hb]
  rcases hX with h | h <;> rw [h]
  · rw [hL]; rfl
  · rfl

theorem vt_push_count : ∀ t : Fin 6,
    (vtPushPadData.filter fun x ↦ x.2.1 = (t : ℕ)).length = (vtBT 0 t).length ∧
    (vtPushPadData.filter fun x ↦ x.2.1 = (t : ℕ)).length = (vtBT 1 t).length ∧
    (vtCountPadData.filter fun x ↦ x.2.1 = (t : ℕ)).length = (vtCountCols.getD t []).length := by
  decide

/-- **Table `t`'s forms** on the three sides, at any row. -/
theorem vt_forms (hbc : bc.length = 2 ^ 23) (weights : List E) (β : E) (p input memory : List E)
    (mf bf share tv0 tv1 tv2 : E) (S : ℕ → E)
    (hS : ∀ i < lit% nTableBlocks, S (vtPushPadData.getD i default).2.2.1 =
      blockSel (vtSizesP lm (vtHt rows)) p.length (4 + i) p)
    (hSC : ∀ i < lit% nCountBlocks, S (vtCountPadData.getD i default).2.2.1 =
      blockSel (vtSizesC (vtHt rows)) p.length i p)
    (hr : rows.length = 6) (t : Fin 6) (col : ℕ → E) :
    (((vtAcc2 (layoutOf bc lm rows) weights β p input memory mf bf share tv0 tv1 tv2).1.getD t []).getD 0
        {}).evaluate col =
      vtSideVal ((vtPushPadData.filter fun x ↦ x.2.1 = (t : ℕ)).map fun x ↦ S x.2.2.1) β
        (weights.getD · 0) col (vtBT 0 t) ∧
    (((vtAcc2 (layoutOf bc lm rows) weights β p input memory mf bf share tv0 tv1 tv2).1.getD t []).getD 1
        {}).evaluate col =
      vtSideVal ((vtPushPadData.filter fun x ↦ x.2.1 = (t : ℕ)).map fun x ↦ S x.2.2.1) β
        (weights.getD · 0) col (vtBT 1 t) ∧
    (((vtAcc2 (layoutOf bc lm rows) weights β p input memory mf bf share tv0 tv1 tv2).1.getD t []).getD 2
        {}).evaluate col =
      vtSideVal ((vtCountPadData.filter fun x ↦ x.2.1 = (t : ℕ)).map fun x ↦ S x.2.2.1) 0
        (fun _ ↦ 1) col (vtBT 2 t) := by
  obtain ⟨hpush, hpull, hcount⟩ := vt_layout_blocks bc lm hr
  have hP := vt_tSels (fw := [0, 1, lm, 19]) (blocks := vtPushBlocks rows) (p := p)
    (data := vtPushPadData) (k := 4) (vt_sizes_push lm)
    (by rw [vt_pushBlocks_length, vtPushPadData_length]) S (by rw [vtPushPadData_length]; exact hS)
  have hQ := vt_tSels (fw := [0, 1, lm, 19]) (blocks := vtPullBlocks rows) (p := p)
    (data := vtPushPadData) (k := 4) (vt_sizes_pull lm)
    (by rw [vt_pullBlocks_length, vtPushPadData_length]) S (by rw [vtPushPadData_length]; exact hS)
  have hC := vt_tSels (fw := []) (blocks := vtCountBlocks rows) (p := p)
    (data := vtCountPadData) (k := 0) vt_sizes_count
    (by rw [vt_countBlocks_length, vtCountPadData_length]) S
    (by rw [vtCountPadData_length]; simpa using hSC)
  simp only [vtAcc2, vtAcc1, vtAcc0, hpush, hpull, hcount, vt_layout_logBytecode bc lm rows hbc,
    vt_layout_logMemory, accumulateSide_fst, List.length_cons, List.length_nil, Nat.reduceAdd,
    hP, hQ, hC]
  have own := vt_blocks_owner_lt rows
  obtain ⟨h6, h3⟩ := vt_forms0_shape
  have oP : ∀ x ∈ (vtPushPadData.map fun x ↦ S x.2.2.1).zip (vtPushBlocks rows), x.2.owner < 6 :=
    fun x hx ↦ own.1 _ (List.of_mem_zip hx).2
  have oQ : ∀ x ∈ (vtPushPadData.map fun x ↦ S x.2.2.1).zip (vtPullBlocks rows), x.2.owner < 6 :=
    fun x hx ↦ own.2.1 _ (List.of_mem_zip hx).2
  have oC : ∀ x ∈ (vtCountPadData.map fun x ↦ S x.2.2.1).zip (vtCountBlocks rows), x.2.owner < 6 :=
    fun x hx ↦ own.2.2 _ (List.of_mem_zip hx).2
  obtain ⟨l1, r1, o1, e1⟩ := accFold_spec 0 (by norm_num) weights β _ _ h6 h3 oP
  obtain ⟨l2, r2, o2, e2⟩ := accFold_spec 1 (by norm_num) weights β _ _ l1 r1 oQ
  obtain ⟨-, -, o3, e3⟩ := accFold_spec 2 (by norm_num) [1] 0 _ _ l2 r2 oC
  obtain ⟨c0, c1, c2⟩ := vt_push_count t
  refine ⟨?_, ?_, ?_⟩
  · rw [o3 t 0 (by norm_num), o2 t 0 (by norm_num), e1 t col, vt_forms0_eval, zero_add,
      vt_zip_filter _ _ _ _ _ (vt_push_owners rows), vt_push_filter, refSide_eq, List.map_map]
    simp only [Function.comp_def]
    rw [vt_tie_sum _ _ _ _ _ _ _ _ _ (vt_tie_push t), List.length_map, c0, List.take_length]
  · rw [o3 t 1 (by norm_num), e2 t col, o1 t 1 (by norm_num), vt_forms0_eval, zero_add,
      vt_zip_filter _ _ _ _ _ (vt_pull_owners rows), vt_pull_filter, refSide_eq, List.map_map]
    simp only [Function.comp_def]
    rw [vt_tie_sum _ _ _ _ _ _ _ _ _ (vt_tie_pull t), List.length_map, c1, List.take_length]
  · rw [e3 t col, o2 t 2 (by norm_num), o1 t 2 (by norm_num), vt_forms0_eval, zero_add,
      vt_zip_filter _ _ _ _ _ (vt_count_owners rows), vt_count_filter,
      vt_count_sum _ _ _ _ _ _ (by rw [List.length_map, c2]), vt_bt_count]

end

end
end LeanVM.Guest.B1.Tables
