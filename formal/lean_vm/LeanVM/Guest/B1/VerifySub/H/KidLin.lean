/-
  LeanVM.Guest.B1.VerifySub.H.KidLin

  The words `verify_sub`'s callees read on an honest child: slices of the caller's words and of
  the own buffers.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.VerifySub.H.Lin
public import LeanVM.Guest.B1.VerifySub.H.Slots
public import LeanVM.Guest.B1.Bits.Log2Placed
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.VerifySub.H.Claims
import LeanVM.Guest.B1.VerifySub.H.TermCtx
import LeanVM.Guest.B1.VerifySub.H.Sig
import LeanVM.Guest.B1.Placement.Kappas
import LeanVM.Protocol.Verifier.Claims
import LeanVM.Guest.B1.VerifySub.Lanes

/-!
# The callees' regions

`expTableWords_sq`, `expTableWords_rank`: the squares and the rank keys are sections of the
exponent table.

The honest claims (`ChildSegs.claims`, `226`, `vtAllColumns`' order): the sent ones are all but
`KECCAK`'s index column's, claim `170` (`sent_eq`), and their values are the bus's four words,
the tables' `219` words they send and the public input's two (`sent_values`); the `KECCAK`
virtual ones are claims `106 .. 209` (`virt_eq`), at `chi` cut to the `KECCAK` table's height
(`shiftIn_point`), and the shift's `103` words are the tables' words from `102`
(`shiftIn_words`).

`kid_lin_sub`: callee `j` but `verify_tables` (`9`) and the terminal (`14`) reads slices of the
caller's words `Lin` (holding the exponent tables, `vsExpLin`) and of the own buffers.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

theorem expTableWords_sq : (expTabAllWords.drop 0).take 34 = Tables.gSquaresList := by
  apply List.ext_getElem (by simp [length_expTabAllWords, Tables.gSquaresList])
  intro k h1 h2
  have hk : k < 34 := by simpa [Tables.gSquaresList] using h2
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0, Nat.zero_add,
    expTabAllWords_getD, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), expTabWord,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), expTableWords_getD k (by omega),
    etListK_sq k hk, ofK_pow, ← gen_eq_ofK]
  simp [Tables.gSquaresList]

theorem expTableWords_rank : (expTabAllWords.drop 178).take 34 = Tables.rankKeysList := by
  apply List.ext_getElem (by simp [length_expTabAllWords, Tables.rankKeysList])
  intro k h1 h2
  have hk : k < 34 := by simpa [Tables.rankKeysList] using h2
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0, expTabAllWords_getD,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), expTabWord,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), expTableWords_getD _ (by omega),
    etListK_rank k hk, ofK_pow, ← gen_eq_ofK]
  simp [Tables.rankKeysList, Tables.rankStride]

/-- A slice of a slice. -/
theorem subOf_sub {L : Main.Layout} {b : ℕ} {xs : List E} (h : SubOf L (b, xs)) (off : ℕ)
    (ys : List E) (hl : off + ys.length ≤ xs.length) (hy : ys = (xs.drop off).take ys.length) :
    SubOf L (b + off, ys) := by
  obtain ⟨q', hq', o, e1, e2, e3⟩ := h
  simp only at e1 e2 e3
  have e4 : ys = ((q'.2.drop o).drop off).take ys.length := by
    conv_lhs => rw [hy]
    rw [e3, List.drop_take, List.take_take, min_eq_left (by omega)]
  refine ⟨q', hq', o + off, ?_, ?_, ?_⟩
  · show b + off = q'.1 + (o + off); omega
  · show o + off + ys.length ≤ q'.2.length; omega
  · show ys = (q'.2.drop (o + off)).take ys.length
    conv_lhs => rw [e4]
    rw [List.drop_drop]

/-- A prefix of a slice. -/
theorem subOf_take {L : Main.Layout} {b : ℕ} {xs : List E} (h : SubOf L (b, xs)) (n : ℕ) :
    SubOf L (b, xs.take n) := by
  have := subOf_sub h 0 (xs.take n) (by simp) (by
    rw [List.drop_zero, List.length_take]; exact List.take_eq_take_min)
  rwa [Nat.add_zero] at this

/-! ## The honest claims -/

/-- A list with one element filtered out. -/
theorem filter_skip {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : ∀ x ∈ l.take n, p x = true) (h2 : ∀ x ∈ (l.drop n).take 1, p x = false)
    (h3 : ∀ x ∈ l.drop (n + 1), p x = true) : l.filter p = l.take n ++ l.drop (n + 1) := by
  have e : l = l.take n ++ ((l.drop n).take 1 ++ l.drop (n + 1)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [e]
  rw [List.filter_append, List.filter_append, List.filter_eq_self.2 h1,
    List.filter_eq_nil_iff.2 (fun x hx ↦ by simp [h2 x hx]), List.filter_eq_self.2 h3,
    List.nil_append]

/-- A list's middle, filtered out of it. -/
theorem filter_mid {α : Type} (p : α → Bool) (l : List α) (n m : ℕ)
    (h1 : ∀ x ∈ l.take n, p x = false) (h2 : ∀ x ∈ (l.drop n).take m, p x = true)
    (h3 : ∀ x ∈ l.drop (n + m), p x = false) : l.filter p = (l.drop n).take m := by
  have e : l = l.take n ++ ((l.drop n).take m ++ l.drop (n + m)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [e]
  rw [List.filter_append, List.filter_append, List.filter_eq_nil_iff.2 (fun x hx ↦ by simp [h1 x hx]),
    List.filter_eq_self.2 h2, List.filter_eq_nil_iff.2 (fun x hx ↦ by simp [h3 x hx]),
    List.nil_append, List.append_nil]

/-- The index column is claim `170`, and only it. -/
theorem vtAll_idx : ((Tables.vtAllColumns.take 170).all fun x ↦ x != Tables.keccakIdxColumn) = true ∧
    (((Tables.vtAllColumns.drop 170).take 1).all fun x ↦ x == Tables.keccakIdxColumn) = true ∧
    ((Tables.vtAllColumns.drop 171).all fun x ↦ x != Tables.keccakIdxColumn) = true := by
  decide +kernel

/-- The `KECCAK` virtual columns are claims `106 .. 209`. -/
theorem vtAll_virt : ((Tables.vtAllColumns.take 106).all fun x ↦ !decide (x ∈ keccakVirtualColumns)) = true ∧
    (((Tables.vtAllColumns.drop 106).take 104).all fun x ↦ decide (x ∈ keccakVirtualColumns)) = true ∧
    ((Tables.vtAllColumns.drop 210).all fun x ↦ !decide (x ∈ keccakVirtualColumns)) = true := by
  decide +kernel

theorem vsEvTab_102 : Tables.vsEvTab 102 = 5 := by decide +kernel

section
variable {l : List ColumnClaim} {L : List ℕ} (h : l.map (·.column) = L)
include h

theorem col_take {n : ℕ} {c : ColumnClaim} (hc : c ∈ l.take n) : c.column ∈ L.take n := by
  rw [← h, ← List.map_take]; exact List.mem_map_of_mem hc

theorem col_drop {n : ℕ} {c : ColumnClaim} (hc : c ∈ l.drop n) : c.column ∈ L.drop n := by
  rw [← h, ← List.map_drop]; exact List.mem_map_of_mem hc

theorem col_mid {n m : ℕ} {c : ColumnClaim} (hc : c ∈ (l.drop n).take m) :
    c.column ∈ (L.drop n).take m := by
  rw [← h, ← List.map_drop, ← List.map_take]; exact List.mem_map_of_mem hc

end

/-- `KECCAK`'s row index put back among the tables' `219` words. -/
theorem vtFillRows_flatten (I : E) {ys : List E} (hy : ys.length = 219) :
    (Tables.vtFillRows I ys).flatten = ys.take 166 ++ I :: ys.drop 166 := by
  have hsum : ys.length = Tables.vtNE.sum := hy
  have hcl : (Tables.chunks Tables.vtNE ys).length = 6 := by rw [Tables.chunks_length]; rfl
  obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ :
      ∃ c0 c1 c2 c3 c4 c5, Tables.chunks Tables.vtNE ys = [c0, c1, c2, c3, c4, c5] := by
    match h : Tables.chunks Tables.vtNE ys, hcl with
    | [c0, c1, c2, c3, c4, c5], _ => exact ⟨c0, c1, c2, c3, c4, c5, rfl⟩
  have hlen := Tables.chunks_getElem_length Tables.vtNE ys hsum
  simp only [hc, List.length_cons, List.length_nil] at hlen
  have l0 : c0.length = 13 := hlen 0 (by omega)
  have l1 : c1.length = 13 := hlen 1 (by omega)
  have l2 : c2.length = 7 := hlen 2 (by omega)
  have l3 : c3.length = 14 := hlen 3 (by omega)
  have l4 : c4.length = 14 := hlen 4 (by omega)
  have l5 : c5.length = 158 := hlen 5 (by omega)
  have hfl : (c0 ++ c1 ++ c2 ++ c3 ++ c4) ++ c5 = ys := by
    have := Tables.chunks_flatten Tables.vtNE ys hsum
    rw [hc] at this; simpa using this
  have hP : (c0 ++ c1 ++ c2 ++ c3 ++ c4).length = 61 := by simp [l0, l1, l2, l3, l4]
  have hevs : Tables.vtFillRows I ys = [c0, c1, c2, c3, c4, c5.take Tables.vtKIdx ++ I :: c5.drop Tables.vtKIdx] := by
    simp [Tables.vtFillRows, hc, List.zipIdx_cons, Tables.vtFill, Tables.vtKT]
  have hk : Tables.vtKIdx = 105 := by decide +kernel
  have e1 : ys.take 166 = (c0 ++ c1 ++ c2 ++ c3 ++ c4) ++ c5.take 105 := by
    rw [← hfl, List.take_append, List.take_of_length_le (l := c0 ++ c1 ++ c2 ++ c3 ++ c4) (by omega), hP]
  have e2 : ys.drop 166 = c5.drop 105 := by
    rw [← hfl, List.drop_append, List.drop_eq_nil_of_le (as := c0 ++ c1 ++ c2 ++ c3 ++ c4) (by omega), hP,
      List.nil_append]
  rw [hevs, hk, e1, e2]
  simp [List.append_assoc]

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- The tables' `219` words they send: the segment's words past the table sumcheck's. -/
def ysT : List E := S.xsT.drop (15 + 3 * S.nT)

/-- `KECCAK`'s row index at the table sumcheck's point. -/
noncomputable def rowI : E :=
  indexMle (S.H0.pts.reverse.take ((Tables.tableHeightsOf S.rowsN).getD 5 0))

theorem ysT_length (hbl : bytecode.length = 2 ^ 23) : S.ysT.length = 219 := by
  have := (S.H_run hbl).2.2.2
  simp only [ysT, List.length_drop]; omega

theorem claims_length (hbl : bytecode.length = 2 ^ 23) : S.claims.length = 226 := by
  rw [← List.length_map (f := (·.column)), S.claims_columns hbl]; decide +kernel

/-- **The honest claims' values**: the bus's four words, the tables' words with `KECCAK`'s row
index, the public input's two. -/
theorem claims_values (hbl : bytecode.length = 2 ^ 23) :
    S.claims.map (·.value) = S.H.xs4 ++ (S.ysT.take 166 ++ S.rowI :: S.ysT.drop 166) ++ S.H.pcW := by
  rw [S.claims_vals hbl, show S.H.evsT = Tables.vtFillRows S.rowI S.ysT from rfl,
    vtFillRows_flatten _ (S.ysT_length hbl)]

/-- **The sent claims**: all but claim `170`, `KECCAK`'s index column's. -/
theorem sent_eq (hbl : bytecode.length = 2 ^ 23) :
    Tables.sentClaims S.claims = S.claims.take 170 ++ S.claims.drop 171 := by
  have hc := S.claims_columns hbl
  obtain ⟨a1, a2, a3⟩ := vtAll_idx
  refine filter_skip _ _ 170 (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simpa using List.all_eq_true.1 a1 _ (col_take hc hx)
  · simpa using List.all_eq_true.1 a2 _ (col_mid hc hx)
  · simpa using List.all_eq_true.1 a3 _ (col_drop hc hx)

/-- **The sent claims' values**: the bus's four, the tables' `219` words, the public input's
two. -/
theorem sent_values (hbl : bytecode.length = 2 ^ 23) :
    (Tables.sentClaims S.claims).map (·.value) = S.H.xs4 ++ S.ysT ++ S.H.pcW := by
  have h4 : S.H.xs4.length = 4 := (S.H_run hbl).1.hx4
  have hy := S.ysT_length hbl
  rw [S.sent_eq hbl, List.map_append, List.map_take, List.map_drop, S.claims_values hbl]
  generalize S.H.xs4 = a at h4
  generalize S.ysT = ys at hy
  rw [show a ++ (ys.take 166 ++ S.rowI :: ys.drop 166) ++ S.H.pcW =
      (a ++ ys.take 166) ++ (S.rowI :: (ys.drop 166 ++ S.H.pcW)) by simp,
    List.take_left' (by simp [h4]; omega),
    show 171 = (a ++ ys.take 166).length + 1 by simp [h4]; omega, ← List.drop_drop, List.drop_left]
  simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc]
  rw [← List.append_assoc (ys.take 166), List.take_append_drop]

/-- **The `KECCAK` virtual claims** are claims `106 .. 209`. -/
theorem virt_eq (hbl : bytecode.length = 2 ^ 23) : keccakVirt S.claims = (S.claims.drop 106).take 104 := by
  have hc := S.claims_columns hbl
  obtain ⟨a1, a2, a3⟩ := vtAll_virt
  refine filter_mid _ _ 106 104 (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simpa using List.all_eq_true.1 a1 _ (col_take hc hx)
  · simpa using List.all_eq_true.1 a2 _ (col_mid hc hx)
  · simpa using List.all_eq_true.1 a3 _ (col_drop hc hx)

/-- The `KECCAK` table's height. -/
theorem τ_eq : S.τ = S.hs.getD 5 0 := by
  show S.layout.tableLogHeights.getD opKeccak 0 = _
  rw [S.hlayout]; rfl

/-- **The shift's point**: `chi` cut to the `KECCAK` table's height. -/
theorem shiftIn_point (hbl : bytecode.length = 2 ^ 23) :
    (shiftIn S.claims).1 = S.H.chiW.take S.τ := by
  have hl := S.claims_length hbl
  have hd : S.claims.drop 106 = S.claims[106] :: S.claims.drop 107 := by
    rw [List.drop_eq_getElem_cons (by omega)]
  have hp0 : S.claims.map (·.point) = (List.range 226).map S.H.ptsP :=
    Tables.VtHonest.vtH_ptsP (S.H_run hbl).1 S.hrowsL hbl
  have hp : S.claims[106].point = S.H.ptsP 106 := by
    have := List.getElem_of_eq hp0 (i := 106) (by simp; omega)
    simpa using this
  show ((keccakVirt S.claims).headD default).point = _
  rw [S.virt_eq hbl, hd, List.take_succ_cons, List.headD_cons, hp, Tables.VtHonest.ptsP]
  simp only [show ¬ (106 < 3) by omega, show (106 : ℕ) ≠ 3 by omega, show 106 < 224 by omega,
    ↓reduceIte, show 106 - 4 = 102 from rfl, vsEvTab_102, S.τ_eq]
  rfl

/-- The `KECCAK` virtual claims' values: the tables' words from `102`, the row index at `64`. -/
theorem virt_value (hbl : bytecode.length = 2 ^ 23) {j : ℕ} (hj : j < 104) (h64 : j ≠ 64) :
    ((keccakVirt S.claims).map (·.value)).getD j 0 =
      S.ysT.getD (if j < 64 then 102 + j else 101 + j) 0 := by
  have h4 : S.H.xs4.length = 4 := (S.H_run hbl).1.hx4
  have hy := S.ysT_length hbl
  have e : ((keccakVirt S.claims).map (·.value)).getD j 0 = (S.claims.map (·.value)).getD (106 + j) 0 := by
    rw [S.virt_eq hbl, List.map_take, List.map_drop]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
  rw [e, S.claims_values hbl]
  generalize S.H.xs4 = a at h4
  generalize S.ysT = ys at hy
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), h4,
    List.getD_append _ _ _ _ (by simp; omega)]
  split_ifs with hlt
  · rw [List.getD_append _ _ _ _ (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 106 + j - 4 = 102 + j by omega]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_take, show min 166 ys.length = 166 by omega,
      show 106 + j - 4 - 166 = (101 + j - 166) + 1 by omega, List.getD_cons_succ]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show 166 + (101 + j - 166) = 101 + j by omega]

/-- **The shift's words**: the output, previous and input words are the tables' `103` words
from `102`. -/
theorem shiftIn_words (hbl : bytecode.length = 2 ^ 23) :
    (shiftIn S.claims).2.1 ++ (shiftIn S.claims).2.2.2 ++ (shiftIn S.claims).2.2.1 =
      (S.ysT.drop 102).take 103 := by
  obtain ⟨c1, c2, c3⟩ := shiftWord_counts
  obtain ⟨k1, k2, k3⟩ := Claims.keccakVirtual_cols
  have hy := S.ysT_length hbl
  have V := fun j hj h64 ↦ S.virt_value hbl (j := j) hj h64
  apply List.ext_getElem (by simp [shiftIn, c1, c2, c3]; omega)
  intro k h1 h2
  simp only [List.length_append, shiftIn, List.length_map, List.length_range, c1, c2, c3] at h1
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem S.ysT 0 (by omega)]
  simp only [shiftIn]
  by_cases ha : k < 35
  · rw [List.getElem_append_left (by simp [c1, c2]; omega), List.getElem_append_left (by simp [c1]; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [V k (by omega) (by omega)]; exact congrArg (S.ysT.getD · 0) (by split_ifs <;> omega)
  by_cases hb : k < 64
  · rw [List.getElem_append_left (by simp [c1, c2]; omega), List.getElem_append_right (by simp [c1]; omega)]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, c1, k1, k2]
    rw [V _ (by omega) (by omega)]; exact congrArg (S.ysT.getD · 0) (by split_ifs <;> omega)
  · rw [List.getElem_append_right (by simp [c1, c2]; omega)]
    simp only [List.getElem_map, List.getElem_range, List.length_append, List.length_map,
      List.length_range, c1, c2, k1, k3]
    rw [V _ (by omega) (by omega)]; exact congrArg (S.ysT.getD · 0) (by split_ifs <;> omega)

variable (b : ℕ)

/-- `chi` cut to the shift's point. -/
theorem sub_shiftPoint (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (vb (bases b (vsSizes)) 9, (shiftIn S.claims).1) := by
  rw [S.shiftIn_point hbl]
  exact subOf_take (S.sub_own b (i := 9) (by norm_num)) _

/-- The shift's words at `col_eval_words·g^102`. -/
theorem sub_shiftWords (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (S.cL (bases b (vsSizes)),
      (shiftIn S.claims).2.1 ++ (shiftIn S.claims).2.2.2 ++ (shiftIn S.claims).2.2.1) := by
  have hxl := (S.H_run hbl).2.2.2
  rw [S.shiftIn_words hbl, ysT, List.drop_drop]
  have h := subOf_sub (S.sub_xsT b hbl) (15 + 3 * S.nT + 102) ((S.xsT.drop (15 + 3 * S.nT + 102)).take 103)
    (by simp; omega) (by simp)
  rwa [show S.cT (bases b (vsSizes)) + (15 + 3 * S.nT + 102) = S.cL (bases b (vsSizes)) by
    unfold ChildSegs.cL ChildSegs.cE
    rw [show (guest_const% KECCAK_OUT_POOL : ℕ) - Tables.nBusClaims = 102 from rfl,
      show Tables.nColEvals = 219 from rfl]
    omega] at h

end ChildSegs

/-- **The callees but `verify_tables` and the terminal read the caller's words and the own
buffers.** -/
theorem kid_lin_sub {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (b : ℕ) {sqE : ℕ} {Lin : Main.Layout}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (tk : ℕ → E) {j : ℕ} (hj : j < 15) (h9 : j ≠ 9)
    (h14 : j ≠ 14) (pv : List (List E × Main.Layout)) :
    ∀ q ∈ ((S.kids (bases b (vsSizes)) sqE tk (S.honQ (bases b (vsSizes)) sqE tk)).getD j noKid pv).Lin,
      SubOf Lin q ∨ SubOf (bufL b (vsSizes) S.ownW) q := by
  have own : ∀ i < 18, SubOf (bufL b (vsSizes) S.ownW)
      (vb (bases b (vsSizes)) i, S.ownW.getD i []) := fun i hi ↦ S.sub_own b hi
  have hE : SubOf Lin (sqE, expTabAllWords) := subOf_self (hexp _ List.mem_cons_self)
  interval_cases j
  · intro q hq; simp [ChildSegs.kids] at hq
  · intro q hq; simp [ChildSegs.kids] at hq
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, log2Lin,
      List.mem_singleton] at hq
    subst hq; exact Or.inl (subOf_expTableWords hexp)
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, Tables.cpLin,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have := own 4 (by norm_num)
      rw [show S.ownW.getD 4 [] = vsKbW S.logMem S.hs from rfl, S.kbW_eq hbl] at this
      exact Or.inr this
    · have := subOf_exp hexp 0 Tables.gSquaresList (by simp [Tables.gSquaresList, winTabAt_eq, winTabBits])
        (by rw [show Tables.gSquaresList.length = 34 by simp [Tables.gSquaresList],
          expTableWords_sq])
      rw [Nat.add_zero] at this
      exact Or.inl this
    · exact Or.inl (subOf_exp hexp 178 Tables.rankKeysList
        (by simp [Tables.rankKeysList, winTabAt_eq, winTabBits, Tables.placeSizeBits])
        (by rw [show Tables.rankKeysList.length = 34 by simp [Tables.rankKeysList, Tables.placeSizeBits],
          expTableWords_rank]))
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, log2Lin,
      List.mem_singleton] at hq
    subst hq; exact Or.inl (subOf_expTableWords hexp)
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero,
      List.mem_singleton] at hq
    subst hq; exact Or.inr (own 6 (by norm_num))
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inr (S.sub_omWords b hbl)
    · exact Or.inr (own 7 (by norm_num))
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, vsExpLin,
      List.mem_singleton] at hq
    subst hq; exact Or.inl hE
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inr (S.sub_xsG b hbl)
    · exact Or.inr (own 5 (by norm_num))
  · exact absurd rfl h9
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (S.sub_xsSh b hbl)
    · exact Or.inr (S.sub_shiftPoint b hbl)
    · exact Or.inr (S.sub_shiftWords b hbl)
    · have h := subOf_take (own 14 (by norm_num)) S.sh.1.length
      rw [show S.ownW.getD 14 [] = S.rhoW from rfl, ChildSegs.rhoW, List.take_left] at h
      exact Or.inr h
    · exact Or.inr (own 15 (by norm_num))
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (S.sub_xsKk b hbl)
    · exact Or.inr (own 14 (by norm_num))
    · exact Or.inr (own 15 (by norm_num))
    · exact Or.inr (own 12 (by norm_num))
    · exact Or.inr (own 13 (by norm_num))
    · exact Or.inl (subOf_winTab hexp)
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inr (own 13 (by norm_num))
    · exact Or.inr (own 16 (by norm_num))
  · intro q hq
    simp only [ChildSegs.kids, ChildSegs.honQ, List.getD_cons_succ, List.getD_cons_zero,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inr (S.sub_xsW b hbl)
    · exact Or.inl hE
  · exact absurd rfl h14

end
end LeanVM.Guest.B1.VerifySub
