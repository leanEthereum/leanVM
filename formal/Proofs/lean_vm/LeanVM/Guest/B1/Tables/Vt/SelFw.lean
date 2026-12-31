/-
  LeanVM.Guest.B1.Tables.Vt.SelFw

  `verify_tables`' framework blocks' selectors on the push side (`block_selector`).
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Core.StmtsAppend
import LeanVM.Guest.B1.Tables.Vt.SelMath
public import LeanVM.Guest.B1.Tables.Vt.SharedT
public import LeanVM.Guest.B1.Tables.Vt.Sort
import LeanVM.Guest.B1.Tables.Vt.Shared
import LeanVM.Guest.B1.Selectors.BlockSelector
import LeanVM.Core.Value.FieldBits
public import LeanVM.Guest.B1.Tables.Vt.Pads
import Mathlib.Tactic.NormNum

/-!
# The framework blocks' selectors

The push side's framework blocks `0 .. 3` (state, public input, memory, bytecode) take their selector from
`block_selector` over `1 + ζ` and the index MLE's factors above their `κ` (`vtFwSelT`).
`vt_fwblock`: the block's eq weight is `eqAbove ⟨κ, offset⟩` at the bus point.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- `block_selector`'s 34 arms. -/
def vtBsNames : List FnId := (List.range 34).map (lName blockSelectorS)

/-- `index_mle`'s 34 arms. -/
def vtImNames : List FnId := (List.range 34).map (lName indexMleS)

/-- `2^34`'s word: the offset bits' buffer, `g^34` words. -/
abbrev vtW34 : E := word 17179869184 0

/-- A framework block's running sum and copy. -/
def vtFwTail (w : ℕ) : Option ℕ → List Stmt
  | none => [.atom (.copy (.n (w + 12)) (.n (w + 10)))]
  | some p => [.atom (.add (.n (w + 12)) (.n p) (.n (w + 10))),
      .atom (.copy (.n (w + 13)) (.n (w + 10)))]

/-- A framework block's selector statements, values from `w`, its `kappa_g` the variable `kv`. -/
def vtFwSelT (w b kv : ℕ) (prev : Option ℕ) : List Stmt :=
  [.atom (.mul (.n (val% «verify_tables» "g_bus_mu")) (.n w) (.n kv)), .atom (.const (.n (w + 1)) vtW33),
    .atom (.rangeCheck (.n w) (.n (w + 2)) (.n (w + 3)) (.n (w + 4)) (.n (w + 1))),
    .atom (.const (.n (w + 5)) vtW34), .atom (.hint (.allocDyn (.n (w + 6)) (.n (w + 5)))),
    .atom (.hint (.bitsExp (.n (vtBoffV b)) 34 (.heap (.n (w + 6)) 0 34))),
    .atom (.mul (.n (w + 7)) (.n (w + 6)) (.n kv)), .atom (.mul (.n (w + 8)) (.n (val% «verify_tables» "zeta1")) (.n kv)),
    .atom (.mul (.n (w + 9)) (.n (val% «verify_tables» "idxc_tab")) (.n kv)),
    .dispatch (.n w) vtBsNames [.n (w + 7), .n (w + 8), .n (w + 9)] [.n (w + 10), .n (w + 11)],
    .atom (.assertEq (.n (w + 11)) (.n (vtBoffV b)))] ⧺
  vtFwTail w prev

theorem vtFw0_check : stmtsEqb (vtFwSelT (val% «verify_tables» "sel_len_g@1") 0 (val% «verify_tables» "kb[0]") none)
    ((vtAt (pos% «verify_tables» "sel_len_g@1")).take (vtFwSelT (val% «verify_tables» "sel_len_g@1") 0 (val% «verify_tables» "kb[0]") none).length) = true := by
  decide +kernel

theorem vtFw1_check : stmtsEqb (vtFwSelT (val% «verify_tables» "sel_len_g@2") 1 (val% «verify_tables» "kappa_g@1") (some (val% «verify_tables» "eq_hi@1")))
    ((vtAt (pos% «verify_tables» "sel_len_g@2")).take (vtFwSelT (val% «verify_tables» "sel_len_g@2") 1 (val% «verify_tables» "kappa_g@1") (some (val% «verify_tables» "eq_hi@1"))).length) = true := by
  decide +kernel

theorem vtFw2_check : stmtsEqb (vtFwSelT (val% «verify_tables» "sel_len_g@4") 2 (val% «verify_tables» "kb[1]") (some (val% «verify_tables» "selector_sum@1")))
    ((vtAt (pos% «verify_tables» "sel_len_g@4")).take (vtFwSelT (val% «verify_tables» "sel_len_g@4") 2 (val% «verify_tables» "kb[1]") (some (val% «verify_tables» "selector_sum@1"))).length) = true := by
  decide +kernel

theorem vtFw3_check : stmtsEqb (vtFwSelT (val% «verify_tables» "sel_len_g@3") 3 (val% «verify_tables» "kappa_g@2") (some (val% «verify_tables» "sel_len_g@4" + 12)))
    ((vtAt (pos% «verify_tables» "sel_len_g@3")).take (vtFwSelT (val% «verify_tables» "sel_len_g@3") 3 (val% «verify_tables» "kappa_g@2") (some (val% «verify_tables» "sel_len_g@4" + 12))).length) = true := by
  decide +kernel

/-- Block `1`'s `kappa_g = kb[0]·g^1` (the public input's). -/
theorem vt_fw1_kappa {rd : Reader} {σ : Val} (h : VtH rd σ) :
    σ (.n (val% «verify_tables» "kappa_g@1")) = σ (.n (val% «verify_tables» "kb[0]")) * gen ^ 1 := by
  have c := h.atomAt (pos% «verify_tables» "kappa_g@1~0") (.const (.n (val% «verify_tables» "kappa_g@1~0")) (word 2 0)) (by decide +kernel)
  have m := h.atomAt (pos% «verify_tables» "kappa_g@1") (.mul (.n (val% «verify_tables» "kappa_g@1")) (.n (val% «verify_tables» "kb[0]")) (.n (val% «verify_tables» "kappa_g@1~0"))) (by decide +kernel)
  simp only [Atom.Holds] at c m
  rw [m, c, show (2 : ℕ) = 2 ^ 1 by norm_num, word_two_pow (by norm_num)]

/-- Block `3`'s `kappa_g = kb[0]·g^19` (the bytecode's). -/
theorem vt_fw3_kappa {rd : Reader} {σ : Val} (h : VtH rd σ) :
    σ (.n (val% «verify_tables» "kappa_g@2")) = σ (.n (val% «verify_tables» "kb[0]")) * gen ^ 19 := by
  have c := h.atomAt (pos% «verify_tables» "kappa_g@2~0") (.const (.n (val% «verify_tables» "kappa_g@2~0")) (word 524288 0)) (by decide +kernel)
  have m := h.atomAt (pos% «verify_tables» "kappa_g@2") (.mul (.n (val% «verify_tables» "kappa_g@2")) (.n (val% «verify_tables» "kb[0]")) (.n (val% «verify_tables» "kappa_g@2~0"))) (by decide +kernel)
  simp only [Atom.Holds] at c m
  rw [m, c, show (524288 : ℕ) = 2 ^ 19 by norm_num, word_two_pow (by norm_num)]

theorem vt_eq_plusOne {bs : List Bool} {zs : List E} :
    ((List.zip bs (zs.map (1 + ·))).map fun p ↦ bitE p.1 + p.2).prod = bitsEq bs zs (zs.map (1 + ·)) := by
  induction bs generalizing zs with
  | nil => rfl
  | cons b bs ih =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      simp only [List.map_cons, List.zip_cons_cons, List.prod_cons, bitsEq] at ih ⊢
      rw [ih]
      congr 1
      cases b
      · simp [bitE]
      · simp only [bitE, ↓reduceIte]; rw [← add_assoc, e_add_self, zero_add]

section
variable {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ)
include hμ

/-- **A framework block's selector.** -/
theorem vt_fwblock {rd : Reader} (hrd : rd = Lm.read) {σ : Val} (h : VtH rd σ)
    {w b kv pos : ℕ} {prev : Option ℕ}
    (hcheck : stmtsEqb (vtFwSelT w b kv prev) ((vtAt pos).take (vtFwSelT w b kv prev).length) =
      true) {point : List E} (hmu : σ (.n (val% «verify_tables» "g_bus_mu")) = gen ^ point.length) (hml : point.length < 33)
    (hz1 : ReadsAt rd (σ (.n (val% «verify_tables» "zeta1"))) (point.map (1 + ·)))
    (hidxc : ∀ t < 34, LoadHolds rd (σ (.n (val% «verify_tables» "idxc_tab"))) t (1 + gen ^ 2 ^ t))
    {κ : ℕ} (hκ : σ (.n kv) = gen ^ κ) (hκb : κ < 34)
    {off : ℕ} (hoff : σ (.n (vtBoffV b)) = gen ^ off) (hob : off < 2 ^ 62) :
    κ ≤ point.length ∧ σ (.n (w + 10)) = Placement.eqAbove ⟨κ, off⟩ point ∧
      σ (.n (if prev.isNone then w + 12 else w + 13)) = σ (.n (w + 10)) ∧
      σ (.n (if prev.isNone then w + 10 else w + 12)) =
        (match prev with | none => 0 | some p => σ (.n p)) + σ (.n (w + 10)) := by
  obtain ⟨k, hs⟩ := h.sliceAt pos _ hcheck
  simp only [vtFwSelT, List.cons_append, Stmt.HoldsList, Stmt.Holds, List.map_cons,
    List.map_nil] at hs
  obtain ⟨m8, c9, rc8, -, -, -, m13, m14, m15, hdisp, q, hr⟩ := hs
  simp only [Atom.Holds] at m8 c9 m13 m14 m15 q
  obtain ⟨d, hd, hdv⟩ := vt_rc hμ Lm hrd (K := 34) (by omega) (by norm_num)
    (by rw [c9]; exact vt_word_g33) rc8
  rw [hmu, hdv, hκ, ← pow_add] at m8
  have hpl := gen_pow_inj (by omega) (by omega) m8
  obtain ⟨j, hj, hjv, hrel⟩ := hdisp
  have hj34 : j < 34 := by simpa [vtBsNames] using hj
  rw [hdv, ← gen_pow_eq_ofK] at hjv
  have hjd : d = j := gen_pow_inj (by omega) (by omega) hjv
  subst hjd
  simp only [vtBsNames, List.getElem_map, List.getElem_range] at hrel
  have hb := block_selector_sound hj34 hrel
  simp only [BlockSelOut] at hb
  obtain ⟨bs, zs1, cs, hbl, hz1l, hcl, -, hrz1, hrc, he, hg⟩ := hb
  rw [m14, hκ] at hrz1
  rw [m15, hκ] at hrc
  have ez1 : zs1 = (point.map (1 + ·)).drop κ :=
    tbReadsAt_unique hrz1 (tbReadsAt_drop hz1 κ) (by simp; omega)
  have hidl : ReadsAt rd (σ (.n (val% «verify_tables» "idxc_tab"))) vtIdxcList := fun t ht => by
    simp only [vtIdxcList, List.length_map, List.length_range] at ht
    simp only [vtIdxcList, List.getElem_map, List.getElem_range]
    exact hidxc t ht
  have ec : cs = (vtIdxcList.drop κ).take d :=
    tbReadsAt_unique hrc (tbReadsAt_take (tbReadsAt_drop hidl κ) d)
      (by simp [vtIdxcList]; omega)
  rw [ec, vt_idxcProd hbl (by omega)] at hg
  have hoff' : gen ^ (2 ^ κ * vtBitsV bs d) = gen ^ off := by
    rw [← hoff, ← e_add_eq_zero_iff.mp q, hg]
  have e := vt_offset_bits (by omega) hob hoff'
  rw [ez1, ← List.map_drop, vt_eq_plusOne, List.map_drop, vt_eqAbove hbl (by omega), ← e] at he
  refine ⟨by omega, he, ?_, ?_⟩
  · cases prev with
    | none => exact hr.1
    | some p => exact hr.2.1
  · cases prev with
    | none => simp
    | some p => exact hr.1

end

end
end LeanVM.Guest.B1.Tables
