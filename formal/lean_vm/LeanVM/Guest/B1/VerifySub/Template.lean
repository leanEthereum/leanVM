/-
  LeanVM.Guest.B1.VerifySub.Template

  `verify_sub`'s body as a template, section by section.
-/

module

public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
public import LeanVM.Guest.B1.Tables.InterfaceP
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Bits.GrindFwd
public import LeanVM.Guest.B1.Common.Atoms
public import Mathlib.Tactic.Continuity
import LeanVM.Guest.B1.Bits.GrindData
public import LeanVM.Guest.B1.VerifySub.Sizes
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.B1.Sig.Frame
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `grind_check` inlined, its tables folded into the reads

Where the tables are a constant `t·g^off` (`verify_sub`'s `g_squares·g^WIN_TAB_AT`), the compiler multiplies each window into `t` and reads at offset `off`: `gcInlineOT b o off w t` is `gcInlineT b o w t` with its table reads at `off`. Its blocks (`holds_gcInlineOT`) are the plain ones on the valuation with `t` and the table reads' pointers times `g^off` (`gcShift`), so soundness (`gcInlineO_sound`) and completeness (`gcInlineO_complete_of`) follow from `Bits/Grind`'s with the tables at `t·g^off`. The expansion is `Bits/GrindFwd`'s, where a caller's evaluated valuation holds `gcVals` at `t` on its own values (`gcInlineO_vals_of_good`); so it holds there (`gcInlineO_holds_of_good`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-! ## Its blocks -/

/-- `GcIterOk`, the table read at `off`. -/
def GcIterOkO (rd : Reader) (off : ℕ) (σ : Val) (W i : ℕ) : Prop :=
  σ (.n (W + 9 * i)) = wBound 11 ∧
    (LoadHolds rd (σ (.n (W + 2 - i))) 0 (σ (.n (W + 9 * i + 2))) ∧
      σ (.n (W + 9 * i)) = σ (.n (W + 2 - i)) * σ (.n (W + 9 * i + 1)) ∧
      LoadHolds rd (σ (.n (W + 9 * i + 1))) 0 (σ (.n (W + 9 * i + 3)))) ∧
    σ (.n (W + 9 * i + 4)) = word 2048 0 ∧
    σ (.n (W + 9 * i + 5)) = σ (.n (W + 9 * i - 1)) * σ (.n (W + 9 * i + 4)) ∧
    σ (.n (W + 9 * i + 6)) = σ (.n 1) * σ (.n (W + 2 - i)) ∧
    LoadHolds rd (σ (.n (W + 9 * i + 6))) off (σ (.n (W + 9 * i + 7))) ∧
    σ (.n (W + 9 * i + 8)) = σ (.n (W + 9 * i + 5)) + σ (.n (W + 9 * i + 7))

/-- `GcHeadOk`, the table read at `off`. -/
def GcHeadOkO (rd : Reader) (off : ℕ) (σ : Val) (W T : ℕ) : Prop :=
  σ (.n (W + 3)) = wBound T ∧
    (LoadHolds rd (σ (.n (W + 2))) 0 (σ (.n (W + 5))) ∧
      σ (.n (W + 3)) = σ (.n (W + 2)) * σ (.n (W + 4)) ∧
      LoadHolds rd (σ (.n (W + 4))) 0 (σ (.n (W + 6)))) ∧
    σ (.n (W + 7)) = σ (.n 1) * σ (.n (W + 2)) ∧
    LoadHolds rd (σ (.n (W + 7))) off (σ (.n (W + 8)))

theorem holds_gcIterAtO {C : CallRel} {rd : Reader} {σ : Val} (W i off : ℕ) (next : Prop)
    (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (gcIterAtO W i off) next kret ↔ GcIterOkO rd off σ W i ∧ next := by
  simp only [gcIterAtO, GcIterOkO, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_assoc]

theorem holds_gcPreO {C : CallRel} {rd : Reader} {σ : Val} (b off : ℕ) (next : Prop)
    (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (gcPreO b off) next kret ↔
      GcHeadOkO rd off σ (gcW b) (gcTop b) ∧
        (∀ i < gcW b, GcIterOkO rd off σ (gcW b) (i + 1)) ∧ GcTailOk σ (gcW b) b ∧ next := by
  rw [gcPreO, holdsList_append, holdsList_append,
    holdsList_range_flatten _ _ (fun i => rfl)]
  simp only [gcHeadO, gcTailPre, GcHeadOkO, GcTailOk, holds_gcIterAtO, Stmt.HoldsList, Stmt.Holds,
    Atom.Holds, true_and, and_true, and_assoc]

/-! ## The shift to the plain blocks -/

/-- The tables' value and the table reads' pointers, which the shift multiplies by `g^off`. -/
def GcPtrIdx (W k : ℕ) : Prop := k = 1 ∨ k = W + 7 ∨ ∃ i, 1 ≤ i ∧ i ≤ W ∧ k = W + 9 * i + 6

open Classical in
/-- The valuation with the tables and the table reads' pointers times `g^off`. -/
noncomputable def gcShift (W off : ℕ) (τ : Val) : Val := fun v =>
  if GcPtrIdx W v.idx then τ v * gen ^ off else τ v

variable {W off : ℕ} {τ : Val}

/-- Discharges `¬ GcPtrIdx W k` for a `k` that is none of the pointers. -/
local macro "gc_np" : tactic => `(tactic| (rintro (h | h | ⟨_, _, _, h⟩) <;> omega))

theorem gcShift_of {k : ℕ} (h : GcPtrIdx W k) : gcShift W off τ (.n k) = τ (.n k) * gen ^ off := by
  unfold gcShift; rw [ite_eq_left h]

theorem gcShift_not {k : ℕ} (h : ¬ GcPtrIdx W k) : gcShift W off τ (.n k) = τ (.n k) := by
  unfold gcShift; rw [ite_eq_right h]

theorem gcMulShift_iff {a b c : E} : a * gen ^ off = b * gen ^ off * c ↔ a = b * c := by
  rw [mul_right_comm b, mul_left_inj' (pow_ne_zero _ gen_ne_zero)]

theorem gcLoadShift_iff {rd : Reader} {p v : E} : LoadHolds rd (p * gen ^ off) 0 v ↔ LoadHolds rd p off v := by
  rw [loadHolds_mul_gen_pow, Nat.add_zero]

theorem gcHeadOkO_iff {rd : Reader} {T : ℕ} : GcHeadOkO rd off τ W T ↔ GcHeadOk rd (gcShift W off τ) W T := by
  unfold GcHeadOkO GcHeadOk
  rw [gcShift_not (k := W + 3) (by gc_np),
    gcShift_not (k := W + 2) (by gc_np),
    gcShift_not (k := W + 4) (by gc_np),
    gcShift_not (k := W + 5) (by gc_np),
    gcShift_not (k := W + 6) (by gc_np),
    gcShift_not (k := W + 8) (by gc_np),
    gcShift_of (k := W + 7) (Or.inr (Or.inl rfl)), gcShift_of (k := 1) (Or.inl rfl),
    gcMulShift_iff, gcLoadShift_iff]

theorem gcIterOkO_iff {rd : Reader} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ W) :
    GcIterOkO rd off τ W i ↔ GcIterOk rd (gcShift W off τ) W i := by
  unfold GcIterOkO GcIterOk
  rw [gcShift_not (k := W + 9 * i) (by gc_np),
    gcShift_not (k := W + 2 - i) (by gc_np),
    gcShift_not (k := W + 9 * i + 1) (by gc_np),
    gcShift_not (k := W + 9 * i + 2) (by gc_np),
    gcShift_not (k := W + 9 * i + 3) (by gc_np),
    gcShift_not (k := W + 9 * i + 4) (by gc_np),
    gcShift_not (k := W + 9 * i + 5) (by gc_np),
    gcShift_not (k := W + 9 * i - 1) (by gc_np),
    gcShift_not (k := W + 9 * i + 7) (by gc_np),
    gcShift_not (k := W + 9 * i + 8) (by gc_np),
    gcShift_of (k := W + 9 * i + 6) (Or.inr (Or.inr ⟨i, h1, h2, rfl⟩)), gcShift_of (k := 1) (Or.inl rfl),
    gcMulShift_iff, gcLoadShift_iff]

theorem gcTailOk_shift {b : ℕ} (hW : W = gcW b) : GcTailOk τ W b ↔ GcTailOk (gcShift W off τ) W b := by
  unfold GcTailOk
  rw [gcShift_not (k := 0) (by gc_np),
    gcShift_not (k := 10 * W + 8) (by gc_np),
    gcShift_not (k := 10 * W + 9) (by gc_np),
    gcShift_not (k := 10 * W + 10) (by gc_np),
    gcShift_not (k := 10 * W + 11) (by gc_np),
    gcShift_not (k := 10 * W + 12) (by gc_np),
    gcShift_not (k := 10 * W + 13) (by gc_np),
    gcShift_not (k := 10 * W + 14) (by gc_np),
    gcShift_not (k := 10 * W + 15) (by gc_np)]

/-- **Inlined, its reads at `off`**: the plain blocks on the shifted valuation. -/
theorem holds_gcInlineOT {C : CallRel} {rd : Reader} {σ : Val} (b o off : ℕ) (w tabs : V) (next : Prop)
    (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (gcInlineOT b o off w tabs) next kret ↔
      GcHeadOk rd (gcShift (gcW b) off (σ ∘ gcRen o w tabs)) (gcW b) (gcTop b) ∧
        (∀ i < gcW b, GcIterOk rd (gcShift (gcW b) off (σ ∘ gcRen o w tabs)) (gcW b) (i + 1)) ∧
          GcTailOk (gcShift (gcW b) off (σ ∘ gcRen o w tabs)) (gcW b) b ∧ next := by
  rw [gcInlineOT, Stmt.holdsList_rename, holds_gcPreO, gcHeadOkO_iff, gcTailOk_shift rfl]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact forall_congr' fun i ↦ imp_congr_right fun hi ↦ gcIterOkO_iff (by omega) (by omega)

/-- **Inlined, its reads at `off`, sound**: on a reader of a memory image of `2^κ ≥ 2^11` words
holding the windows at `t·g^off`, the word passes the proof of work. -/
theorem gcInlineO_sound {C : CallRel} {κ : ℕ} (hκ : κ ≤ 32) (hκ11 : 11 ≤ κ) (L : MemoryImage κ)
    {rd : Reader} (hrd : rd.read = L.read)
    {σ : Val} {b o off : ℕ} (hb : b ∈ grindBitsDeployed) {w tabs : V}
    (ht : WinTabs rd (σ tabs * gen ^ off)) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (gcInlineOT b o off w tabs) next kret) :
    ((σ w).limb 0).lane.toNat % 2 ^ b = 0 ∧ next := by
  obtain ⟨hh, hi, htl, hn⟩ := (holds_gcInlineOT b o off w tabs next kret).mp h
  have h0 : gcShift (gcW b) off (σ ∘ gcRen o w tabs) (.n 0) = σ w :=
    gcShift_not (by gc_np)
  have h1 : gcShift (gcW b) off (σ ∘ gcRen o w tabs) (.n 1) = σ tabs * gen ^ off :=
    gcShift_of (Or.inl rfl)
  have := gc_sound hκ hκ11 L hrd (gc_shape b hb) (by rw [h1]; exact ht) hh hi htl
  rw [h0] at this
  exact ⟨this, hn⟩

/-! ## Completeness -/

theorem gcIterVal_tabs {rd : Reader} {b : ℕ} {w t t' : E} {i r : ℕ} (h9 : r < 9) (hr : r ≠ 6) :
    gcIterVal rd b w t i r = gcIterVal rd b w t' i r := by
  interval_cases r
  all_goals first | exact absurd rfl hr | simp only [gcIterVal]

/-- The honest values read the tables only at `1` and the table reads' pointers. -/
theorem gcVals_tabs {rd : Reader} {b : ℕ} {w t t' : E} {k : ℕ} (h : ¬ GcPtrIdx (gcW b) k) :
    gcVals rd b w t k = gcVals rd b w t' k := by
  unfold gcVals
  refine ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ?_
  refine ite_congr rfl (fun c ↦ absurd (Or.inl c) h) fun _ ↦ ?_
  refine ite_congr rfl (fun _ ↦ rfl) fun n2 ↦ ?_
  refine ite_congr rfl (fun _ ↦ rfl) fun n3 ↦ ?_
  refine ite_congr rfl (fun _ ↦ rfl) fun n4 ↦ ?_
  refine ite_congr rfl (fun _ ↦ rfl) fun n5 ↦ ?_
  refine ite_congr rfl (fun _ ↦ rfl) fun n6 ↦ ?_
  refine ite_congr rfl (fun _ ↦ rfl) fun n7 ↦ ?_
  refine ite_congr rfl (fun c ↦ absurd (Or.inr (Or.inl c)) h) fun n8 ↦ ?_
  refine ite_congr rfl (fun _ ↦ rfl) fun n9 ↦ ?_
  refine ite_congr rfl (fun c ↦ gcIterVal_tabs (Nat.mod_lt _ (by norm_num)) fun h6 ↦ h (Or.inr (Or.inr
    ⟨(k - gcW b) / 9, by omega, by omega, by omega⟩))) fun _ ↦ rfl

theorem gcVals_shift {rd : Reader} {b off : ℕ} {w t : E} (k : ℕ) (hk : k < gcLen b) :
    gcShift (gcW b) off (fun v ↦ gcVals rd b w t v.idx) (.n k) = gcVals rd b w (t * gen ^ off) k := by
  by_cases h : GcPtrIdx (gcW b) k
  · rw [gcShift_of h]
    show gcVals rd b w t k * gen ^ off = _
    rcases h with rfl | rfl | ⟨i, h1, h2, rfl⟩
    · unfold gcVals; simp
    · rw [gv_top_ptr, gv_top_ptr]
      ring
    · rw [gv_iter h1 h2 (by omega), gv_iter h1 h2 (by omega)]
      show t * gen ^ _ * gen ^ off = t * gen ^ off * gen ^ _
      ring
  · rw [gcShift_not h]; exact gcVals_tabs h

/-- **Inlined, its reads at `off`, complete** wherever the windows' range checks pass: on a
valuation holding the honest values (`gcVals` at the tables `t`) on its own values, the windows at
`t·g^off`. -/
theorem gcInlineO_complete_of {C : CallRel} {rd : Reader}
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    {b o off : ℕ} (hb : b ∈ grindBitsDeployed) {w tabs : V} {σ : Val}
    (ht : WinTabs rd (σ tabs * gen ^ off))
    (hlow : ((σ w).limb 0).lane.toNat % 2 ^ b = 0)
    (hσ : ∀ k, 2 ≤ k → k < gcLen b → σ (.n (o + k - 2)) = gcVals rd b (σ w) (σ tabs) k)
    {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList C rd σ (gcInlineOT b o off w tabs) next kret := by
  have hτ : ∀ k < gcLen b, (σ ∘ gcRen o w tabs) (.n k) = gcVals rd b (σ w) (σ tabs) k := gcRen_vals hσ
  -- the shifted valuation is the honest one at `t·g^off` on the expansion's values
  have hv : ∀ v ∈ Stmt.valsList (gcPre b), gcShift (gcW b) off (σ ∘ gcRen o w tabs) v =
      gcVals rd b (σ w) (σ tabs * gen ^ off) v.idx := by
    intro v hv
    obtain ⟨hve, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp (gcPre_vals b hb) v hv)
    rw [hve]
    by_cases h : GcPtrIdx (gcW b) v.idx
    · rw [gcShift_of h, hτ _ hlt, ← gcVals_shift (off := off) _ hlt, gcShift_of h]
    · rw [gcShift_not h, hτ _ hlt, gcVals_tabs h]
  have H : Stmt.HoldsList C rd (fun v ↦ gcVals rd b (σ w) (σ tabs * gen ^ off) v.idx) (gcPre b) next kret := by
    rw [holds_gcPre]
    obtain ⟨hh, hi, htl⟩ := gc_complete_of hrc (gc_shape b hb) (gcW_pos b hb) ht hlow
    exact ⟨hh, hi, htl, hn⟩
  rw [← Sig.holdsList_congr (gcPre b) hv next kret, holds_gcPre] at H
  rw [holds_gcInlineOT]
  exact H

/-! ## Its statements -/

/-- **The expansion is atoms.** -/
theorem gcInlineOT_atoms (b o off : ℕ) (w tabs : V) : AllAtoms (gcInlineOT b o off w tabs) := by
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := renameList_mem_inv hs
  simp only [gcPreO, gcHeadO, gcIterAtO, gcTailPre, List.mem_append, List.mem_flatten, List.mem_map,
    List.mem_range] at hs0
  rcases hs0 with (hs0 | ⟨l, ⟨i, hi, rfl⟩, hs0⟩) | hs0
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
    rcases hs0 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
    rcases hs0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
    rcases hs0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-! ## On a caller's evaluated valuation -/

variable {rd : Reader} {S : List Atom} {wo : ℕ → E} {σ : Val}

/-- **Inlined, its reads at `off`, evaluated, holds**: on the caller's evaluated valuation, the word
passing the proof of work. -/
theorem gcInlineO_holds_of_good {C : CallRel} {b o off : ℕ} (hb : b ∈ grindBitsDeployed) {w tabs : V}
    (hwo : w.idx < o) (hto : tabs.idx < o)
    (hg : ∀ s ∈ gcInlineOT b o off w tabs, GoodS rd S wo σ s)
    (hS : ∀ a ∈ S, loadInto o (o + (gcLen b - 2)) a = false)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ tabs * gen ^ off))
    (hwin : ∀ j ≤ gcW b, wo (o + j) = gcWin b (σ w) j)
    (hlow : ((σ w).limb 0).lane.toNat % 2 ^ b = 0) {next : Prop} (hn : next)
    {kret : List E → Prop} : Stmt.HoldsList C rd σ (gcInlineOT b o off w tabs) next kret :=
  gcInlineO_complete_of hrc hb ht hlow
    (gcInlineO_vals_of_good hb hwo hto hg hS hrc ht hwin) hn

end
end LeanVM.Guest.B1


/-!
# `verify_sub` as a template

The sections, in order (G = `lean_ethereum.py`), on raw value numbers (the parameters `0 .. 5`:
`pi_0`, `pi_1`, `iv_0`, `iv_1`, `g_squares`, `defer_out`):

* `vsHeadT`: the pool (`6`), the padding run (`7 .. 9`), the seed's permutation (`keccak_cells`,
  its token `12`), the stream (`13`), `table_rows` (`14`);
* `vsReadsT`: the nine announced words (`fs_next`, word `k` at `vsRB k`), the row counts stored in
  `table_rows`, a permutation after each four;
* `vsSizesT`: the rate and the memory's log-size as `g`-powers, their range checks, `dims_g`
  (`55`), `kb` in the frame (`68 .. 76`) and `kappa_base` (`67`);
* `vsPushT`: the push blocks' total `g_squares[kb[src]·g^adj]` (`231`), the bus depth `g^μ`
  (`232`), `zeta` (`233`);
* `vsRootsT`: the root's two words read (`234`, `237`);
* `vsPlaceT`: `certify_placement` (`240`, `241`), the stack's log `g^m` (`242`) and
  `size_sel = g^(m - 20)` (`244`) range-checked;
* `vsOodT`: the out-of-domain grind's nonce absorbed with the last announced word and the root,
  its permutation, the grind (inlined, `gcInlineOT`), the point (`squeeze_point_from`, at
  `ood_z = 309`), its value (`311`) and the bus grind's nonce (`opening_message`, `314 .. 317`);
* `vsBusGrindT`: the bus grind, dispatched on `μ - 20`;
* `vsFpwT`: the sixteen slot weights (`fp_w = 327`), then `β` (`373`);
* `vsCallsT`: `verify_bus_gkr`, `idx_tab` (`382`), `verify_tables`, `verify_shift`, `verify_keccak`;
* `vsMapsT`: the ring map's sixteen challenges after a grind (inlined), stored in
  `map_challenges` (`563`);
* `vsCtabT`: their Frobenius coefficients `c_table` (`564`), and `ring_switch_target` (`1077`);
* `vsLamT`: the batching challenge (`1078`) and the target: the `147` sent claims but the output
  words and the previous lanes, read from `claim_pool` and `col_eval_words`, the Keccak
  reduction's claim and the out-of-domain value last (`1674`);
* `vsTailT`: the dispatch to `open_stacked` on the stack's size, the terminal, the deferred claim.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Atoms on numbered values -/

/-- `d = p[off]`. -/
def vsLd (d p off : ℕ) : Stmt := .atom (.load (.n d) (.n p) off)

/-- `d = c`. -/
def vsConst (d : ℕ) (c : E) : Stmt := .atom (.const (.n d) c)

/-- `d = a · b`. -/
def vsMul (d a b : ℕ) : Stmt := .atom (.mul (.n d) (.n a) (.n b))

/-- `d = a + b`. -/
def vsAdd (d a b : ℕ) : Stmt := .atom (.add (.n d) (.n a) (.n b))

/-- `d = s`. -/
def vsCopy (d s : ℕ) : Stmt := .atom (.copy (.n d) (.n s))

/-- A fresh buffer of `n` words at `d`. -/
def vsAlloc (d n : ℕ) : Stmt := .atom (.hint (.alloc (.n d) n))

/-- `assert log x < log k` through `y`, `t1`, `t2`. -/
def vsRange (x y t1 t2 k : ℕ) : Stmt := .atom (.rangeCheck (.n x) (.n y) (.n t1) (.n t2) (.n k))

/-- A call on numbered values. -/
def vsCall (f : FnId) (args rets : List ℕ) : Stmt := .call f (args.map .n) (rets.map .n)

/-- The values `b, …, b + n - 1`. -/
def vsRun (b n : ℕ) : List V := (List.range n).map fun k ↦ .n (b + k)

/-- `g^WIN_TAB_AT`, the window table's offset in the exponent tables (`tabs = g_squares·g^…`). -/
def vsWinWord : E := word 133823759239872512 0

/-- `tabs` into `d`: the constant at `c`, then `g_squares · c`. -/
def vsTabsT (c d : ℕ) : List Stmt := [vsConst c vsWinWord, vsMul d 4 c]

/-- The message values of a permutation with nothing waiting: the padding run's zeros. -/
def vsZeroMsgs : List V := permIns 0 [] 8

/-- The flags of the seed's permutation (`keccak_cells(…, final=0)`): a fresh block, its token
written, no cell. -/
abbrev seedFlags : KeccakFlags := .ofBits { more := true }

/-! ## The sections -/

/-- The pool, the padding run, the seed, the stream, `table_rows`. -/
def vsHeadT : List Stmt :=
  [vsAlloc 6 Tables.nClaims] ⧺ padRunT 7 ⧺
  [.atom (.keccak [.n 2, .n 3, .n 0, .n 1, .n 8, .n 8, .n 8, .n 9, .n 8] (.n 8) (vsRun 10 3) 0 seedFlags),
    vsAlloc 13 8192, .atom (.hint (.witness "stream" (.heap (.n 13) 0 8192))), vsAlloc 14 Tables.nTables]

/-- Announced word `k`'s value. -/
def vsRB (k : ℕ) : ℕ := 15 + 3 * k + 3 * (k / 4)

/-- Announced word `k` read; a row count (`1 ≤ k ≤ N_TABLES`) stored in `table_rows`. -/
def vsRead (k : ℕ) : List Stmt :=
  fsNextT (.n 13) k (vsRB k) ⧺ if 1 ≤ k ∧ k ≤ Tables.nTables then [vsLd (vsRB k) 14 (k - 1)] else []

/-- The rate cells of announced words `4 i .. 4 i + 3`. -/
def vsRateOf (i : ℕ) : List V :=
  (List.range 4).flatMap fun j ↦ [.n (vsRB (4 * i + j) + 1), .n (vsRB (4 * i + j) + 2)]

/-- The eight announced words, a permutation after the first four (the next four wait for the
root's). -/
def vsReadsT : List Stmt :=
  (List.range 4).flatMap vsRead ⧺ [permA (vsRateOf 0 ++ [.n 8]) (.n 12) (vsRun 27 3)] ⧺
    (List.range 4).flatMap (fun k ↦ vsRead (4 + k))

/-- The rate and the memory's log as `g`-powers, `dims_g`, `kb` in the frame and
`kappa_base`. -/
def vsSizesT : List Stmt :=
  [vsCall fn_idx% «g_power_of_word» [39] [42], vsConst 43 (word 2 0), vsMul 42 44 43,
    vsConst 45 (word 8 0), vsRange 44 46 47 48 45, vsAlloc 49 (Tables.nTables + 1),
    vsCall fn_idx% «g_power_of_word» [15] [50], vsConst 51 (word 1073741824 0),
    vsRange 50 52 53 54 51, vsConst 55 (word 4294967296 0), vsConst 56 (word 2 0),
    vsMul 50 57 56, vsRange 57 58 59 60 55, vsLd 50 49 0,
    .atom (.hint (.witness "table_logs" (.heap (.n 49) 1 Tables.nTables))), vsAlloc 61 (Tables.nTables + 2),
    vsConst 62 (word 1 0), vsCopy 63 50] ⧺
  (List.range Tables.nTables).map (fun t ↦ vsLd (64 + t) 49 (1 + t)) ⧺
  (List.range (Tables.nTables + 2)).map (fun i ↦ vsLd (62 + i) 61 i)

/-- The running product after push block `b`. -/
def vsPV (b : ℕ) : ℕ := 71 + 3 * b

/-- Push block `b`: `g_squares[kb[src] · g^adj]`, multiplied in. -/
def vsPushStep (b : ℕ) : List Stmt :=
  if b = 0 then [vsMul 70 4 (62 + Tables.blockKappaSrc.getD 0 0), vsLd 71 70 (Tables.blockKappaAdj 0)]
  else [vsMul (69 + 3 * b) 4 (62 + Tables.blockKappaSrc.getD b 0),
    vsLd (70 + 3 * b) (69 + 3 * b) (Tables.blockKappaAdj b),
    vsMul (vsPV b) (vsPV (b - 1)) (70 + 3 * b)]

/-- The push blocks' total, the bus depth, `zeta`. -/
def vsPushT : List Stmt :=
  (List.range nPush).flatMap vsPushStep ⧺
    [vsCall fn_idx% «log2_ceil_in_the_exponent__L0_L34» [191, 4] [192], vsAlloc 193 34]

/-- The last four announced words' permutation, then the root's two words read. -/
def vsRootsT : List Stmt :=
  permA (vsRateOf 1 ++ [.n 8]) (.n 29) (vsRun 194 3) :: fsNextT (.n 13) 8 197 ⧺ fsNextT (.n 13) 9 200

/-- `LIG_MIN_SHIFT_INV = g^-20`. -/
def vsGinv20 : E := word 14347465658197868555 0

/-- The placement, the stack's log `g^m`, `size_sel = g^(m - 20)` below `g^10`. -/
def vsPlaceT : List Stmt :=
  [vsCall fn_idx% «certify_placement» [61, 4] [203, 204],
    vsCall fn_idx% «log2_ceil_in_the_exponent__L16_L34» [203, 4] [205], vsConst 206 vsGinv20,
    vsMul 207 205 206, vsConst 208 (word 1024 0), vsRange 207 209 210 211 208]

/-- `squeeze_point_from`'s specializations for the stack logs `20 .. 30`. -/
def vsSqpNames : List FnId :=
  [fn_idx% «squeeze_point_from__L20», fn_idx% «squeeze_point_from__L21», fn_idx% «squeeze_point_from__L22»,
    fn_idx% «squeeze_point_from__L23», fn_idx% «squeeze_point_from__L24», fn_idx% «squeeze_point_from__L25»,
    fn_idx% «squeeze_point_from__L26», fn_idx% «squeeze_point_from__L27», fn_idx% «squeeze_point_from__L28»,
    fn_idx% «squeeze_point_from__L29», fn_idx% «squeeze_point_from__L30»]

/-- The out-of-domain sample: the root's two words and the grind's nonce in one permutation, the
grind, the point at `ood_z` from its challenge, the value and the bus grind's nonce
(`opening_message`). -/
def vsOodT : List Stmt :=
  fsNonceT (.n 13) 10 212 ⧺
  [permA (permIns 3 [.n 198, .n 199, .n 201, .n 202, .n 213, .n 214] 8) (.n 196) (vsRun 215 3)] ⧺
  gcInlineOT 15 218 winTabAt (.n 216) (.n 4) ⧺
  [vsAlloc 272 30, .dispatch (.n 207) vsSqpNames [.n 217, .n 215, .n 272] [.n 273],
    vsAlloc 274 1, vsConst 275 (word 2048 0), vsMul 276 13 275,
    vsCall fn_idx% «opening_message__L1_L1» [273, 276, 274] [277, 278, 279, 280]]

/-- `INV_GEN^BUS_MIN_MU = g^-20`. -/
def vsGinvBus : E := word 14347465658197868555 0

/-- `bus_grind_check`'s specializations for `μ - 20 < 14`. -/
def vsBgNames : List FnId :=
  [fn_idx% «bus_grind_check__L0», fn_idx% «bus_grind_check__L1», fn_idx% «bus_grind_check__L2», fn_idx% «bus_grind_check__L3»,
    fn_idx% «bus_grind_check__L4», fn_idx% «bus_grind_check__L5», fn_idx% «bus_grind_check__L6», fn_idx% «bus_grind_check__L7»,
    fn_idx% «bus_grind_check__L8», fn_idx% «bus_grind_check__L9», fn_idx% «bus_grind_check__L10», fn_idx% «bus_grind_check__L11»,
    fn_idx% «bus_grind_check__L12», fn_idx% «bus_grind_check__L13»]

/-- The bus grind: `g^(μ - 20)` below `g^13`, its check dispatched on it. -/
def vsBusGrindT : List Stmt :=
  [vsConst 281 vsGinvBus, vsMul 282 192 281, vsConst 283 (word 8192 0),
    vsRange 282 284 285 286 283] ⧺ vsTabsT 287 288 ⧺
  [.dispatch (.n 282) vsBgNames [.n 278, .n 288] [.n 289]]

/-- The token before slot weight `i + 1`'s squeeze. -/
def vsFpwTok (i : ℕ) : ℕ := if i = 0 then 279 else 290 + 3 * i

/-- The sixteen slot weights, the first `opening_message`'s, then `β`. -/
def vsFpwT : List Stmt :=
  [vsAlloc 290 16, vsLd 277 290 0] ⧺
  (List.range 15).flatMap (fun i ↦ [permA vsZeroMsgs (.n (vsFpwTok i)) (vsRun (291 + 3 * i) 3),
    vsLd (291 + 3 * i) 290 (i + 1)]) ⧺ [permA vsZeroMsgs (.n 335) (vsRun 336 3)]

/-- `INDEX_MLE_FACTORS`: `1 + g^(2^t)`, `t < 34`, as low limbs. -/
def vsIdxWords : List ℕ :=
  [3, 5, 17, 257, 65537, 4294967297, 26, 324, 69648, 4311744768, 281474976776219, 111669150021,
    69053, 4300293457, 18696262193434, 72058698282434911, 98799108396552526, 7508852687479268,
    313291816297575, 6076785667380547346, 13470757684146121987, 12749500389507444803,
    16291502563427555124, 5203926764172326182, 13174495406275522403, 12024447909651637748,
    13393486797395263462, 16251283266509727113, 1733189407169659335, 1771135578840730302,
    5532544551272160804, 16371482399015699131, 6656922126492271876, 13359044734667447756]

/-- `g^(KECCAK_OUT_POOL - N_BUS_CLAIMS) = g^102`. -/
def vsOutWord : E := word 7421703487488 0

/-- The bus's GKR, `idx_tab`, the tables, the shift sumcheck, the Keccak reduction. -/
def vsCallsT : List Stmt :=
  vsTabsT 339 340 ⧺
  [vsCall fn_idx% «verify_bus_gkr» [338, 280, 192, 193, 340, 13] [341, 342, 343],
    vsAlloc 344 34, vsAlloc 345 34] ⧺
  (List.range 34).flatMap (fun t ↦ [vsConst (346 + t) (word (vsIdxWords.getD t 0) 0), vsLd (346 + t) 345 t]) ⧺
  [vsAlloc 380 4] ⧺ vsTabsT 381 382 ⧺
  [vsCall fn_idx% «verify_tables» [341, 342, 0, 1, 193, 192, 49, 14, 4, 290, 336, 6, 344, 345, 343,
      382, 380, 13] [383, 384, 385, 386, 387, 388],
    vsLd 389 49 6, vsAlloc 390 39, vsAlloc 391 64, vsAlloc 392 35, vsAlloc 393 74,
    vsConst 394 vsOutWord, vsMul 395 388 394] ⧺ vsTabsT 396 397 ⧺
  [vsCall fn_idx% «verify_shift» [383, 384, 389, 344, 395, 392, 393, 397] [398, 399, 400, 401]] ⧺
  vsTabsT 402 403 ⧺
  [vsCall fn_idx% «verify_keccak» [398, 399, 389, 392, 393, 400, 401, 390, 391, 403, 13] [404, 405]]

/-- The value of the ring map's challenge `i`. -/
def vsCh (i : ℕ) : ℕ := 466 + 4 * i

/-- The token before the ring map's squeeze `i` (`i < 15`). -/
def vsChTok (i : ℕ) : ℕ := if i = 0 then 411 else 465 + 4 * i

/-- The ring map's sixteen challenges: a grind's nonce absorbed, the first drawn by its
permutation, fifteen squeezed, then stored in `map_challenges`. -/
def vsMapsT : List Stmt :=
  fsNonceT (.n 405) 0 406 ⧺ [permA (permIns 1 [.n 407, .n 408] 8) (.n 404) (vsRun 409 3)] ⧺
  gcInlineOT 13 412 winTabAt (.n 410) (.n 4) ⧺ [vsCopy 466 409] ⧺
  (List.range 15).flatMap (fun i ↦ [permA vsZeroMsgs (.n (vsChTok i)) (vsRun (467 + 4 * i) 3),
    vsCopy (470 + 4 * i) (467 + 4 * i)]) ⧺
  vsAlloc 527 16 :: (List.range 16).map (fun i ↦ vsLd (vsCh i) 527 i)

/-- The squarings of `c_table`'s term `q + 1` in block `b` (from `s`), from the previous power. -/
def vsSqT (b s q : ℕ) : List Stmt :=
  (List.range 8).map fun k ↦
    let t := s + 1 + 9 * q
    let x := if k = 0 then (if q = 0 then vsCh (8 + b) else t - 2) else t + k - 1
    vsMul (t + k) x x

/-- Block `b` of `c_table` (from `s = 529 + 64 b`): `c[8p + b] = f_p · g_b^(2^(8p))`. -/
def vsCtabBlock (b : ℕ) : List Stmt :=
  let s := 529 + 64 * b
  [vsMul s (vsCh 0) (vsCh (8 + b)), vsLd s 528 b] ⧺
  (List.range 7).flatMap fun q ↦
    let t := s + 1 + 9 * q
    vsSqT b s q ⧺ [vsMul (t + 8) (vsCh (q + 1)) (t + 7), vsLd (t + 8) 528 (8 * (q + 1) + b)]

/-- `c_table`, then `ring_switch_target`. -/
def vsCtabT : List Stmt :=
  vsAlloc 528 64 :: (List.range 8).flatMap vsCtabBlock ⧺
    [vsCall fn_idx% «ring_switch_target» [391, 527] [1041]]

/-- The sent virtual claims' first slot, `KECCAK_OUT_POOL`. -/
abbrev vsVirtAt : ℕ := guest_const% KECCAK_OUT_POOL

/-- The sent virtual claims (the `KECCAK` virtual columns but its index). -/
abbrev vsVirtN : ℕ := keccakVirtualColumns.length - 1

/-- The sent claim of the `i`-th batched one: the `KECCAK` virtual columns' (`vsVirtN` from
`vsVirtAt`) are left out. -/
def vsKept (i : ℕ) : ℕ := if i < vsVirtAt then i else i + vsVirtN

/-- Where sent claim `j`'s value is: the bus's and the public input's in `claim_pool` (`6`), the
tables' column evaluations at `col_eval_words` (`388`), from `j - N_BUS_CLAIMS`. -/
def vsClaimAt (j : ℕ) : ℕ × ℕ :=
  if Tables.nBusClaims ≤ j ∧ j < Tables.nPooled then (388, j - Tables.nBusClaims) else (6, j)

/-- The power of `λ` before batched claim `i`: `λ` itself (`1042`) before the first. -/
def vsPw (i : ℕ) : ℕ := if i = 0 then 1042 else 1044 + 4 * i

/-- The target before batched claim `i`: the ring switch's (`1041`) before the first. -/
def vsTg (i : ℕ) : ℕ := if i = 0 then 1041 else 1043 + 4 * i

/-- Batched claim `i`: its value read, the target and the power updated. -/
def vsLamStep (i : ℕ) : List Stmt :=
  [vsLd (1045 + 4 * i) (vsClaimAt (vsKept i)).1 (vsClaimAt (vsKept i)).2,
    vsMul (1046 + 4 * i) (vsPw i) (1045 + 4 * i), vsAdd (1047 + 4 * i) (vsTg i) (1046 + 4 * i),
    vsMul (1048 + 4 * i) (vsPw i) 1042]

/-- The batched claims: the sent ones but the virtual columns'. -/
abbrev vsBatched : ℕ := Tables.nClaims - vsVirtN

/-- The batching challenge, the target: the ring switch's, the `vsBatched` batched claims, the
out-of-domain value. -/
def vsLamT : List Stmt :=
  permA vsZeroMsgs (.n 525) (vsRun 1042 3) :: (List.range vsBatched).flatMap vsLamStep ⧺
    [vsLd 1533 274 0, vsMul 1534 1532 1533, vsAdd 1535 1531 1534]

/-- `open_stacked`'s specializations, in dispatch order. -/
def vsOpenNames : List FnId :=
  [fn_idx% «open_stacked__L0», fn_idx% «open_stacked__L1», fn_idx% «open_stacked__L2», fn_idx% «open_stacked__L3»,
    fn_idx% «open_stacked__L4», fn_idx% «open_stacked__L5», fn_idx% «open_stacked__L6», fn_idx% «open_stacked__L7»,
    fn_idx% «open_stacked__L8», fn_idx% «open_stacked__L9», fn_idx% «open_stacked__L10»]

/-- The dispatch to `open_stacked` on the stack's size `size_sel`, the rate `rate_sel` its first
argument, the terminal, the deferred claim. -/
def vsTailT : List Stmt :=
  [vsConst 1536 (word 2 0), vsMul 1537 405 1536] ⧺ vsTabsT 1538 1539 ⧺
  [.dispatch (.n 207) vsOpenNames
      [.n 44, .n 1044, .n 1535, .n 197, .n 200, .n 203, .n 1537, .n 1539, .n 4] (vsRun 1540 5),
    vsCall fn_idx% «check_opening_terminal» [4, 193, 344, 387, 192, 385, 50, 389, 61, 1042, 204,
      390, 528, 1541, 1542, 1543, 1544, 1540, 272, 205] []] ⧺
  (List.range 19).flatMap (fun k ↦ [vsLd (1545 + k) 193 k, vsLd (1545 + k) 5 k]) ⧺
  (List.range 4).flatMap (fun k ↦ [vsLd (1564 + k) 380 k, vsLd (1564 + k) 5 (19 + k)]) ⧺
  [vsLd 386 5 23, .ret []]

/-- **`verify_sub`'s body as a template.** -/
def vsT : List Stmt :=
  vsHeadT ⧺ vsReadsT ⧺ vsSizesT ⧺ vsPushT ⧺ vsRootsT ⧺ vsPlaceT ⧺ vsOodT ⧺ vsBusGrindT ⧺
    vsFpwT ⧺ vsCallsT ⧺ vsMapsT ⧺ vsCtabT ⧺ vsLamT ⧺ vsTailT

end
end LeanVM.Guest.B1.VerifySub
