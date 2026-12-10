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
    {rd : Reader} (hrd : rd = L.read)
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

* `vsHeadT`: the pool (`6`), the padding run (`7 .. 11`), the seed's permutation (`keccak_cells`
  over the zero state, its run `12 .. 24`), the stream (`25`), `table_rows` (`26`);
* `vsReadsT`: the eight announced words (`fs_next`, word `k` at `vsRB k`), the row counts stored in
  `table_rows`, a permutation after the first four;
* `vsSizesT`: the rate and the memory's log-size as `g`-powers, their range checks, `dims_g`
  (`71`), `kb` in the frame (`84 .. 91`) and `kappa_base` (`83`);
* `vsPushT`: the push blocks' total `g_squares[kb[src]·g^adj]` (`252`), the bus depth `g^μ`
  (`253`), `zeta` (`254`);
* `vsRootsT`: the last announced words' permutation, the root's two words read (`268`, `271`);
* `vsPlaceT`: `certify_placement` (`274`, `275`), the stack's log `g^m` (`276`) and
  `size_sel = g^(m - 20)` (`278`) range-checked;
* `vsOodT`: the out-of-domain grind's nonce absorbed with the root, its permutation, the grind
  (inlined, `gcInlineOT`), its run's address (`354`), the point (`squeeze_point_from`, at
  `ood_z = 353`), its value (`356`) and the bus grind's nonce (`opening_message`, `359 .. 362`);
* `vsBusGrindT`: the bus grind, dispatched on `μ - 20`;
* `vsFpwT`: the sixteen slot weights (`fp_w = 372`), squeezed from the state the bus grind's
  pointer names, then `β` (`573`) and its run's address (`586`);
* `vsCallsT`: `verify_bus_gkr`, `idx_tab` (`593`), `verify_tables`, the table's point copied into
  `rho` (`verify_sub_loop0`), `keccak_claims`, `verify_keccak`;
* `vsMapsT`: the ring map's sixteen challenges after a grind (inlined), stored in
  `map_challenges` (`940`);
* `vsCtabT`: their Frobenius coefficients `c_table` (`941`), and `ring_switch_target` (`1454`);
* `vsLamT`: the batching challenge (`1455`) and the target: the claims but the `KECCAK` virtual
  columns', read from `claim_pool` and `col_eval_words`, and the out-of-domain value last (`2010`);
* `vsTailT`: the address of the batching challenge's run, the dispatch to `open_stacked` on the
  stack's size, the terminal, the deferred claim.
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

/-- The rate values of a permutation with nothing waiting: the padding run's zeros. -/
def vsZeroRate : List V := rateIns 0 [] 8

/-! ## The sections -/

/-- The pool, the padding run, the seed (the IV and the public input over the zero state), the
stream, `table_rows`. -/
def vsHeadT : List Stmt :=
  [vsAlloc 6 Tables.nClaims] ⧺ padRunT 7 ⧺
  [permA [.n 2, .n 3, .n 0, .n 1, .n 8, .n 8, .n 8, .n 9, .n 8, .n 8, .n 9, .n 10, .n 11] (vRun 12 13),
    vsAlloc 25 8192, .atom (.hint (.witness "stream" (.heap (.n 25) 0 8192))), vsAlloc 26 Tables.nTables]

/-- Announced word `k`'s value. -/
def vsRB (k : ℕ) : ℕ := 27 + 3 * k + 13 * (k / 4)

/-- Announced word `k` read; a row count (`1 ≤ k ≤ N_TABLES`) stored in `table_rows`. -/
def vsRead (k : ℕ) : List Stmt :=
  fsNextT (.n 25) k (vsRB k) ⧺ if 1 ≤ k ∧ k ≤ Tables.nTables then [vsLd (vsRB k) 26 (k - 1)] else []

/-- The rate cells of announced words `4 i .. 4 i + 3`. -/
def vsRateOf (i : ℕ) : List V :=
  (List.range 4).flatMap fun j ↦ [.n (vsRB (4 * i + j) + 1), .n (vsRB (4 * i + j) + 2)]

/-- The eight announced words, a permutation after the first four (the next four wait for the
root's). -/
def vsReadsT : List Stmt :=
  (List.range 4).flatMap vsRead ⧺ [permA (vsRateOf 0 ++ vRun 20 5) (vRun 39 13)] ⧺
    (List.range 4).flatMap (fun k ↦ vsRead (4 + k))

/-- The rate and the memory's log as `g`-powers, `dims_g`, `kb` in the frame and
`kappa_base`. -/
def vsSizesT : List Stmt :=
  [vsCall fn_idx% «g_power_of_word» [vsRB 7] [64], vsConst 65 (word 2 0), vsMul 64 66 65,
    vsConst 67 (word 8 0), vsRange 66 68 69 70 67, vsAlloc 71 (Tables.nTables + 1),
    vsCall fn_idx% «g_power_of_word» [vsRB 0] [72], vsConst 73 (word 1073741824 0),
    vsRange 72 74 75 76 73, vsConst 77 (word 4294967296 0), vsConst 78 (word 2 0),
    vsMul 72 79 78, vsRange 79 80 81 82 77, vsLd 72 71 0,
    .atom (.hint (.witness "table_logs" (.heap (.n 71) 1 Tables.nTables))), vsAlloc 83 (Tables.nTables + 2),
    vsConst 84 (word 1 0), vsCopy 85 72] ⧺
  (List.range Tables.nTables).map (fun t ↦ vsLd (86 + t) 71 (1 + t)) ⧺
  (List.range (Tables.nTables + 2)).map (fun i ↦ vsLd (84 + i) 83 i)

/-- The running product after push block `b`. -/
def vsPV (b : ℕ) : ℕ := 93 + 3 * b

/-- Push block `b`: `g_squares[kb[src] · g^adj]`, multiplied in. -/
def vsPushStep (b : ℕ) : List Stmt :=
  if b = 0 then [vsMul 92 4 (84 + Tables.blockKappaSrc.getD 0 0), vsLd 93 92 (Tables.blockKappaAdj 0)]
  else [vsMul (91 + 3 * b) 4 (84 + Tables.blockKappaSrc.getD b 0),
    vsLd (92 + 3 * b) (91 + 3 * b) (Tables.blockKappaAdj b),
    vsMul (vsPV b) (vsPV (b - 1)) (92 + 3 * b)]

/-- The push blocks' total, the bus depth, `zeta`. -/
def vsPushT : List Stmt :=
  (List.range nPush).flatMap vsPushStep ⧺
    [vsCall fn_idx% «log2_ceil_in_the_exponent__L0_L34» [vsPV (nPush - 1), 4] [vsPV (nPush - 1) + 1],
      vsAlloc (vsPV (nPush - 1) + 2) 34]

/-- The last four announced words' permutation, then the root's two words read. -/
def vsRootsT : List Stmt :=
  permA (vsRateOf 1 ++ vRun 47 5) (vRun 255 13) :: fsNextT (.n 25) 8 268 ⧺ fsNextT (.n 25) 9 271

/-- `LIG_MIN_SHIFT_INV = g^-20`. -/
def vsGinv20 : E := word 14347465658197868555 0

/-- The placement, the stack's log `g^m`, `size_sel = g^(m - 20)` below `g^10`. -/
def vsPlaceT : List Stmt :=
  [vsCall fn_idx% «certify_placement» [83, 4] [274, 275],
    vsCall fn_idx% «log2_ceil_in_the_exponent__L16_L34» [274, 4] [276], vsConst 277 vsGinv20,
    vsMul 278 276 277, vsConst 279 (word 1024 0), vsRange 278 280 281 282 279]

/-- `squeeze_point_from`'s specializations for the stack logs `20 .. 30`. -/
def vsSqpNames : List FnId :=
  [fn_idx% «squeeze_point_from__L20», fn_idx% «squeeze_point_from__L21», fn_idx% «squeeze_point_from__L22»,
    fn_idx% «squeeze_point_from__L23», fn_idx% «squeeze_point_from__L24», fn_idx% «squeeze_point_from__L25»,
    fn_idx% «squeeze_point_from__L26», fn_idx% «squeeze_point_from__L27», fn_idx% «squeeze_point_from__L28»,
    fn_idx% «squeeze_point_from__L29», fn_idx% «squeeze_point_from__L30»]

/-- The out-of-domain sample: the root's two words and the grind's nonce in one permutation of the
state the last announced words' permutation wrote, the grind, its run's address, the point at
`ood_z` from its challenge, the value and the bus grind's nonce (`opening_message`). -/
def vsOodT : List Stmt :=
  fsNonceT (.n 25) 10 283 ⧺
  [permA (rateIns 3 [.n 269, .n 270, .n 272, .n 273, .n 284, .n 285] 8 ++ vRun 263 5) (vRun 286 13)] ⧺
  gcInlineOT 15 299 winTabAt (.n 287) (.n 4) ⧺
  [vsAlloc 353 30, addrT 354 (vRun 286 13), .dispatch (.n 278) vsSqpNames [.n 354, .n 286, .n 353] [.n 355],
    vsAlloc 356 1, vsConst 357 (word 2048 0), vsMul 358 25 357,
    vsCall fn_idx% «opening_message__L1_L1» [355, 358, 356] [359, 360, 361, 362]]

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
  [vsConst 363 vsGinvBus, vsMul 364 (vsPV (nPush - 1) + 1) 363, vsConst 365 (word 8192 0),
    vsRange 364 366 367 368 365] ⧺ vsTabsT 369 370 ⧺
  [.dispatch (.n 364) vsBgNames [.n 360, .n 370] [.n 371]]

/-- The sixteen slot weights, the first `opening_message`'s, the others squeezed from the state its
pointer names, then `β`, and the address of `β`'s run. -/
def vsFpwT : List Stmt :=
  [vsAlloc 372 16, vsLd 359 372 0] ⧺ stLoadT (.n 361) 373 ⧺
  (List.range 15).flatMap (fun i ↦ [permA (vsZeroRate ++ vRun (373 + 13 * i) 5) (vRun (378 + 13 * i) 13),
    vsLd (378 + 13 * i) 372 (i + 1)]) ⧺
  [permA (vsZeroRate ++ vRun 568 5) (vRun 573 13), addrT 586 (vRun 573 13)]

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

/-- The bus's GKR, `idx_tab`, the tables, the table's point copied into `rho` (`verify_sub_loop0`),
the Keccak reduction's claims (`keccak_claims`) and the Keccak reduction. -/
def vsCallsT : List Stmt :=
  vsTabsT 587 588 ⧺
  [vsCall fn_idx% «verify_bus_gkr» [586, 362, vsPV (nPush - 1) + 1, vsPV (nPush - 1) + 2, 588, 25]
      [589, 590, 591],
    vsAlloc 592 34, vsAlloc 593 34] ⧺
  (List.range 34).flatMap (fun t ↦ [vsConst (594 + t) (word (vsIdxWords.getD t 0) 0), vsLd (594 + t) 593 t]) ⧺
  [vsAlloc 628 4] ⧺ vsTabsT 629 630 ⧺
  [vsCall fn_idx% «verify_tables» [589, 590, 0, 1, 254, 253, 71, 26, 4, 372, 573, 6, 592, 593, 591,
      630, 628, 25] [631, 632, 633, 634, 635, 636],
    vsLd 637 71 6, vsAlloc 638 39, vsAlloc 639 64, vsAlloc 640 35, vsConst 641 (word 1 0),
    vsAdd 642 641 637, vsConst 643 (word 1 0),
    .callIf (.n 642) fn_idx% «verify_sub_loop0» [.n 643, .n 637, .n 640, .n 592],
    vsAlloc 644 76, vsConst 645 vsOutWord, vsMul 646 636 645,
    vsCall fn_idx% «keccak_claims» [631, 646, 644] [647, 648, 649]] ⧺ vsTabsT 650 651 ⧺
  [vsCall fn_idx% «verify_keccak» [647, 632, 637, 640, 644, 648, 649, 638, 639, 651, 25] [652, 653]]

/-- The value of the ring map's challenge `i`. -/
def vsCh (i : ℕ) : ℕ := 729 + 14 * i

/-- The output run the ring map's squeeze `i` continues: the grind's, then the previous squeeze's. -/
def vsMapPrev (i : ℕ) : ℕ := if i = 0 then 662 else 716 + 14 * i

/-- The ring map's sixteen challenges: a grind's nonce absorbed on the state the Keccak reduction's
pointer names, the first drawn by its permutation, fifteen squeezed, then stored in
`map_challenges`. -/
def vsMapsT : List Stmt :=
  fsNonceT (.n 653) 0 654 ⧺ stLoadT (.n 652) 657 ⧺
  [permA (rateIns 1 [.n 655, .n 656] 8 ++ vRun 657 5) (vRun 662 13)] ⧺
  gcInlineOT 13 675 winTabAt (.n 663) (.n 4) ⧺ [vsCopy 729 662] ⧺
  (List.range 15).flatMap (fun i ↦ [permA (vsZeroRate ++ vRun (vsMapPrev i + 8) 5) (vRun (730 + 14 * i) 13),
    vsCopy (743 + 14 * i) (730 + 14 * i)]) ⧺
  vsAlloc 940 16 :: (List.range 16).map (fun i ↦ vsLd (vsCh i) 940 i)

/-- The squarings of `c_table`'s term `q + 1` in block `b` (from `s`), from the previous power. -/
def vsSqT (b s q : ℕ) : List Stmt :=
  (List.range 8).map fun k ↦
    let t := s + 1 + 9 * q
    let x := if k = 0 then (if q = 0 then vsCh (8 + b) else t - 2) else t + k - 1
    vsMul (t + k) x x

/-- Block `b` of `c_table` (from `s = 942 + 64 b`): `c[8p + b] = f_p · g_b^(2^(8p))`. -/
def vsCtabBlock (b : ℕ) : List Stmt :=
  let s := 942 + 64 * b
  [vsMul s (vsCh 0) (vsCh (8 + b)), vsLd s 941 b] ⧺
  (List.range 7).flatMap fun q ↦
    let t := s + 1 + 9 * q
    vsSqT b s q ⧺ [vsMul (t + 8) (vsCh (q + 1)) (t + 7), vsLd (t + 8) 941 (8 * (q + 1) + b)]

/-- `c_table`, then `ring_switch_target`. -/
def vsCtabT : List Stmt :=
  vsAlloc 941 64 :: (List.range 8).flatMap vsCtabBlock ⧺
    [vsCall fn_idx% «ring_switch_target» [639, 940] [1454]]

/-- The virtual claims' first slot, `KECCAK_OUT_POOL`. -/
abbrev vsVirtAt : ℕ := guest_const% KECCAK_OUT_POOL

/-- The virtual claims (the `KECCAK` virtual columns'). -/
abbrev vsVirtN : ℕ := keccakVirtualColumns.length

/-- The claim of the `i`-th batched one: the `KECCAK` virtual columns' (`vsVirtN` from `vsVirtAt`)
are left out. -/
def vsKept (i : ℕ) : ℕ := if i < vsVirtAt then i else i + vsVirtN

/-- Where claim `j`'s value is: the bus's and the public input's in `claim_pool` (`6`), the
tables' column evaluations at `col_eval_words` (`636`), from `j - N_BUS_CLAIMS`. -/
def vsClaimAt (j : ℕ) : ℕ × ℕ :=
  if Tables.nBusClaims ≤ j ∧ j < Tables.nPooled then (636, j - Tables.nBusClaims) else (6, j)

/-- The power of `λ` before batched claim `i`: `λ` itself (`1455`) before the first. -/
def vsPw (i : ℕ) : ℕ := if i = 0 then 1455 else 1467 + 4 * i

/-- The target before batched claim `i`: the ring switch's (`1454`) before the first. -/
def vsTg (i : ℕ) : ℕ := if i = 0 then 1454 else 1466 + 4 * i

/-- Batched claim `i`: its value read, the target and the power updated. -/
def vsLamStep (i : ℕ) : List Stmt :=
  [vsLd (1468 + 4 * i) (vsClaimAt (vsKept i)).1 (vsClaimAt (vsKept i)).2,
    vsMul (1469 + 4 * i) (vsPw i) (1468 + 4 * i), vsAdd (1470 + 4 * i) (vsTg i) (1469 + 4 * i),
    vsMul (1471 + 4 * i) (vsPw i) 1455]

/-- The batched claims: all but the virtual columns'. -/
abbrev vsBatched : ℕ := Tables.nClaims - vsVirtN

/-- The batching challenge, squeezed from the state the ring map's last permutation wrote, the
target: the ring switch's, the `vsBatched` batched claims, the out-of-domain value. -/
def vsLamT : List Stmt :=
  permA (vsZeroRate ++ vRun 934 5) (vRun 1455 13) :: (List.range vsBatched).flatMap vsLamStep ⧺
    [vsLd 2008 356 0, vsMul 2009 2007 2008, vsAdd 2010 2006 2009]

/-- `open_stacked`'s specializations, in dispatch order. -/
def vsOpenNames : List FnId :=
  [fn_idx% «open_stacked__L0», fn_idx% «open_stacked__L1», fn_idx% «open_stacked__L2», fn_idx% «open_stacked__L3»,
    fn_idx% «open_stacked__L4», fn_idx% «open_stacked__L5», fn_idx% «open_stacked__L6», fn_idx% «open_stacked__L7»,
    fn_idx% «open_stacked__L8», fn_idx% «open_stacked__L9», fn_idx% «open_stacked__L10»]

/-- The address of `λ`'s run, the dispatch to `open_stacked` on the stack's size `size_sel`, the
rate `rate_sel` its first argument, the terminal, the deferred claim. -/
def vsTailT : List Stmt :=
  [addrT 2011 (vRun 1455 13), vsConst 2012 (word 2 0), vsMul 2013 653 2012] ⧺ vsTabsT 2014 2015 ⧺
  [.dispatch (.n 278) vsOpenNames
      [.n 66, .n 2011, .n 2010, .n 268, .n 271, .n 274, .n 2013, .n 2015, .n 4] (vsRun 2016 5),
    vsCall fn_idx% «check_opening_terminal» [4, 254, 592, 635, 253, 633, 72, 637, 83, 1455, 275,
      638, 941, 2017, 2018, 2019, 2020, 2016, 353, 276] []] ⧺
  (List.range 19).flatMap (fun k ↦ [vsLd (2021 + k) 254 k, vsLd (2021 + k) 5 k]) ⧺
  (List.range 4).flatMap (fun k ↦ [vsLd (2040 + k) 628 k, vsLd (2040 + k) 5 (19 + k)]) ⧺
  [vsLd 634 5 23, .ret []]

/-- **`verify_sub`'s body as a template.** -/
def vsT : List Stmt :=
  vsHeadT ⧺ vsReadsT ⧺ vsSizesT ⧺ vsPushT ⧺ vsRootsT ⧺ vsPlaceT ⧺ vsOodT ⧺ vsBusGrindT ⧺
    vsFpwT ⧺ vsCallsT ⧺ vsMapsT ⧺ vsCtabT ⧺ vsLamT ⧺ vsTailT

end
end LeanVM.Guest.B1.VerifySub
