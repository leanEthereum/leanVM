/-
  LeanVM.Guest.B1.Gkr.VbgLay

  `verify_bus_gkr`'s buffers' honest words, and the radix-four layers' memory read from them.
-/

module

public import LeanVM.Guest.B1.Gkr.GlC
public import LeanVM.Guest.B1.Gkr.Vbg
public import LeanVM.Guest.B1.Selectors.LayoutBasic
import LeanVM.Guest.B1.Tables.Basic
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_bus_gkr`'s buffers

The walk's words (`Walk`, from the state `S` the start pointer names, over the words `xs` at the
cursor `cur`) as `verify_bus_gkr` and its layers keep them. A pointer cell holds a pointer: `tl ℓ`
in the slot of binary layer `ℓ`, `tr i` in round record `i`, each a run of the state it names and
its cells `8..12` that state's capacity (`VbgPtrs`), what an honest memory holds.

* `vbgLay`: the slots (slot `k` of the walk at binary layer `2k + sh`, `sh` the depth's parity),
  the point rows (row `k + sh` holds slot `k`'s point, then `sh` zeros), the round records, the
  tables `depth_odd`, `four_bounds`, `four_rem`, the last slot's values and `gkr_sizes`;
* `vbgLay_slot`, `vbgLay_row`, `vbgLay_rec`, `vbgLay_tab`: its runs;
* `VbgPtrs`: the pointers' states;
* `vbgLay_glM`: radix-four layer `j`'s memory (`GlM`) on the walk's step `j + 1 - sh`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- Step `k`'s first round record: the root-most slot's is `1`, and the step from slot `k`
(radix-four layer `j = k + sh - 1`) keeps `j / 4 + 1` records. -/
def gkPos (sh : ℕ) : ℕ → ℕ
  | 0 => sh
  | k + 1 => gkPos sh k + (k + sh - 1) / 4 + 1

/-- Slot `k`'s words (`LAYER_SLOTS = 6`): the pointer `tl (2k + sh)`, the cursor at the step's
words, the three values and the first record's position. -/
def vbgSlotW (S : KeccakState) (xs : List E) (sh : ℕ) (cur : E) (tl : ℕ → E) (k : ℕ) : List E :=
  [tl (2 * k + sh), cur * gen ^ (gkSl S xs sh k).2.2] ++ (gkSl S xs sh k).2.1.values ++
    [gen ^ (3 * gkPos sh k)]

/-- Radix-four layer `j`'s record `y` (`ROUND_SLOTS = 3`), on step `k = j + 1 - sh`: the pointer,
the cursor and the claim after the step's first `2 (j % 4) + 8y` rounds. -/
def vbgRecW (S : KeccakState) (xs : List E) (sh : ℕ) (cur : E) (tr : ℕ → E) (j y : ℕ) : List E :=
  [tr (gkPos sh (j + 1 - sh) + y),
    cur * gen ^ (gkSl S xs sh (j + 1 - sh)).2.2 * gen ^ (4 * (2 * (j % 4) + 8 * y)),
    (gkRunL (gkSl S xs sh (j + 1 - sh)).1 (gkSl S xs sh (j + 1 - sh)).2.1 (gkD S xs sh (j + 1 - sh))
      (2 * (j % 4) + 8 * y)).2.1]

/-- `gkr_sizes`' words. -/
def vbgSizesW : List E :=
  (List.range (guest_const% COUNT_BITS)).map (fun k ↦ word (vbgSz.getD k 0) 0) ++
    (List.range (guest_const% COUNT_BITS)).map (fun k ↦ word (vbgPt.getD k 0) 0)

/-- **`verify_bus_gkr`'s buffers' honest words**: the slots of `layers` at `g^eL`, the point rows
at `g^eP`, the round records at `g^eR`, `depth_odd` at `g^eO`, `four_bounds` at `g^eB`,
`four_rem` at `g^eM`, the last slot's values at `g^eV`, `gkr_sizes` at `g^eS`. -/
def vbgLay (depth : ℕ) (S : KeccakState) (xs : List E) (cur : E) (tl tr : ℕ → E)
    (eL eR eP eO eB eM eV eS : ℕ) : TLay :=
  (List.range (depth / 2 + depth % 2)).map (fun i ↦
    (eL + 6 * (2 * (i + 1 - depth % 2) + depth % 2),
      vbgSlotW S xs (depth % 2) cur tl (i + 1 - depth % 2))) ++
  (List.range (depth / 2 + depth % 2)).map (fun i ↦
    (eP + 40 * (i + 1),
      (gkSl S xs (depth % 2) (i + 1 - depth % 2)).2.1.point ++ List.replicate (depth % 2) 0)) ++
  ((List.range ((depth - 1) / 2)).map fun j ↦ (List.range (j / 4 + 1)).map fun y ↦
    (eR + 3 * (gkPos (depth % 2) (j + 1 - depth % 2) + y),
      vbgRecW S xs (depth % 2) cur tr j y)).flatten ++
  [(eO, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ (k % 2)),
    (eB, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 8)),
    (eM, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 2 % 4)),
    (eV, (gkSl S xs (depth % 2) (depth / 2)).2.1.values), (eS, vbgSizesW)]

section Runs

variable {rd : Reader} {depth : ℕ} {S : KeccakState} {xs : List E} {cur : E} {tl tr : ℕ → E}
  {eL eR eP eO eB eM eV eS : ℕ}

/-- Slot `k`, `1 - sh ≤ k ≤ depth / 2`. -/
theorem vbgLay_slot (hm : MemLay rd (vbgLay depth S xs cur tl tr eL eR eP eO eB eM eV eS)) {k : ℕ}
    (hk1 : 1 ≤ k + depth % 2) (hk : k ≤ depth / 2) :
    ReadsAt rd (ofK (addressOfIndex eL) * gen ^ (6 * (2 * k + depth % 2)))
      (vbgSlotW S xs (depth % 2) cur tl k) := by
  rw [ofK_addr_mul_gen_pow]
  refine hm (eL + 6 * (2 * k + depth % 2), vbgSlotW S xs (depth % 2) cur tl k) ?_
  unfold vbgLay
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  refine List.mem_map.mpr ⟨k + depth % 2 - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [show k + depth % 2 - 1 + 1 - depth % 2 = k by omega]

/-- Row `k + sh`: slot `k`'s point, then `sh` zeros. -/
theorem vbgLay_row (hm : MemLay rd (vbgLay depth S xs cur tl tr eL eR eP eO eB eM eV eS)) {k : ℕ}
    (hk1 : 1 ≤ k + depth % 2) (hk : k ≤ depth / 2) :
    ReadsAt rd (ofK (addressOfIndex eP) * gen ^ (40 * (k + depth % 2)))
      ((gkSl S xs (depth % 2) k).2.1.point ++ List.replicate (depth % 2) 0) := by
  rw [ofK_addr_mul_gen_pow]
  refine hm (eP + 40 * (k + depth % 2),
    (gkSl S xs (depth % 2) k).2.1.point ++ List.replicate (depth % 2) 0) ?_
  unfold vbgLay
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  refine List.mem_map.mpr ⟨k + depth % 2 - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [show k + depth % 2 - 1 + 1 - depth % 2 = k by omega,
    show k + depth % 2 - 1 + 1 = k + depth % 2 by omega]

/-- Radix-four layer `j`'s record `y`, `y ≤ j / 4`. -/
theorem vbgLay_rec (hm : MemLay rd (vbgLay depth S xs cur tl tr eL eR eP eO eB eM eV eS)) {j : ℕ}
    (hj : j < (depth - 1) / 2) {y : ℕ} (hy : y ≤ j / 4) :
    ReadsAt rd (ofK (addressOfIndex eR) * gen ^ (3 * (gkPos (depth % 2) (j + 1 - depth % 2) + y)))
      (vbgRecW S xs (depth % 2) cur tr j y) := by
  rw [ofK_addr_mul_gen_pow]
  refine hm (eR + 3 * (gkPos (depth % 2) (j + 1 - depth % 2) + y),
    vbgRecW S xs (depth % 2) cur tr j y) ?_
  unfold vbgLay
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩,
    List.mem_map.mpr ⟨y, List.mem_range.mpr (by omega), rfl⟩⟩))

/-- The tables and the last slot's values. -/
theorem vbgLay_tab (hm : MemLay rd (vbgLay depth S xs cur tl tr eL eR eP eO eB eM eV eS)) :
    ReadsAt rd (ofK (addressOfIndex eO)) ((List.range 33).map fun k ↦ gen ^ (k % 2)) ∧
    ReadsAt rd (ofK (addressOfIndex eB)) ((List.range 33).map fun k ↦ gen ^ ((k - 1) / 8)) ∧
    ReadsAt rd (ofK (addressOfIndex eM)) ((List.range 33).map fun k ↦ gen ^ ((k - 1) / 2 % 4)) ∧
    ReadsAt rd (ofK (addressOfIndex eV)) (gkSl S xs (depth % 2) (depth / 2)).2.1.values ∧
    ReadsAt rd (ofK (addressOfIndex eS)) vbgSizesW := by
  have h := fun q (hq : q ∈ [(eO, (List.range 33).map fun k ↦ gen ^ (k % 2)),
      (eB, (List.range 33).map fun k ↦ gen ^ ((k - 1) / 8)),
      (eM, (List.range 33).map fun k ↦ gen ^ ((k - 1) / 2 % 4)),
      (eV, (gkSl S xs (depth % 2) (depth / 2)).2.1.values), (eS, vbgSizesW)]) =>
    hm q (by unfold vbgLay; exact List.mem_append_right _ hq)
  exact ⟨h _ (List.mem_cons_self ..), h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
    h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))),
    h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))⟩

end Runs

/-- **The pointers' states**: slot `k`'s pointer, `1 - sh ≤ k ≤ depth / 2`, names the walk's sponge
before step `k`, and radix-four layer `j`'s record `y` the state after the step's first
`2 (j % 4) + 8y` rounds; each a run of its state whose cells `8..12` are defined. -/
def VbgPtrs (rd : Reader) (depth : ℕ) (S : KeccakState) (xs : List E) (tl tr : ℕ → E) : Prop :=
  (∀ k, 1 ≤ k + depth % 2 → k ≤ depth / 2 →
    PtrAt rd (tl (2 * k + depth % 2)) (gkSl S xs (depth % 2) k).1.state ∧
    StateAt rd (tl (2 * k + depth % 2)) (gkSl S xs (depth % 2) k).1.state) ∧
  ∀ j < (depth - 1) / 2, ∀ y ≤ j / 4,
    PtrAt rd (tr (gkPos (depth % 2) (j + 1 - depth % 2) + y))
      (gkRunL (gkSl S xs (depth % 2) (j + 1 - depth % 2)).1 (gkSl S xs (depth % 2) (j + 1 - depth % 2)).2.1
        (gkD S xs (depth % 2) (j + 1 - depth % 2)) (2 * (j % 4) + 8 * y)).2.2.state ∧
    StateAt rd (tr (gkPos (depth % 2) (j + 1 - depth % 2) + y))
      (gkRunL (gkSl S xs (depth % 2) (j + 1 - depth % 2)).1 (gkSl S xs (depth % 2) (j + 1 - depth % 2)).2.1
        (gkD S xs (depth % 2) (j + 1 - depth % 2)) (2 * (j % 4) + 8 * y)).2.2.state

/-- Words past an offset of the stream lie past it in memory. -/
theorem readsAt_drop {rd : Reader} {cur : E} {xs ys rest : List E} {o : ℕ} (hx : ReadsAt rd cur xs)
    (h : xs.drop o = ys ++ rest) : ReadsAt rd (cur * gen ^ o) ys := by
  by_cases ho : o ≤ xs.length
  · have e : xs = xs.take o ++ (ys ++ rest) := by rw [← h, List.take_append_drop]
    rw [e] at hx
    have := (tbReadsAt_append.mp hx).2
    rw [List.length_take, Nat.min_eq_left ho] at this
    exact (tbReadsAt_append.mp this).1
  · have h0 : xs.drop o = [] := List.drop_eq_nil_of_le (by omega)
    rw [h0] at h
    obtain rfl : ys = [] := (List.append_eq_nil_iff.mp h.symm).1
    exact readsAt_nil _ _

/-- **Radix-four layer `j`'s memory**, `j < (depth - 1) / 2`, from the layout: the walk's step
`k = j + 1 - sh` from slot `k`, its first record `gkPos sh k`. -/
theorem vbgLay_glM {rd : Reader} {depth : ℕ} {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF) {cur : E}
    (hx : ReadsAt rd cur xs) {tl tr : ℕ → E} {eL eR eP eO eB eM eV eS : ℕ}
    (hm : MemLay rd (vbgLay depth S xs cur tl tr eL eR eP eO eB eM eV eS))
    (hp : VbgPtrs rd depth S xs tl tr) {j : ℕ} (hj : j < (depth - 1) / 2) :
    GlM rd (depth % 2) j (ofK (addressOfIndex eL)) (ofK (addressOfIndex eR))
      (ofK (addressOfIndex eP)) (cur * gen ^ (gkSl S xs (depth % 2) (j + 1 - depth % 2)).2.2)
      (gkSl S xs (depth % 2) (j + 1 - depth % 2)).1 (gkSl S xs (depth % 2) (j + 1 - depth % 2)).2.1
      (gkD S xs (depth % 2) (j + 1 - depth % 2)) (gkPos (depth % 2) (j + 1 - depth % 2)) tl tr := by
  obtain ⟨-, -, -, hsteps, -, -, -, -⟩ := gk_walk hrun
  have hk2 : j + 1 - depth % 2 < depth / 2 := by omega
  have hpl := gkSl_point_len (gkSl0_point_len S xs (depth % 2) (by omega))
    (fun i hi => (hsteps i hi).1) (j + 1 - depth % 2) hk2.le
  have hpl' := gkSl_point_len (gkSl0_point_len S xs (depth % 2) (by omega))
    (fun i hi => (hsteps i hi).1) (j + 1 - depth % 2 + 1) hk2
  have e4 : (gkSl S xs (depth % 2) (j + 1 - depth % 2 + 1)).2.1 =
      (gkD S xs (depth % 2) (j + 1 - depth % 2)).st' (gkSl S xs (depth % 2) (j + 1 - depth % 2)).1
        (gkSl S xs (depth % 2) (j + 1 - depth % 2)).2.1 2 := by
    rw [gkSl_succ]
  have hrow1 := vbgLay_row hm (k := j + 1 - depth % 2 + 1) (by omega) hk2
  rw [e4, show j + 1 - depth % 2 + 1 + depth % 2 = j + 2 by omega] at hrow1
  rw [e4] at hpl'
  have hsk := hp.1 (j + 1 - depth % 2) (by omega) hk2.le
  rw [show 2 * (j + 1 - depth % 2) + depth % 2 = 2 * j + 2 - depth % 2 by omega] at hsk
  have hsk' := hp.1 (j + 1 - depth % 2 + 1) (by omega) hk2
  rw [show 2 * (j + 1 - depth % 2 + 1) + depth % 2 = 2 * j + 4 - depth % 2 by omega] at hsk'
  refine ⟨(hsteps _ hk2).1, (gkSl_inv S xs (depth % 2) _).2 (by omega), by rw [hpl]; omega,
    (gkSl_inv S xs (depth % 2) _).1, ?_, hsk.1, ?_, (tbReadsAt_append.mp hrow1).1, fun ho => ?_, ?_,
    fun i hi => ?_, fun i hi => (hp.2 j hj i hi).1, fun i hi => (hp.2 j hj i hi).2, ?_,
    hsk'.2⟩
  · have := vbgLay_slot hm (k := j + 1 - depth % 2) (by omega) hk2.le
    unfold vbgSlotW at this
    rw [show 2 * (j + 1 - depth % 2) + depth % 2 = 2 * j + 2 - depth % 2 by omega] at this
    exact this
  · have := vbgLay_row hm (k := j + 1 - depth % 2) (by omega) hk2.le
    rw [show j + 1 - depth % 2 + depth % 2 = j + 1 by omega] at this
    exact (tbReadsAt_append.mp this).1
  · have h := (tbReadsAt_append.mp hrow1).2
    rw [hpl'] at h
    have h0 := h 0 (by simp [ho])
    rw [loadHolds_mul_gen_pow] at h0
    rw [show 2 * j + 4 - depth % 2 = 2 * (j + 1 - depth % 2 + 1) + depth % 2 + 0 by omega]
    simpa using h0
  · exact readsAt_drop hx (hsteps _ hk2).2
  · have := vbgLay_rec hm hj hi
    unfold vbgRecW at this
    exact this
  · have e1 : 2 * (j + 1 - depth % 2 + 1) + depth % 2 = 2 * j + 4 - depth % 2 := by omega
    have e2 : (gkSl S xs (depth % 2) (j + 1 - depth % 2 + 1)).2.2 =
        (gkSl S xs (depth % 2) (j + 1 - depth % 2)).2.2 + (4 * (2 * j + 2 - depth % 2) + 12) := by
      rw [gkSl_succ]
      dsimp only
      omega
    have e3 : gkPos (depth % 2) (j + 1 - depth % 2 + 1) =
        gkPos (depth % 2) (j + 1 - depth % 2) + j / 4 + 1 := by
      show gkPos _ _ + (j + 1 - depth % 2 + depth % 2 - 1) / 4 + 1 = _
      rw [show j + 1 - depth % 2 + depth % 2 - 1 = j by omega]
    have := vbgLay_slot hm (k := j + 1 - depth % 2 + 1) (by omega) hk2
    unfold vbgSlotW at this
    rw [e2, e4, e3, pow_add, ← mul_assoc, show 6 * (2 * (j + 1 - depth % 2 + 1) + depth % 2) =
      6 * (2 * j + 4 - depth % 2) by omega, e1] at this
    exact this

end
end LeanVM.Guest.B1.Tables
