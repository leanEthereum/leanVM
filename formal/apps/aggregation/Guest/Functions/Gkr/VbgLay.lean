/-
  Guest.Functions.Gkr.VbgLay

  `verify_bus_gkr`'s buffers' honest words, and the radix-four layers' memory read from them.
-/

module

public import Guest.Functions.Gkr.GlC
public import Guest.Functions.Gkr.Vbg
public import Guest.Functions.Selectors.LayoutBasic
import Guest.Functions.Tables.Basic
import Guest.Memory.LowDef
import Guest.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
public import Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import Guest.Data.Consts

/-!
# `verify_bus_gkr`'s buffers

The walk's words (`Walk`, from the state `S` the start pointer names, over the words `xs` at the
cursor `cur`) as `verify_bus_gkr` keeps them. A slot's pointer cell holds a pointer: `tl ℓ` in the
slot of binary layer `ℓ`.

* `vbgLay`: the slots (slot `k` of the walk at binary layer `2k + sh`, `sh` the depth's parity),
  the point rows (row `k + sh` holds slot `k`'s point, then `sh` zeros), the tables `depth_odd`,
  `four_bounds`, `four_rem`, the last slot's values and `gkr_sizes`;
* `vbgLay_slot`, `vbgLay_row`, `vbgLay_tab`: its runs;
* `readsAt_drop`: words past an offset of the stream.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters
open Common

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

/-- `gkr_sizes`' words. -/
def vbgSizesW : List E :=
  (List.range (guest_const% COUNT_BITS)).map (fun k ↦ word (vbgSz.getD k 0) 0) ++
    (List.range (guest_const% COUNT_BITS)).map (fun k ↦ word (vbgPt.getD k 0) 0)

/-- **`verify_bus_gkr`'s buffers' honest words it reads**: the slots of `layers` at `g^eL`, the
point rows at `g^eP`, `depth_odd` at `g^eO`, `four_bounds` at `g^eB`, `four_rem` at `g^eM`, the
last slot's values at `g^eV`, `gkr_sizes` at `g^eS`. -/
def vbgLay (depth : ℕ) (S : KeccakState) (xs : List E) (cur : E) (tl : ℕ → E)
    (eL eP eO eB eM eV eS : ℕ) : TLay :=
  (List.range (depth / 2 + depth % 2)).map (fun i ↦
    (eL + 6 * (2 * (i + 1 - depth % 2) + depth % 2),
      vbgSlotW S xs (depth % 2) cur tl (i + 1 - depth % 2))) ++
  (List.range (depth / 2 + depth % 2)).map (fun i ↦
    (eP + 40 * (i + 1),
      (gkSl S xs (depth % 2) (i + 1 - depth % 2)).2.1.point ++ List.replicate (depth % 2) 0)) ++
  [(eO, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ (k % 2)),
    (eB, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 8)),
    (eM, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 2 % 4)),
    (eV, (gkSl S xs (depth % 2) (depth / 2)).2.1.values), (eS, vbgSizesW)]

section Runs

variable {rd : Reader} {depth : ℕ} {S : KeccakState} {xs : List E} {cur : E} {tl : ℕ → E}
  {eL eP eO eB eM eV eS : ℕ}

/-- Slot `k`, `1 - sh ≤ k ≤ depth / 2`. -/
theorem vbgLay_slot (hm : MemLay rd (vbgLay depth S xs cur tl eL eP eO eB eM eV eS)) {k : ℕ}
    (hk1 : 1 ≤ k + depth % 2) (hk : k ≤ depth / 2) :
    ReadsAt rd (ofK (addressOfIndex eL) * gen ^ (6 * (2 * k + depth % 2)))
      (vbgSlotW S xs (depth % 2) cur tl k) := by
  rw [ofK_addr_mul_gen_pow]
  refine hm (eL + 6 * (2 * k + depth % 2), vbgSlotW S xs (depth % 2) cur tl k) ?_
  unfold vbgLay
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_map.mpr ⟨k + depth % 2 - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [show k + depth % 2 - 1 + 1 - depth % 2 = k by omega]

/-- Row `k + sh`: slot `k`'s point, then `sh` zeros. -/
theorem vbgLay_row (hm : MemLay rd (vbgLay depth S xs cur tl eL eP eO eB eM eV eS)) {k : ℕ}
    (hk1 : 1 ≤ k + depth % 2) (hk : k ≤ depth / 2) :
    ReadsAt rd (ofK (addressOfIndex eP) * gen ^ (40 * (k + depth % 2)))
      ((gkSl S xs (depth % 2) k).2.1.point ++ List.replicate (depth % 2) 0) := by
  rw [ofK_addr_mul_gen_pow]
  refine hm (eP + 40 * (k + depth % 2),
    (gkSl S xs (depth % 2) k).2.1.point ++ List.replicate (depth % 2) 0) ?_
  unfold vbgLay
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_map.mpr ⟨k + depth % 2 - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [show k + depth % 2 - 1 + 1 - depth % 2 = k by omega,
    show k + depth % 2 - 1 + 1 = k + depth % 2 by omega]

/-- The tables and the last slot's values. -/
theorem vbgLay_tab (hm : MemLay rd (vbgLay depth S xs cur tl eL eP eO eB eM eV eS)) :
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

end
end LeanVM.Guest.Functions.Tables
