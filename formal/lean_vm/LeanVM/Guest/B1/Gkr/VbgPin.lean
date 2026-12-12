/-
  LeanVM.Guest.B1.Gkr.VbgPin

  `verify_bus_gkr` with the values its placement reads as more parameters, and its condition.
-/

module

public import LeanVM.Guest.B1.Gkr.Vbg
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Vc
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_bus_gkr
import LeanVM.KernelRfl

/-!
# `verify_bus_gkr`, its placed values pinned

A placed completeness proof (`Budget.BoundedWalk`) reads the valuation at the values its path
places: the `HeapBuf`s' pointers and size words, the loads' pointers, the calls' arguments, results
and conditions, the branch's condition and the dispatch's selector. `vbgFnW` is `verify_bus_gkr`
with these values as more parameters (`VbgPins`), so that a valuation its relation gives holds
them.

* `vbgW_iff`: its condition (`VbgW`; `VbgFourW`, `VbgTwoW` the root-most layer at an even and an
  odd depth, `VbgTailW` the rest), `vc`, then the kernel compares;
* `vbgW_val`: a valuation of the pinned body, holding the pins.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The words of `verify_bus_gkr`'s pinned values, in the order of `vbgFnW`'s parameters: the
buffers (`layers`, `gkr_sizes`, `rounds`, `gkr_pts`, `depth_odd`, `four_bounds`, `four_rem`,
`leaves`), the size words `lsz`, `rsz`, `psz` and the pointers `rp`, `pp` they are read at, the
pointer `op` and the selector `oddg = g^(depth % 2)`, `start_g`, the root-most slot `nxt`, the
branch's condition `c223`, `n_four` and `rem_g` and their pointers `np`, `rp2`, the dispatch's
result `done`, the last slot `last`, the last point row `fpr`, the call's condition `c408` and
first argument `one` and the leaves' buffer `leaves`. -/
structure VbgPins where
  lsz : E
  layers : E
  sizes : E
  rp : E
  rsz : E
  rounds : E
  pp : E
  psz : E
  pts : E
  odd : E
  bnd : E
  rem : E
  op : E
  oddg : E
  start : E
  nxt : E
  c223 : E
  np : E
  nfour : E
  rp2 : E
  remg : E
  done : E
  last : E
  fpr : E
  c408 : E
  one : E
  leaves : E

/-- The pins as `vbgFnW`'s last arguments. -/
def VbgPins.vals (p : VbgPins) : List E :=
  [p.lsz, p.layers, p.sizes, p.rp, p.rsz, p.rounds, p.pp, p.psz, p.pts, p.odd, p.bnd, p.rem, p.op, p.oddg,
    p.start, p.nxt, p.c223, p.np, p.nfour, p.rp2, p.remg, p.done, p.last, p.fpr, p.c408, p.one, p.leaves]

/-- The pinned values. -/
def vbgPinVs : List V :=
  [.n (val% «verify_bus_gkr» "layers~4"), .n (val% «verify_bus_gkr» "layers"),
    .n (val% «verify_bus_gkr» "gkr_sizes"), .n (val% «verify_bus_gkr» "rounds~0"),
    .n (val% «verify_bus_gkr» "rounds~1"), .n (val% «verify_bus_gkr» "rounds"),
    .n (val% «verify_bus_gkr» "gkr_pts~0"), .n (val% «verify_bus_gkr» "gkr_pts~1"),
    .n (val% «verify_bus_gkr» "gkr_pts"), .n (val% «verify_bus_gkr» "depth_odd"),
    .n (val% «verify_bus_gkr» "four_bounds"), .n (val% «verify_bus_gkr» "four_rem"),
    .n (val% «verify_bus_gkr» "odd_g~0"), .n (val% «verify_bus_gkr» "odd_g"),
    .n (val% «verify_bus_gkr» "start_g"), .n (val% «verify_bus_gkr» "nxt"),
    .n (val% «verify_bus_gkr» "s27#1"), .n (val% «verify_bus_gkr» "n_four~0"),
    .n (val% «verify_bus_gkr» "n_four"), .n (val% «verify_bus_gkr» "rem_g~0"),
    .n (val% «verify_bus_gkr» "rem_g"), .n (val% «verify_bus_gkr» "done"),
    .n (val% «verify_bus_gkr» "last"), .n (val% «verify_bus_gkr» "final_point_row"),
    .n (val% «verify_bus_gkr» "s35#1"), .n (val% «verify_bus_gkr» "s35#2"),
    .n (val% «verify_bus_gkr» "leaves")]

/-- A pinned value, by its place in `vbgPinVs`. -/
def vpv (i : ℕ) : V := vbgPinVs.getD i default

/-- A parameter of `verify_bus_gkr`. -/
noncomputable def vprm (i : ℕ) : V := (fn% «verify_bus_gkr»).params.getD i default

/-- `verify_bus_gkr` with its pinned values (`vbgPinVs`) as more parameters. -/
noncomputable def vbgFnW : Fn :=
  { fn% «verify_bus_gkr» with params := (fn% «verify_bus_gkr»).params ++ vbgPinVs }

/-- The rest, its values pinned: `n_four`, `rem_g`, the radix-four layers, the last slot, the
point's copy and the values' buffer. -/
def VbgTailW (Cl : CallRel) (rd : Reader) (gmu zeta stream : E) (p : VbgPins) (rets : List E) : Prop :=
  p.np = p.bnd * gmu ∧ LoadHolds rd p.np 0 p.nfour ∧ p.rp2 = p.rem * gmu ∧
  LoadHolds rd p.rp2 0 p.remg ∧
  (∃ j, p.oddg = ofK (addressOfIndex j) ∧ ∃ (_ : j < 2),
    Cl [glsName 0, glsName 1][j]
      [p.layers, p.rounds, p.pts, p.nfour, p.remg, p.start, stream] [p.done]) ∧
  p.last = p.layers * vbgLast p.nfour p.remg p.start ∧
  ∃ x397, LoadHolds rd p.last 1 x397 ∧
  p.fpr = p.pts * pow40 (sqE (sqE p.nfour) * p.remg * gen) ∧
  p.c408 = 1 + gmu ∧ p.one = 1 ∧ IsInK p.c408 ∧
  (p.c408 ≠ 0 → Cl vbgLoopName [p.one, gmu, zeta, p.fpr] []) ∧
  ∃ x411, LoadHolds rd p.last 2 x411 ∧ LoadHolds rd p.leaves 0 x411 ∧
  ∃ x412, LoadHolds rd p.last 3 x412 ∧ LoadHolds rd p.leaves 1 x412 ∧
  ∃ x413, LoadHolds rd p.last 4 x413 ∧ LoadHolds rd p.leaves 2 x413 ∧
  ∃ x414, LoadHolds rd p.last 0 x414 ∧ [x414, x397, p.leaves] = rets

/-- The radix-four root layer (an even depth), from the combiner's state `C`, its values pinned,
then the rest. -/
def VbgFourW (Cl : CallRel) (rd : Reader) (fs0 cur x89 x94 : E) (C : KeccakState) (gmu zeta stream : E)
    (p : VbgPins) (rets : List E) : Prop :=
  ∃ x224, LoadHolds rd cur 2 x224 ∧ ∃ l224, IsInK l224 ∧ IsInK l224 ∧
  ∃ x228, LoadHolds rd cur 3 x228 ∧ ∃ l228, IsInK l228 ∧ IsInK l228 ∧
  ∃ x232, LoadHolds rd cur 4 x232 ∧ ∃ l232, IsInK l232 ∧ IsInK l232 ∧
  ∃ x236, LoadHolds rd cur 5 x236 ∧ ∃ l236, IsInK l236 ∧ IsInK l236 ∧
  PermFrom rd fs0 (scalarRate [x224, x228, x232, x236] [l224, l228, l232, l236] dsObserve ++ List.replicate 0 0) (some C) fun K0 ↦
  ∃ x243, LoadHolds rd cur 6 x243 ∧ ∃ l243, IsInK l243 ∧ IsInK l243 ∧
  ∃ x247, LoadHolds rd cur 7 x247 ∧ ∃ l247, IsInK l247 ∧ IsInK l247 ∧
  ∃ x251, LoadHolds rd cur 8 x251 ∧ ∃ l251, IsInK l251 ∧ IsInK l251 ∧
  ∃ x255, LoadHolds rd cur 9 x255 ∧ ∃ l255, IsInK l255 ∧ IsInK l255 ∧
  PermFrom rd fs0 (scalarRate [x243, x247, x251, x255] [l243, l247, l251, l255] dsObserve ++ List.replicate 0 0) (some K0) fun K1 ↦
  ∃ x262, LoadHolds rd cur 10 x262 ∧ ∃ l262, IsInK l262 ∧ IsInK l262 ∧
  ∃ x266, LoadHolds rd cur 11 x266 ∧ ∃ l266, IsInK l266 ∧ IsInK l266 ∧
  ∃ x270, LoadHolds rd cur 12 x270 ∧ ∃ l270, IsInK l270 ∧ IsInK l270 ∧
  ∃ x274, LoadHolds rd cur 13 x274 ∧ ∃ l274, IsInK l274 ∧ IsInK l274 ∧
  x89 + chCells C * (x89 + chCells C * x94) +
    (x224 * x228 * x232 * x236 + chCells C * (x243 * x247 * x251 * x255 +
      chCells C * (x262 * x266 * x270 * x274 + chCells C * 0))) = 0 ∧
  PermFrom rd fs0 (scalarRate [x262, x266, x270, x274] [l262, l266, l270, l274] dsObserve ++ List.replicate 0 0) (some K1) fun Y0 ↦
  PermFrom rd fs0 (tagRate []) (some Y0) fun Y1 ↦
  LoadHolds rd p.pts 40 (chCells Y0) ∧ LoadHolds rd p.pts 41 (chCells Y1) ∧
  RetRun rd Y1 fun k ↦ LoadHolds rd p.nxt 0 k ∧ LoadHolds rd p.nxt 1 (cur * word 16384 0) ∧
  LoadHolds rd p.nxt 2 (glVal x224 x228 x232 x236 (chCells Y0) (chCells Y1)) ∧
  LoadHolds rd p.nxt 3 (glVal x243 x247 x251 x255 (chCells Y0) (chCells Y1)) ∧
  LoadHolds rd p.nxt 4 (glVal x262 x266 x270 x274 (chCells Y0) (chCells Y1)) ∧
  LoadHolds rd p.nxt 5 (word 8 0) ∧
  VbgTailW Cl rd gmu zeta stream p rets

/-- The binary root layer (an odd depth), from the combiner's state `C`, its values pinned, then
the rest. -/
def VbgTwoW (Cl : CallRel) (rd : Reader) (fs0 cur x89 x94 : E) (C : KeccakState) (gmu zeta stream : E)
    (p : VbgPins) (rets : List E) : Prop :=
  ∃ x330, LoadHolds rd cur 2 x330 ∧ ∃ l330, IsInK l330 ∧ IsInK l330 ∧
  ∃ x334, LoadHolds rd cur 3 x334 ∧ ∃ l334, IsInK l334 ∧ IsInK l334 ∧
  ∃ x338, LoadHolds rd cur 4 x338 ∧ ∃ l338, IsInK l338 ∧ IsInK l338 ∧
  ∃ x342, LoadHolds rd cur 5 x342 ∧ ∃ l342, IsInK l342 ∧ IsInK l342 ∧
  PermFrom rd fs0 (scalarRate [x330, x334, x338, x342] [l330, l334, l338, l342] dsObserve ++ List.replicate 0 0) (some C) fun K0 ↦
  ∃ x349, LoadHolds rd cur 6 x349 ∧ ∃ l349, IsInK l349 ∧ IsInK l349 ∧
  ∃ x353, LoadHolds rd cur 7 x353 ∧ ∃ l353, IsInK l353 ∧ IsInK l353 ∧
  x89 + chCells C * (x89 + chCells C * x94) +
    (x330 * x334 + chCells C * (x338 * x342 + chCells C * (x349 * x353 +
      chCells C * 0))) = 0 ∧
  PermFrom rd fs0 (scalarRate [x349, x353] [l349, l353] dsObserve ++ List.replicate 4 0) (some K0) fun Y0 ↦
  LoadHolds rd p.pts 40 (chCells Y0) ∧ LoadHolds rd p.pts 41 0 ∧
  RetRun rd Y0 fun k ↦ LoadHolds rd p.nxt 0 k ∧ LoadHolds rd p.nxt 1 (cur * word 256 0) ∧
  LoadHolds rd p.nxt 2 (x330 + chCells Y0 * (x330 + x334)) ∧
  LoadHolds rd p.nxt 3 (x338 + chCells Y0 * (x338 + x342)) ∧
  LoadHolds rd p.nxt 4 (x349 + chCells Y0 * (x349 + x353)) ∧
  LoadHolds rd p.nxt 5 (word 8 0) ∧
  VbgTailW Cl rd gmu zeta stream p rets

/-- **`verify_bus_gkr`'s condition, its values pinned.** -/
def VbgW (Cl : CallRel) (rd : Reader) (fs0 cur gmu zeta stream : E) (p : VbgPins) (rets : List E) : Prop :=
  p.lsz = sqE (sqE (gmu * word 4 0) * (gmu * word 4 0)) ∧ StoresV rd (vbgSizeStores p.sizes) (
  ∃ x80 x81, LoadHolds rd gmu 0 x81 ∧ word 4294967296 0 = gmu * x80 ∧
  ∃ x82, LoadHolds rd x80 0 x82 ∧
  p.rp = p.sizes * gmu ∧ LoadHolds rd p.rp 0 p.rsz ∧
  p.pp = p.sizes * gmu ∧ LoadHolds rd p.pp 33 p.psz ∧
  ∃ x89, LoadHolds rd cur 0 x89 ∧ ∃ l89, IsInK l89 ∧ IsInK l89 ∧
  ∃ x94, LoadHolds rd cur 1 x94 ∧ ∃ l94, IsInK l94 ∧ IsInK l94 ∧
  ∃ x100, (x94 + 0) * x100 = 1 ∧
  PermFrom rd fs0 (scalarRate [x89, x94] [l89, l94] dsObserve ++ List.replicate 4 0) none fun C ↦
  LoadHolds rd p.odd 0 1 ∧ LoadHolds rd p.bnd 0 1 ∧ LoadHolds rd p.rem 0 1 ∧
  StoresV rd (vbgTabs p.odd p.bnd p.rem) (
  p.op = p.odd * gmu ∧ LoadHolds rd p.op 0 p.oddg ∧ word 4 0 = p.start * p.oddg ∧
  p.nxt = p.layers * sqE (sqE p.start * p.start) ∧ p.c223 = p.oddg + 1 ∧ IsInK p.c223 ∧
  (p.c223 = 0 → VbgFourW Cl rd fs0 cur x89 x94 C gmu zeta stream p rets) ∧
  (p.c223 ≠ 0 → VbgTwoW Cl rd fs0 cur x89 x94 C gmu zeta stream p rets)))

/-- **`verify_bus_gkr`'s body, its values pinned, is its condition.** -/
theorem vbgW_iff (Cl : CallRel) (rd : Reader) (fs0 cur gmu zeta stream : E) (p : VbgPins) (rets : List E) :
    vbgFnW.Sem Cl rd ([fs0, cur, gmu, zeta, stream] ++ p.vals) rets ↔
      VbgW Cl rd fs0 cur gmu zeta stream p rets := by
  simp only [VbgPins.vals, List.cons_append, List.nil_append]
  unfold vbgFnW vbgPinVs
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

theorem vbgPinVs_length : vbgPinVs.length = 27 := rfl

theorem vbgPins_vals_length (p : VbgPins) : p.vals.length = 27 := rfl

/-- **A valuation of the pinned body**: the parameters, the body, the pins. -/
theorem vbgW_val {C : CallRel} {rd : Reader} {args : List E} {p : VbgPins} {rets : List E}
    (h : vbgFnW.Sem C rd (args ++ p.vals) rets) :
    ∃ σ : Val, (fn% «verify_bus_gkr»).params.map σ = args ∧ vbgPinVs.map σ = p.vals ∧
      Stmt.HoldsList C rd σ (fn% «verify_bus_gkr»).body False (· = rets) := by
  obtain ⟨σ, hp, hh⟩ := h
  have hl : ((fn% «verify_bus_gkr»).params.map σ).length = args.length := by
    have := congrArg List.length hp
    simp only [vbgFnW, List.map_append, List.length_append, List.length_map, vbgPinVs_length,
      vbgPins_vals_length] at this
    simpa using by omega
  simp only [vbgFnW, List.map_append] at hp
  obtain ⟨h1, h2⟩ := List.append_inj hp hl
  exact ⟨σ, h1, h2, hh⟩

theorem vbg_find : coreProgram.find? fn_idx% «verify_bus_gkr» = some (fn% «verify_bus_gkr») :=
  coreProgram_find?_nth (j := idx% «verify_bus_gkr») (f := fn% «verify_bus_gkr») (by kernel_rfl)
    (by kernel_rfl)

end
end LeanVM.Guest.B1.Tables
