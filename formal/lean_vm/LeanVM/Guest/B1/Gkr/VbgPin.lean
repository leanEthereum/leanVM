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
and conditions, the branch's condition and the dispatch's selector; and its decoration reads the
combiner `lam`, a challenge the body keeps and stores nowhere. `vbgFnW` is `verify_bus_gkr` with
these values as more parameters (`VbgPins`), so that a valuation its relation gives holds them.

* `vbgW_iff`: its condition (`VbgW`; `VbgFourW`, `VbgTwoW` the root-most layer at an even and an
  odd depth, `VbgTailW` the rest), `vc`, then the kernel compares;
* `vbgW_val`: a valuation of the pinned body, holding the pins;
* `vbgW_rel`: the pinned relation gives `verify_bus_gkr`'s.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The words of `verify_bus_gkr`'s pinned values, in the order of `vbgFnW`'s parameters: the
buffers (`layers`, `gkr_sizes`, `rounds`, `gkr_pts`, `depth_odd`, `four_bounds`, `four_rem`,
`leaves`), the size words `lsz`, `rsz`, `psz` and the pointers `rp`, `pp` they are read at, the
pointer `op` and the selector `oddg = g^(depth % 2)`, `start_g`, the root-most slot `nxt`, the
branch's condition `c223`, `n_four` and `rem_g` and their pointers `np`, `rp2`, the dispatch's
result `done`, the last slot `last`, the last point row `fpr`, the call's condition `c408` and
first argument `one`, the leaves' buffer `leaves` and the combiner `lam`. -/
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
  lam : E

/-- The pins as `vbgFnW`'s last arguments. -/
def VbgPins.vals (p : VbgPins) : List E :=
  [p.lsz, p.layers, p.sizes, p.rp, p.rsz, p.rounds, p.pp, p.psz, p.pts, p.odd, p.bnd, p.rem, p.op, p.oddg,
    p.start, p.nxt, p.c223, p.np, p.nfour, p.rp2, p.remg, p.done, p.last, p.fpr, p.c408, p.one, p.leaves, p.lam]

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
    .n (val% «verify_bus_gkr» "s28#1"), .n (val% «verify_bus_gkr» "n_four~0"),
    .n (val% «verify_bus_gkr» "n_four"), .n (val% «verify_bus_gkr» "rem_g~0"),
    .n (val% «verify_bus_gkr» "rem_g"), .n (val% «verify_bus_gkr» "done"),
    .n (val% «verify_bus_gkr» "last"), .n (val% «verify_bus_gkr» "final_point_row"),
    .n (val% «verify_bus_gkr» "s36#1"), .n (val% «verify_bus_gkr» "s36#2"),
    .n (val% «verify_bus_gkr» "leaves"),
    .n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s0#0")]

/-- A pinned value, by its place in `vbgPinVs`. -/
def vpv (i : ℕ) : V := vbgPinVs.getD i default

/-- A parameter of `verify_bus_gkr`. -/
noncomputable def vprm (i : ℕ) : V := (fn% «verify_bus_gkr»).params.getD i default

/-- `verify_bus_gkr` with its pinned values (`vbgPinVs`) as more parameters. -/
noncomputable def vbgFnW : Fn :=
  { fn% «verify_bus_gkr» with params := (fn% «verify_bus_gkr»).params ++ vbgPinVs }

/-- The rest, its values pinned: `n_four`, `rem_g`, the radix-four layers, the last slot, the
point's copy and the values' buffer. -/
def VbgTailW (rd : Reader) (gmu zeta tabs stream : E) (p : VbgPins) (rets : List E) : Prop :=
  p.np = p.bnd * gmu ∧ LoadHolds rd.read p.np 0 p.nfour ∧ p.rp2 = p.rem * gmu ∧
  LoadHolds rd.read p.rp2 0 p.remg ∧
  (∃ j, p.oddg = ofK (addressOfIndex j) ∧ ∃ (_ : j < 2),
    coreProgram.Rel rd [glsName 0, glsName 1][j]
      [p.layers, p.rounds, p.pts, p.nfour, p.remg, p.start, gmu, tabs, stream] [p.done]) ∧
  p.last = p.layers * vbgLast p.nfour p.remg p.start ∧
  ∃ x397, LoadHolds rd.read p.last 1 x397 ∧
  p.fpr = p.pts * pow40 (sqE (sqE p.nfour) * p.remg * gen) ∧
  p.c408 = 1 + gmu ∧ p.one = 1 ∧ IsInK p.c408 ∧
  (p.c408 ≠ 0 → coreProgram.Rel rd vbgLoopName [p.one, gmu, zeta, p.fpr] []) ∧
  ∃ x411, LoadHolds rd.read p.last 2 x411 ∧ LoadHolds rd.read p.leaves 0 x411 ∧
  ∃ x412, LoadHolds rd.read p.last 3 x412 ∧ LoadHolds rd.read p.leaves 1 x412 ∧
  ∃ x413, LoadHolds rd.read p.last 4 x413 ∧ LoadHolds rd.read p.leaves 2 x413 ∧
  ∃ x414, LoadHolds rd.read p.last 0 x414 ∧ [x414, x397, p.leaves] = rets

/-- The radix-four root layer (an even depth), its values pinned, then the rest. -/
def VbgFourW (rd : Reader) (cur x89 x94 x105 x107 gmu zeta tabs stream : E) (p : VbgPins)
    (rets : List E) : Prop :=
  ∃ x224, LoadHolds rd.read cur 2 x224 ∧ ∃ x228, LoadHolds rd.read cur 3 x228 ∧
  ∃ x232, LoadHolds rd.read cur 4 x232 ∧ ∃ x236, LoadHolds rd.read cur 5 x236 ∧ 3 ≤ 3 ∧
  ∃ x240 x241 x242,
    PermV rd [x224, word 0 1, x228, word 0 1, x232, word 0 1, x236, word 0 1, 0] x107 x240 x241 x242 ∧
  ∃ x243, LoadHolds rd.read cur 6 x243 ∧ ∃ x247, LoadHolds rd.read cur 7 x247 ∧
  ∃ x251, LoadHolds rd.read cur 8 x251 ∧ ∃ x255, LoadHolds rd.read cur 9 x255 ∧ 3 ≤ 3 ∧
  ∃ x259 x260 x261,
    PermV rd [x243, word 0 1, x247, word 0 1, x251, word 0 1, x255, word 0 1, 0] x242 x259 x260 x261 ∧
  ∃ x262, LoadHolds rd.read cur 10 x262 ∧ ∃ x266, LoadHolds rd.read cur 11 x266 ∧
  ∃ x270, LoadHolds rd.read cur 12 x270 ∧ ∃ x274, LoadHolds rd.read cur 13 x274 ∧
  x89 + x105 * (x89 + x105 * x94) + (x224 * x228 * x232 * x236 + x105 * (x243 * x247 * x251 * x255 +
    x105 * (x262 * x266 * x270 * x274 + x105 * 0))) = 0 ∧ 3 ≤ 3 ∧
  ∃ x294 x295 x296,
    PermV rd [x262, word 0 1, x266, word 0 1, x270, word 0 1, x274, word 0 1, 0] x261 x294 x295 x296 ∧
  3 ≤ 3 ∧ ∃ x297 x298 x299, PermV rd [0, 0, 0, 0, 0, 0, 0, 0, 0] x296 x297 x298 x299 ∧
  LoadHolds rd.read p.pts 40 x294 ∧ LoadHolds rd.read p.pts 41 x297 ∧
  LoadHolds rd.read p.nxt 0 x299 ∧ LoadHolds rd.read p.nxt 1 (cur * word 16384 0) ∧
  LoadHolds rd.read p.nxt 2 (glVal x224 x228 x232 x236 x294 x297) ∧
  LoadHolds rd.read p.nxt 3 (glVal x243 x247 x251 x255 x294 x297) ∧
  LoadHolds rd.read p.nxt 4 (glVal x262 x266 x270 x274 x294 x297) ∧
  LoadHolds rd.read p.nxt 5 (word 8 0) ∧
  VbgTailW rd gmu zeta tabs stream p rets

/-- The binary root layer (an odd depth), its values pinned, then the rest. -/
def VbgTwoW (rd : Reader) (cur x89 x94 x105 x107 gmu zeta tabs stream : E) (p : VbgPins)
    (rets : List E) : Prop :=
  ∃ x330, LoadHolds rd.read cur 2 x330 ∧ ∃ x334, LoadHolds rd.read cur 3 x334 ∧
  ∃ x338, LoadHolds rd.read cur 4 x338 ∧ ∃ x342, LoadHolds rd.read cur 5 x342 ∧ 3 ≤ 3 ∧
  ∃ x346 x347 x348,
    PermV rd [x330, word 0 1, x334, word 0 1, x338, word 0 1, x342, word 0 1, 0] x107 x346 x347 x348 ∧
  ∃ x349, LoadHolds rd.read cur 6 x349 ∧ ∃ x353, LoadHolds rd.read cur 7 x353 ∧
  x89 + x105 * (x89 + x105 * x94) + (x330 * x334 + x105 * (x338 * x342 + x105 * (x349 * x353 +
    x105 * 0))) = 0 ∧ 3 ≤ 3 ∧
  ∃ x367 x368 x369, PermV rd [x349, word 0 1, x353, word 0 1, 0, 0, 0, 0, 0] x348 x367 x368 x369 ∧
  LoadHolds rd.read p.pts 40 x367 ∧ LoadHolds rd.read p.pts 41 0 ∧
  LoadHolds rd.read p.nxt 0 x369 ∧ LoadHolds rd.read p.nxt 1 (cur * word 256 0) ∧
  LoadHolds rd.read p.nxt 2 (x330 + x367 * (x330 + x334)) ∧
  LoadHolds rd.read p.nxt 3 (x338 + x367 * (x338 + x342)) ∧
  LoadHolds rd.read p.nxt 4 (x349 + x367 * (x349 + x353)) ∧
  LoadHolds rd.read p.nxt 5 (word 8 0) ∧
  VbgTailW rd gmu zeta tabs stream p rets

/-- **`verify_bus_gkr`'s condition, its values pinned.** -/
def VbgW (rd : Reader) (fs0 cur gmu zeta tabs stream : E) (p : VbgPins) (rets : List E) : Prop :=
  p.lsz = sqE (sqE (gmu * word 4 0) * (gmu * word 4 0)) ∧ StoresV rd (vbgSizeStores p.sizes) (
  ∃ x80 x81, LoadHolds rd.read gmu 0 x81 ∧ word 4294967296 0 = gmu * x80 ∧
  ∃ x82, LoadHolds rd.read x80 0 x82 ∧
  p.rp = p.sizes * gmu ∧ LoadHolds rd.read p.rp 0 p.rsz ∧
  p.pp = p.sizes * gmu ∧ LoadHolds rd.read p.pp 33 p.psz ∧
  ∃ x89, LoadHolds rd.read cur 0 x89 ∧ ∃ x94, LoadHolds rd.read cur 1 x94 ∧
  ∃ x100, (x94 + 0) * x100 = 1 ∧ 3 ≤ 3 ∧
  ∃ x106 x107, PermV rd [x89, word 0 1, x94, word 0 1, 0, 0, 0, 0, 0] fs0 p.lam x106 x107 ∧
  LoadHolds rd.read p.odd 0 1 ∧ LoadHolds rd.read p.bnd 0 1 ∧ LoadHolds rd.read p.rem 0 1 ∧
  StoresV rd (vbgTabs p.odd p.bnd p.rem) (
  p.op = p.odd * gmu ∧ LoadHolds rd.read p.op 0 p.oddg ∧ word 4 0 = p.start * p.oddg ∧
  p.nxt = p.layers * sqE (sqE p.start * p.start) ∧ p.c223 = p.oddg + 1 ∧ IsInK p.c223 ∧
  (p.c223 = 0 → VbgFourW rd cur x89 x94 p.lam x107 gmu zeta tabs stream p rets) ∧
  (p.c223 ≠ 0 → VbgTwoW rd cur x89 x94 p.lam x107 gmu zeta tabs stream p rets)))

/-- **`verify_bus_gkr`'s body, its values pinned, is its condition.** -/
theorem vbgW_iff (rd : Reader) (fs0 cur gmu zeta tabs stream : E) (p : VbgPins) (rets : List E) :
    vbgFnW.Sem (coreProgram.Rel rd) rd ([fs0, cur, gmu, zeta, tabs, stream] ++ p.vals) rets ↔
      VbgW rd fs0 cur gmu zeta tabs stream p rets := by
  simp only [VbgPins.vals, List.cons_append, List.nil_append]
  unfold vbgFnW vbgPinVs
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

theorem vbgPinVs_length : vbgPinVs.length = 28 := rfl

theorem vbgPins_vals_length (p : VbgPins) : p.vals.length = 28 := rfl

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

/-- **The pinned relation gives `verify_bus_gkr`'s.** -/
theorem vbgW_rel {rd : Reader} {args : List E} {p : VbgPins} {rets : List E}
    (h : vbgFnW.Sem (coreProgram.Rel rd) rd (args ++ p.vals) rets) :
    coreProgram.Rel rd fn_idx% «verify_bus_gkr» args rets := by
  obtain ⟨σ, hp, -, hh⟩ := vbgW_val h
  exact (rel_iff_sem vbg_find args rets).mpr ⟨σ, hp, hh⟩

end
end LeanVM.Guest.B1.Tables
