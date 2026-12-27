/-
  LeanVM.Guest.B1.LeanPcs.WalkT

  The expansion of `lean_pcs_walk` as a template over its count of windows.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ShakeT

/-!
# The template of `lean_pcs_walk`

`lean_pcs_walk(leaf, wins, rec, w)` (`LeanVM/Guest/Program/`) is inline: its statements are part of
every `lean_pcs_path` that walks. `leanPcsWalkT leaf wins rec w c` is its expansion from the first free value
`c`, a window `v < w` at `pwAt c v` (`pwWinT`):

* the window's order bits `wins[v]` loaded, and range checked below `g^(2^QW)`;
* from the second window on, the node above the window before, `walked·g^LEAN_PCS_TOP`;
* the dispatch on the order bits to `shake_window`'s specializations (`shakeWindowNames`), on the
  leaf's node for the first window, returning the window's run at the value `pwRun c v`;
* the run stored at `rec[v]`.

`pwEnd c w` is the first value after the walk. The walk returns the pointer `pwTop σ leaf c w` to
the node above its windows: the leaf for no window, else the last run moved by `LEAN_PCS_TOP`, a product
the compiler folds into the offsets of the loads that read it.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- Window `v`'s first value, the walk from `c`: six values for the first window, eight for each
later one. -/
def pwAt (c v : ℕ) : ℕ := if v = 0 then c else c + 8 * v - 2

/-- The value of window `v`'s run. -/
def pwRun (c v : ℕ) : ℕ := c + 8 * v + 5

/-- The first value after a walk of `w` windows from `c`. -/
def pwEnd (c w : ℕ) : ℕ := pwAt c w

/-- `g^LEAN_PCS_TOP`, by which a run's pointer moves to the node above its window. -/
def leanPcsTopW : E := E.ofLimbs (gpowK leanPcsTop) 0 0

/-- The node window `v` starts from: the leaf's, or the node above the window before. -/
def pwUp (leaf : V) (c v : ℕ) : V := if v = 0 then leaf else .n (pwAt c v + 6)

/-- **Window `v` of a walk** from `c`. -/
def pwWinT (leaf wins rec : V) (c v : ℕ) : List Stmt :=
  let n := pwAt c v
  [.atom (.load (.n n) wins v), .atom (.const (.n (n + 1)) (word (2 ^ 63) 0)),
    .atom (.rangeCheck (.n n) (.n (n + 2)) (.n (n + 3)) (.n (n + 4)) (.n (n + 1)))] ⧺
  (if v = 0 then []
    else [.atom (.const (.n (n + 5)) leanPcsTopW),
      .atom (.mul (.n (n + 6)) (.n (pwRun c (v - 1))) (.n (n + 5)))]) ⧺
  [.dispatch (.n n) shakeWindowNames [pwUp leaf c v] [.n (pwRun c v)],
    .atom (.load (.n (pwRun c v)) rec v)]

/-- **The expansion of `lean_pcs_walk`** over `w` windows, from the value `c`. -/
def leanPcsWalkT (leaf wins rec : V) (w c : ℕ) : List Stmt :=
  ((List.range w).map (pwWinT leaf wins rec c)).flatten

/-- The pointer to the node above `w` windows. -/
def pwTop (σ : Val) (leaf : V) (c w : ℕ) : E :=
  if w = 0 then σ leaf else σ (.n (pwRun c (w - 1))) * gen ^ leanPcsTop

end
end LeanVM.Guest.B1.LeanPcs
