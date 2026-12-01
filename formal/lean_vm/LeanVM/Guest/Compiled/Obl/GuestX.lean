/-
  LeanVM.Guest.Compiled.Obl.GuestX

  The guest's relational preconditions: the functions the table marks `ext`, and what each asks.
-/

module

public import LeanVM.Compiler.Sound.Obl.Check
public import LeanVM.Guest.WalkTags
public import LeanVM.Guest.Data.NameStrings

/-!
# The guest's `ext` preconditions

The preconditions not of the table's form (`Obl.Sig`) are relations between a function's arguments
and memory, B1's (`WalkWindows.lean`): the windows `opening_queries`' inline walk dispatches on, at
path depth `pd`, on which alone they depend.

* `loop pd base`: a loop helper of `opening_queries` on `[x, N, positions, qptrs, …]`, the walk from
  `x` to `N` (`WinWalk2P` at level `0`, `base = 1`, else `WinWalkP`) on `qptrs` and `x ≠ N`;
* `main pd base`: an `opening_queries` specialization on `[…, qptrs, N, odd_g]` (arguments `6`, `7`,
  `8`): deeper the walk from `1` (`WinWalkP`), at level `0` `OqStartP` for the `odd` that `odd_g` is;
* `lq n odd base d cd`: a `level_queries` specialization, `OqMainWins` on its window pointers
  (argument `5`) at `N = g^n`, what it hands its `opening_queries` with `N = g^n`, `odd_g = g^odd`
  (`n` the loop's iterations: the queries but an odd first, halved at level `0`), the path depth
  `pd = d - cd`.

`xTab` lists the functions by index (written by `lake exe guest-oblgen`, from `GuestXTab`'s
families), `guestX` is the precondition `UOf` takes for them.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol.Verifier

@[expose] public section

/-- What an `ext` function asks of its arguments. -/
inductive XSpec where
  | loop (pd base : Nat)
  | main (pd base : Nat)
  | lq (n odd base d cd : Nat)
  deriving DecidableEq, Repr

/-- The walk of a loop helper from `x` to `N` on `t`. -/
def LoopWalk (rd : Reader) (pd base : Nat) (t x N : E) : Prop :=
  if base = 1 then WinWalk2P rd pd t x N else WinWalkP rd pd t x N

/-- A specialization's walk on its window pointers `t`, `N = n_iters_g` and `u = odd_g`: deeper
from `1`; at level `0` `OqStartP` for the `odd` that `u` is. -/
def MainWalk (rd : Reader) (pd base : Nat) (t N u : E) : Prop :=
  if base = 1 then ∃ odd, u = gen ^ odd ∧ OqStartP rd pd odd t N u else WinWalkP rd pd t 1 N

/-- **What an `ext` function asks** of its argument words `a`. -/
def XSpec.Holds (rd : Reader) (a : List E) : XSpec → Prop
  | .loop pd base => LoopWalk rd pd base (a.getD 3 0) (a.getD 0 0) (a.getD 1 0) ∧ a.getD 0 0 ≠ a.getD 1 0
  | .main pd base => MainWalk rd pd base (a.getD 6 0) (a.getD 7 0) (a.getD 8 0)
  | .lq n odd base d cd => OqMainWins rd d cd odd base (a.getD 5 0) (gen ^ n)

/-- **The guest's `ext` functions** and what each asks. -/
def xTab : List (FnId × XSpec) := [
    (fn_idx% «opening_queries__L1_L6_L32_L12_L0_L0_L0_L0_L0», .main 12 1),
    (fn_idx% «opening_queries__L0_L4_L16_L12_L0_L0_L0_L0_L0», .main 12 0),
    (fn_idx% «opening_queries__L0_L4_L16_L6_L0_L0_L0_L0_L0», .main 6 0),
    (fn_idx% «opening_queries__L0_L4_L16_L6_L2_L3_L8_L3_L1», .main 6 0),
    (fn_idx% «opening_queries__L0_L4_L16_L12_L2_L3_L8_L3_L1», .main 12 0),
    (fn_idx% «opening_queries__L0_L4_L16_L6_L3_L6_L12_L4_L1», .main 6 0),
    (fn_idx% «opening_queries__L0_L4_L16_L12_L3_L6_L12_L4_L1», .main 12 0),
    (fn_idx% «opening_queries__L1_L6_L32_L18_L0_L0_L0_L0_L0», .main 18 1),
    (fn_idx% «opening_queries__L0_L4_L16_L12_L4_L10_L20_L5_L1», .main 12 0),
    (fn_idx% «opening_queries__L0_L4_L16_L18_L0_L0_L0_L0_L0», .main 18 0),
    (fn_idx% «opening_queries__L0_L4_L16_L12_L5_L15_L36_L6_L1», .main 12 0),
    (fn_idx% «opening_queries__L0_L4_L16_L18_L4_L10_L20_L5_L1», .main 18 0),
    (fn_idx% «opening_queries__L0_L4_L16_L18_L5_L15_L36_L6_L1», .main 18 0),
    (fn_idx% «opening_queries__L1_L6_L32_L24_L0_L0_L0_L0_L0», .main 24 1),
    (fn_idx% «opening_queries__L0_L4_L16_L18_L2_L3_L8_L3_L1», .main 18 0),
    (fn_idx% «opening_queries__L0_L4_L16_L24_L0_L0_L0_L0_L0», .main 24 0),
    (fn_idx% «opening_queries__L0_L4_L16_L18_L3_L6_L12_L4_L1», .main 18 0),
    (fn_idx% «opening_queries__L1_L6_L32_L12_L0_L0_L0_L0_L0_loop0», .loop 12 1),
    (fn_idx% «opening_queries__L0_L4_L16_L12_L0_L0_L0_L0_L0_loop0», .loop 12 0),
    (fn_idx% «opening_queries__L0_L4_L16_L6_L0_L0_L0_L0_L0_loop0», .loop 6 0),
    (fn_idx% «opening_queries__L0_L4_L16_L6_L2_L3_L8_L3_L1_loop0», .loop 6 0),
    (fn_idx% «opening_queries__L0_L4_L16_L12_L2_L3_L8_L3_L1_loop0», .loop 12 0),
    (fn_idx% «opening_queries__L0_L4_L16_L6_L3_L6_L12_L4_L1_loop0», .loop 6 0),
    (fn_idx% «opening_queries__L0_L4_L16_L12_L3_L6_L12_L4_L1_loop0», .loop 12 0),
    (fn_idx% «opening_queries__L1_L6_L32_L18_L0_L0_L0_L0_L0_loop0», .loop 18 1),
    (fn_idx% «opening_queries__L0_L4_L16_L12_L4_L10_L20_L5_L1_loop0», .loop 12 0),
    (fn_idx% «opening_queries__L0_L4_L16_L18_L0_L0_L0_L0_L0_loop0», .loop 18 0),
    (fn_idx% «opening_queries__L0_L4_L16_L12_L5_L15_L36_L6_L1_loop0», .loop 12 0),
    (fn_idx% «opening_queries__L0_L4_L16_L18_L4_L10_L20_L5_L1_loop0», .loop 18 0),
    (fn_idx% «opening_queries__L0_L4_L16_L18_L5_L15_L36_L6_L1_loop0», .loop 18 0),
    (fn_idx% «opening_queries__L1_L6_L32_L24_L0_L0_L0_L0_L0_loop0», .loop 24 1),
    (fn_idx% «opening_queries__L0_L4_L16_L18_L2_L3_L8_L3_L1_loop0», .loop 18 0),
    (fn_idx% «opening_queries__L0_L4_L16_L24_L0_L0_L0_L0_L0_loop0», .loop 24 0),
    (fn_idx% «opening_queries__L0_L4_L16_L18_L3_L6_L12_L4_L1_loop0», .loop 18 0),
    (fn_idx% «level_queries__L219_L1_L6_L32_L15_L3_L0_L0_L0_L0», .lq 109 1 1 15 3),
    (fn_idx% «level_queries__L109_L1_L6_L32_L16_L4_L0_L0_L0_L0», .lq 54 1 1 16 4),
    (fn_idx% «level_queries__L73_L1_L6_L32_L17_L5_L0_L0_L0_L0», .lq 36 1 1 17 5),
    (fn_idx% «level_queries__L55_L1_L6_L32_L18_L6_L0_L0_L0_L0», .lq 27 1 1 18 6),
    (fn_idx% «level_queries__L55_L0_L4_L16_L14_L2_L0_L0_L0_L0», .lq 55 0 0 14 2),
    (fn_idx% «level_queries__L44_L0_L4_L16_L15_L3_L0_L0_L0_L0», .lq 44 0 0 15 3),
    (fn_idx% «level_queries__L37_L0_L4_L16_L16_L4_L0_L0_L0_L0», .lq 37 0 0 16 4),
    (fn_idx% «level_queries__L32_L0_L4_L16_L17_L5_L0_L0_L0_L0», .lq 32 0 0 17 5),
    (fn_idx% «level_queries__L33_L0_L4_L16_L13_L7_L0_L0_L0_L0», .lq 33 0 0 13 7),
    (fn_idx% «level_queries__L29_L0_L4_L16_L14_L2_L0_L0_L0_L0», .lq 29 0 0 14 2),
    (fn_idx% «level_queries__L25_L0_L4_L16_L15_L3_L0_L0_L0_L0», .lq 25 0 0 15 3),
    (fn_idx% «level_queries__L23_L0_L4_L16_L16_L4_L0_L0_L0_L0», .lq 23 0 0 16 4),
    (fn_idx% «level_queries__L27_L0_L4_L16_L12_L6_L2_L8_L3_L1», .lq 27 0 0 12 6),
    (fn_idx% «level_queries__L24_L0_L4_L16_L13_L7_L2_L8_L3_L1», .lq 24 0 0 13 7),
    (fn_idx% «level_queries__L22_L0_L4_L16_L14_L2_L2_L8_L3_L1», .lq 22 0 0 14 2),
    (fn_idx% «level_queries__L20_L0_L4_L16_L15_L3_L2_L8_L3_L1», .lq 20 0 0 15 3),
    (fn_idx% «level_queries__L218_L1_L6_L32_L16_L4_L0_L0_L0_L0», .lq 109 0 1 16 4),
    (fn_idx% «level_queries__L109_L1_L6_L32_L17_L5_L0_L0_L0_L0», .lq 54 1 1 17 5),
    (fn_idx% «level_queries__L73_L1_L6_L32_L18_L6_L0_L0_L0_L0», .lq 36 1 1 18 6),
    (fn_idx% «level_queries__L55_L1_L6_L32_L19_L7_L0_L0_L0_L0», .lq 27 1 1 19 7),
    (fn_idx% «level_queries__L55_L0_L4_L16_L15_L3_L0_L0_L0_L0», .lq 55 0 0 15 3),
    (fn_idx% «level_queries__L44_L0_L4_L16_L16_L4_L0_L0_L0_L0», .lq 44 0 0 16 4),
    (fn_idx% «level_queries__L37_L0_L4_L16_L17_L5_L0_L0_L0_L0», .lq 37 0 0 17 5),
    (fn_idx% «level_queries__L32_L0_L4_L16_L18_L6_L0_L0_L0_L0», .lq 32 0 0 18 6),
    (fn_idx% «level_queries__L32_L0_L4_L16_L14_L2_L0_L0_L0_L0», .lq 32 0 0 14 2),
    (fn_idx% «level_queries__L28_L0_L4_L16_L15_L3_L0_L0_L0_L0», .lq 28 0 0 15 3),
    (fn_idx% «level_queries__L25_L0_L4_L16_L16_L4_L0_L0_L0_L0», .lq 25 0 0 16 4),
    (fn_idx% «level_queries__L23_L0_L4_L16_L17_L5_L0_L0_L0_L0», .lq 23 0 0 17 5),
    (fn_idx% «level_queries__L25_L0_L4_L16_L13_L7_L3_L12_L4_L1», .lq 25 0 0 13 7),
    (fn_idx% «level_queries__L23_L0_L4_L16_L14_L2_L3_L12_L4_L1», .lq 23 0 0 14 2),
    (fn_idx% «level_queries__L20_L0_L4_L16_L15_L3_L3_L12_L4_L1», .lq 20 0 0 15 3),
    (fn_idx% «level_queries__L19_L0_L4_L16_L16_L4_L3_L12_L4_L1», .lq 19 0 0 16 4),
    (fn_idx% «level_queries__L218_L1_L6_L32_L17_L5_L0_L0_L0_L0», .lq 109 0 1 17 5),
    (fn_idx% «level_queries__L109_L1_L6_L32_L18_L6_L0_L0_L0_L0», .lq 54 1 1 18 6),
    (fn_idx% «level_queries__L73_L1_L6_L32_L19_L7_L0_L0_L0_L0», .lq 36 1 1 19 7),
    (fn_idx% «level_queries__L55_L1_L6_L32_L20_L2_L0_L0_L0_L0», .lq 27 1 1 20 2),
    (fn_idx% «level_queries__L55_L0_L4_L16_L16_L4_L0_L0_L0_L0», .lq 55 0 0 16 4),
    (fn_idx% «level_queries__L44_L0_L4_L16_L17_L5_L0_L0_L0_L0», .lq 44 0 0 17 5),
    (fn_idx% «level_queries__L37_L0_L4_L16_L18_L6_L0_L0_L0_L0», .lq 37 0 0 18 6),
    (fn_idx% «level_queries__L32_L0_L4_L16_L19_L7_L0_L0_L0_L0», .lq 32 0 0 19 7),
    (fn_idx% «level_queries__L32_L0_L4_L16_L15_L3_L0_L0_L0_L0», .lq 32 0 0 15 3),
    (fn_idx% «level_queries__L28_L0_L4_L16_L16_L4_L0_L0_L0_L0», .lq 28 0 0 16 4),
    (fn_idx% «level_queries__L25_L0_L4_L16_L17_L5_L0_L0_L0_L0», .lq 25 0 0 17 5),
    (fn_idx% «level_queries__L23_L0_L4_L16_L18_L6_L0_L0_L0_L0», .lq 23 0 0 18 6),
    (fn_idx% «level_queries__L24_L0_L4_L16_L14_L2_L4_L20_L5_L1», .lq 24 0 0 14 2),
    (fn_idx% «level_queries__L22_L0_L4_L16_L15_L3_L4_L20_L5_L1», .lq 22 0 0 15 3),
    (fn_idx% «level_queries__L20_L0_L4_L16_L16_L4_L4_L20_L5_L1», .lq 20 0 0 16 4),
    (fn_idx% «level_queries__L18_L0_L4_L16_L17_L5_L4_L20_L5_L1», .lq 18 0 0 17 5),
    (fn_idx% «level_queries__L218_L1_L6_L32_L18_L6_L0_L0_L0_L0», .lq 109 0 1 18 6),
    (fn_idx% «level_queries__L109_L1_L6_L32_L19_L7_L0_L0_L0_L0», .lq 54 1 1 19 7),
    (fn_idx% «level_queries__L73_L1_L6_L32_L20_L2_L0_L0_L0_L0», .lq 36 1 1 20 2),
    (fn_idx% «level_queries__L55_L1_L6_L32_L21_L3_L0_L0_L0_L0», .lq 27 1 1 21 3),
    (fn_idx% «level_queries__L55_L0_L4_L16_L17_L5_L0_L0_L0_L0», .lq 55 0 0 17 5),
    (fn_idx% «level_queries__L44_L0_L4_L16_L18_L6_L0_L0_L0_L0», .lq 44 0 0 18 6),
    (fn_idx% «level_queries__L37_L0_L4_L16_L19_L7_L0_L0_L0_L0», .lq 37 0 0 19 7),
    (fn_idx% «level_queries__L32_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 32 0 0 20 2),
    (fn_idx% «level_queries__L32_L0_L4_L16_L16_L4_L0_L0_L0_L0», .lq 32 0 0 16 4),
    (fn_idx% «level_queries__L28_L0_L4_L16_L17_L5_L0_L0_L0_L0», .lq 28 0 0 17 5),
    (fn_idx% «level_queries__L25_L0_L4_L16_L18_L6_L0_L0_L0_L0», .lq 25 0 0 18 6),
    (fn_idx% «level_queries__L23_L0_L4_L16_L19_L7_L0_L0_L0_L0», .lq 23 0 0 19 7),
    (fn_idx% «level_queries__L23_L0_L4_L16_L15_L3_L5_L36_L6_L1», .lq 23 0 0 15 3),
    (fn_idx% «level_queries__L21_L0_L4_L16_L16_L4_L5_L36_L6_L1», .lq 21 0 0 16 4),
    (fn_idx% «level_queries__L19_L0_L4_L16_L17_L5_L5_L36_L6_L1», .lq 19 0 0 17 5),
    (fn_idx% «level_queries__L18_L0_L4_L16_L18_L6_L5_L36_L6_L1», .lq 18 0 0 18 6),
    (fn_idx% «level_queries__L218_L1_L6_L32_L19_L7_L0_L0_L0_L0», .lq 109 0 1 19 7),
    (fn_idx% «level_queries__L109_L1_L6_L32_L20_L2_L0_L0_L0_L0», .lq 54 1 1 20 2),
    (fn_idx% «level_queries__L73_L1_L6_L32_L21_L3_L0_L0_L0_L0», .lq 36 1 1 21 3),
    (fn_idx% «level_queries__L55_L1_L6_L32_L22_L4_L0_L0_L0_L0», .lq 27 1 1 22 4),
    (fn_idx% «level_queries__L55_L0_L4_L16_L18_L6_L0_L0_L0_L0», .lq 55 0 0 18 6),
    (fn_idx% «level_queries__L44_L0_L4_L16_L19_L7_L0_L0_L0_L0», .lq 44 0 0 19 7),
    (fn_idx% «level_queries__L37_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 37 0 0 20 2),
    (fn_idx% «level_queries__L32_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 32 0 0 21 3),
    (fn_idx% «level_queries__L28_L0_L4_L16_L18_L6_L0_L0_L0_L0», .lq 28 0 0 18 6),
    (fn_idx% «level_queries__L25_L0_L4_L16_L19_L7_L0_L0_L0_L0», .lq 25 0 0 19 7),
    (fn_idx% «level_queries__L23_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 23 0 0 20 2),
    (fn_idx% «level_queries__L21_L0_L4_L16_L17_L5_L0_L0_L0_L0», .lq 21 0 0 17 5),
    (fn_idx% «level_queries__L19_L0_L4_L16_L18_L6_L0_L0_L0_L0», .lq 19 0 0 18 6),
    (fn_idx% «level_queries__L18_L0_L4_L16_L19_L7_L0_L0_L0_L0», .lq 18 0 0 19 7),
    (fn_idx% «level_queries__L18_L0_L4_L16_L16_L4_L2_L8_L3_L1», .lq 18 0 0 16 4),
    (fn_idx% «level_queries__L17_L0_L4_L16_L17_L5_L2_L8_L3_L1», .lq 17 0 0 17 5),
    (fn_idx% «level_queries__L16_L0_L4_L16_L18_L6_L2_L8_L3_L1», .lq 16 0 0 18 6),
    (fn_idx% «level_queries__L218_L1_L6_L32_L20_L8_L0_L0_L0_L0», .lq 109 0 1 20 8),
    (fn_idx% «level_queries__L109_L1_L6_L32_L21_L3_L0_L0_L0_L0», .lq 54 1 1 21 3),
    (fn_idx% «level_queries__L73_L1_L6_L32_L22_L4_L0_L0_L0_L0», .lq 36 1 1 22 4),
    (fn_idx% «level_queries__L55_L1_L6_L32_L23_L5_L0_L0_L0_L0», .lq 27 1 1 23 5),
    (fn_idx% «level_queries__L55_L0_L4_L16_L19_L7_L0_L0_L0_L0», .lq 55 0 0 19 7),
    (fn_idx% «level_queries__L44_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 44 0 0 20 2),
    (fn_idx% «level_queries__L37_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 37 0 0 21 3),
    (fn_idx% «level_queries__L32_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 32 0 0 22 4),
    (fn_idx% «level_queries__L28_L0_L4_L16_L19_L7_L0_L0_L0_L0», .lq 28 0 0 19 7),
    (fn_idx% «level_queries__L25_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 25 0 0 20 2),
    (fn_idx% «level_queries__L23_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 23 0 0 21 3),
    (fn_idx% «level_queries__L21_L0_L4_L16_L18_L6_L0_L0_L0_L0», .lq 21 0 0 18 6),
    (fn_idx% «level_queries__L19_L0_L4_L16_L19_L7_L0_L0_L0_L0», .lq 19 0 0 19 7),
    (fn_idx% «level_queries__L18_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 18 0 0 20 2),
    (fn_idx% «level_queries__L17_L0_L4_L16_L17_L5_L3_L12_L4_L1», .lq 17 0 0 17 5),
    (fn_idx% «level_queries__L16_L0_L4_L16_L18_L6_L3_L12_L4_L1», .lq 16 0 0 18 6),
    (fn_idx% «level_queries__L15_L0_L4_L16_L19_L7_L3_L12_L4_L1», .lq 15 0 0 19 7),
    (fn_idx% «level_queries__L218_L1_L6_L32_L21_L3_L0_L0_L0_L0», .lq 109 0 1 21 3),
    (fn_idx% «level_queries__L109_L1_L6_L32_L22_L4_L0_L0_L0_L0», .lq 54 1 1 22 4),
    (fn_idx% «level_queries__L73_L1_L6_L32_L23_L5_L0_L0_L0_L0», .lq 36 1 1 23 5),
    (fn_idx% «level_queries__L55_L1_L6_L32_L24_L6_L0_L0_L0_L0», .lq 27 1 1 24 6),
    (fn_idx% «level_queries__L55_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 55 0 0 20 2),
    (fn_idx% «level_queries__L44_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 44 0 0 21 3),
    (fn_idx% «level_queries__L37_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 37 0 0 22 4),
    (fn_idx% «level_queries__L32_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 32 0 0 23 5),
    (fn_idx% «level_queries__L28_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 28 0 0 20 2),
    (fn_idx% «level_queries__L25_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 25 0 0 21 3),
    (fn_idx% «level_queries__L23_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 23 0 0 22 4),
    (fn_idx% «level_queries__L21_L0_L4_L16_L19_L7_L0_L0_L0_L0», .lq 21 0 0 19 7),
    (fn_idx% «level_queries__L19_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 19 0 0 20 2),
    (fn_idx% «level_queries__L18_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 18 0 0 21 3),
    (fn_idx% «level_queries__L17_L0_L4_L16_L18_L6_L4_L20_L5_L1», .lq 17 0 0 18 6),
    (fn_idx% «level_queries__L16_L0_L4_L16_L19_L7_L4_L20_L5_L1», .lq 16 0 0 19 7),
    (fn_idx% «level_queries__L15_L0_L4_L16_L20_L2_L4_L20_L5_L1», .lq 15 0 0 20 2),
    (fn_idx% «level_queries__L218_L1_L6_L32_L22_L4_L0_L0_L0_L0», .lq 109 0 1 22 4),
    (fn_idx% «level_queries__L109_L1_L6_L32_L23_L5_L0_L0_L0_L0», .lq 54 1 1 23 5),
    (fn_idx% «level_queries__L73_L1_L6_L32_L24_L6_L0_L0_L0_L0», .lq 36 1 1 24 6),
    (fn_idx% «level_queries__L55_L1_L6_L32_L25_L7_L0_L0_L0_L0», .lq 27 1 1 25 7),
    (fn_idx% «level_queries__L55_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 55 0 0 21 3),
    (fn_idx% «level_queries__L44_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 44 0 0 22 4),
    (fn_idx% «level_queries__L37_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 37 0 0 23 5),
    (fn_idx% «level_queries__L32_L0_L4_L16_L24_L6_L0_L0_L0_L0», .lq 32 0 0 24 6),
    (fn_idx% «level_queries__L28_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 28 0 0 21 3),
    (fn_idx% «level_queries__L25_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 25 0 0 22 4),
    (fn_idx% «level_queries__L23_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 23 0 0 23 5),
    (fn_idx% «level_queries__L21_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 21 0 0 20 2),
    (fn_idx% «level_queries__L19_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 19 0 0 21 3),
    (fn_idx% «level_queries__L18_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 18 0 0 22 4),
    (fn_idx% «level_queries__L17_L0_L4_L16_L19_L7_L5_L36_L6_L1», .lq 17 0 0 19 7),
    (fn_idx% «level_queries__L16_L0_L4_L16_L20_L2_L5_L36_L6_L1», .lq 16 0 0 20 2),
    (fn_idx% «level_queries__L15_L0_L4_L16_L21_L3_L5_L36_L6_L1», .lq 15 0 0 21 3),
    (fn_idx% «level_queries__L218_L1_L6_L32_L23_L5_L0_L0_L0_L0», .lq 109 0 1 23 5),
    (fn_idx% «level_queries__L109_L1_L6_L32_L24_L6_L0_L0_L0_L0», .lq 54 1 1 24 6),
    (fn_idx% «level_queries__L73_L1_L6_L32_L25_L7_L0_L0_L0_L0», .lq 36 1 1 25 7),
    (fn_idx% «level_queries__L55_L1_L6_L32_L26_L2_L0_L0_L0_L0», .lq 27 1 1 26 2),
    (fn_idx% «level_queries__L55_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 55 0 0 22 4),
    (fn_idx% «level_queries__L44_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 44 0 0 23 5),
    (fn_idx% «level_queries__L37_L0_L4_L16_L24_L6_L0_L0_L0_L0», .lq 37 0 0 24 6),
    (fn_idx% «level_queries__L32_L0_L4_L16_L25_L7_L0_L0_L0_L0», .lq 32 0 0 25 7),
    (fn_idx% «level_queries__L28_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 28 0 0 22 4),
    (fn_idx% «level_queries__L25_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 25 0 0 23 5),
    (fn_idx% «level_queries__L23_L0_L4_L16_L24_L6_L0_L0_L0_L0», .lq 23 0 0 24 6),
    (fn_idx% «level_queries__L21_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 21 0 0 21 3),
    (fn_idx% «level_queries__L19_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 19 0 0 22 4),
    (fn_idx% «level_queries__L18_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 18 0 0 23 5),
    (fn_idx% «level_queries__L17_L0_L4_L16_L20_L2_L0_L0_L0_L0», .lq 17 0 0 20 2),
    (fn_idx% «level_queries__L16_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 16 0 0 21 3),
    (fn_idx% «level_queries__L15_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 15 0 0 22 4),
    (fn_idx% «level_queries__L15_L0_L4_L16_L19_L7_L2_L8_L3_L1», .lq 15 0 0 19 7),
    (fn_idx% «level_queries__L15_L0_L4_L16_L20_L2_L2_L8_L3_L1», .lq 15 0 0 20 2),
    (fn_idx% «level_queries__L14_L0_L4_L16_L21_L3_L2_L8_L3_L1», .lq 14 0 0 21 3),
    (fn_idx% «level_queries__L218_L1_L6_L32_L24_L6_L0_L0_L0_L0», .lq 109 0 1 24 6),
    (fn_idx% «level_queries__L109_L1_L6_L32_L25_L7_L0_L0_L0_L0», .lq 54 1 1 25 7),
    (fn_idx% «level_queries__L73_L1_L6_L32_L26_L2_L0_L0_L0_L0», .lq 36 1 1 26 2),
    (fn_idx% «level_queries__L55_L1_L6_L32_L27_L3_L0_L0_L0_L0», .lq 27 1 1 27 3),
    (fn_idx% «level_queries__L55_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 55 0 0 23 5),
    (fn_idx% «level_queries__L44_L0_L4_L16_L24_L6_L0_L0_L0_L0», .lq 44 0 0 24 6),
    (fn_idx% «level_queries__L37_L0_L4_L16_L25_L7_L0_L0_L0_L0», .lq 37 0 0 25 7),
    (fn_idx% «level_queries__L32_L0_L4_L16_L26_L2_L0_L0_L0_L0», .lq 32 0 0 26 2),
    (fn_idx% «level_queries__L28_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 28 0 0 23 5),
    (fn_idx% «level_queries__L25_L0_L4_L16_L24_L6_L0_L0_L0_L0», .lq 25 0 0 24 6),
    (fn_idx% «level_queries__L23_L0_L4_L16_L25_L7_L0_L0_L0_L0», .lq 23 0 0 25 7),
    (fn_idx% «level_queries__L21_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 21 0 0 22 4),
    (fn_idx% «level_queries__L19_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 19 0 0 23 5),
    (fn_idx% «level_queries__L18_L0_L4_L16_L24_L6_L0_L0_L0_L0», .lq 18 0 0 24 6),
    (fn_idx% «level_queries__L17_L0_L4_L16_L21_L3_L0_L0_L0_L0», .lq 17 0 0 21 3),
    (fn_idx% «level_queries__L16_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 16 0 0 22 4),
    (fn_idx% «level_queries__L16_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 16 0 0 23 5),
    (fn_idx% «level_queries__L15_L0_L4_L16_L20_L2_L3_L12_L4_L1», .lq 15 0 0 20 2),
    (fn_idx% «level_queries__L14_L0_L4_L16_L21_L3_L3_L12_L4_L1», .lq 14 0 0 21 3),
    (fn_idx% «level_queries__L14_L0_L4_L16_L22_L4_L3_L12_L4_L1», .lq 14 0 0 22 4),
    (fn_idx% «level_queries__L218_L1_L6_L32_L25_L7_L0_L0_L0_L0», .lq 109 0 1 25 7),
    (fn_idx% «level_queries__L109_L1_L6_L32_L26_L2_L0_L0_L0_L0», .lq 54 1 1 26 2),
    (fn_idx% «level_queries__L73_L1_L6_L32_L27_L3_L0_L0_L0_L0», .lq 36 1 1 27 3),
    (fn_idx% «level_queries__L55_L1_L6_L32_L28_L4_L0_L0_L0_L0», .lq 27 1 1 28 4),
    (fn_idx% «level_queries__L55_L0_L4_L16_L24_L6_L0_L0_L0_L0», .lq 55 0 0 24 6),
    (fn_idx% «level_queries__L44_L0_L4_L16_L25_L7_L0_L0_L0_L0», .lq 44 0 0 25 7),
    (fn_idx% «level_queries__L37_L0_L4_L16_L26_L2_L0_L0_L0_L0», .lq 37 0 0 26 2),
    (fn_idx% «level_queries__L32_L0_L4_L16_L27_L3_L0_L0_L0_L0», .lq 32 0 0 27 3),
    (fn_idx% «level_queries__L28_L0_L4_L16_L24_L6_L0_L0_L0_L0», .lq 28 0 0 24 6),
    (fn_idx% «level_queries__L25_L0_L4_L16_L25_L7_L0_L0_L0_L0», .lq 25 0 0 25 7),
    (fn_idx% «level_queries__L23_L0_L4_L16_L26_L2_L0_L0_L0_L0», .lq 23 0 0 26 2),
    (fn_idx% «level_queries__L21_L0_L4_L16_L23_L5_L0_L0_L0_L0», .lq 21 0 0 23 5),
    (fn_idx% «level_queries__L19_L0_L4_L16_L24_L6_L0_L0_L0_L0», .lq 19 0 0 24 6),
    (fn_idx% «level_queries__L18_L0_L4_L16_L25_L7_L0_L0_L0_L0», .lq 18 0 0 25 7),
    (fn_idx% «level_queries__L17_L0_L4_L16_L22_L4_L0_L0_L0_L0», .lq 17 0 0 22 4),
    (fn_idx% «level_queries__L16_L0_L4_L16_L24_L6_L0_L0_L0_L0», .lq 16 0 0 24 6),
    (fn_idx% «level_queries__L15_L0_L4_L16_L21_L3_L4_L20_L5_L1», .lq 15 0 0 21 3),
    (fn_idx% «level_queries__L15_L0_L4_L16_L22_L4_L4_L20_L5_L1», .lq 15 0 0 22 4),
    (fn_idx% «level_queries__L14_L0_L4_L16_L23_L5_L4_L20_L5_L1», .lq 14 0 0 23 5)]

/-- An `ext` function's entry: the first of its index. -/
def xSpecOf (f : FnId) : Option XSpec :=
  (xTab.find? (·.1 == f)).map (·.2)

/-- **The guest's `ext` preconditions**, `X` of `UOf`. -/
def guestX (rd : Reader) (f : FnId) (a : List E) : Prop :=
  ∀ s, xSpecOf f = some s → s.Holds rd a

end
end LeanVM.Guest.Compiled.Obl
