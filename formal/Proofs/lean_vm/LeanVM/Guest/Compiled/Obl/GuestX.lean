/-
  LeanVM.Guest.Compiled.Obl.GuestX

  The guest's relational preconditions: the functions the table marks `ext`, and what each asks.
-/

module

public import LeanVM.Compiler.Sound.Obl.Check
public import LeanVM.Guest.WalkWindows
public import LeanVM.Guest.Data.NameStrings

/-!
# The guest's `ext` preconditions

The preconditions not of the table's form (`Obl.Sig`) are relations between a function's arguments
and memory, B1's (`WalkWindows.lean`): the records' windows (`QWins`) the walks of `opening_first`
and of `opening_queries`' loop helpers (`walk_path`, inline) dispatch on, at path depth `pd`.

* `qw pd q n`: `QWins` at path depth `pd` on the arguments `q` (`queries`) and `n` (`n_last`):
  `opening_queries`' specializations (`3`, `7`), their loop helpers (`3`, `4`), `opening_first`
  (`3`, `6`);
* `lq pd q n`: `QWins` at path depth `pd` on the argument `q` (`queries`) below `g^n`, `n_last`
  the constant `g^n` of the specialization: `level_queries` (`3`), which `open_stacked` gets from
  its dispatch into `level_positions` (`Obl.Os`).

`xTab` lists the functions by id with the bounds the table asks of their arguments besides (the
level-0 walks' `zeros`, dispatched on) and their relation (written by `lake exe guest-oblgen`);
`guestX` is the precondition `UOf` takes for them.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol.Verifier

@[expose] public section

/-- What an `ext` function asks of its arguments. -/
inductive XSpec where
  | qw (pd q n : Nat)
  | lq (pd q n : Nat)
  deriving DecidableEq, Repr

/-- **What an `ext` function asks** of its argument words `a`. -/
def XSpec.Holds (rd : Reader) (a : List E) : XSpec → Prop
  | .qw pd q n => QWins rd pd (a.getD q 0) (a.getD n 0)
  | .lq pd q n => QWins rd pd (a.getD q 0) (gen ^ n)

/-- **The guest's `ext` functions**: their ids, the table's bounds on their arguments (`Sig.pre`)
and what each asks. -/
def xTab : List (FnId × List (Nat × Nat) × XSpec) := [
    (fn_idx% «level_queries__L222_L1_L6_L32_L15_L3_L0_L0», [(4, 32)], .lq 12 3 221),
    (fn_idx% «level_queries__L112_L1_L6_L32_L16_L4_L0_L0», [(4, 32)], .lq 12 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L17_L5_L0_L0», [(4, 32)], .lq 12 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L18_L6_L0_L0», [(4, 32)], .lq 12 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L14_L2_L0_L0», [], .lq 12 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L15_L3_L0_L0», [], .lq 12 3 44),
    (fn_idx% «level_queries__L37_L0_L4_L24_L16_L4_L0_L0», [], .lq 12 3 36),
    (fn_idx% «level_queries__L32_L0_L4_L24_L17_L5_L0_L0», [], .lq 12 3 31),
    (fn_idx% «level_queries__L32_L0_L4_L24_L13_L7_L0_L0», [], .lq 6 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L14_L2_L0_L0», [], .lq 12 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L15_L3_L0_L0», [], .lq 12 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L16_L4_L0_L0», [], .lq 12 3 22),
    (fn_idx% «level_queries__L22_L0_L4_L24_L12_L6_L2_L1», [], .lq 6 3 21),
    (fn_idx% «level_queries__L20_L0_L4_L24_L13_L7_L2_L1», [], .lq 6 3 19),
    (fn_idx% «level_queries__L18_L0_L4_L24_L14_L2_L2_L1», [], .lq 12 3 17),
    (fn_idx% «level_queries__L17_L0_L4_L24_L15_L3_L2_L1», [], .lq 12 3 16),
    (fn_idx% «level_queries__L223_L1_L6_L32_L16_L4_L0_L0», [(4, 32)], .lq 12 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L17_L5_L0_L0», [(4, 32)], .lq 12 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L18_L6_L0_L0», [(4, 32)], .lq 12 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L19_L7_L0_L0», [(4, 32)], .lq 12 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L15_L3_L0_L0», [], .lq 12 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L16_L4_L0_L0», [], .lq 12 3 44),
    (fn_idx% «level_queries__L37_L0_L4_L24_L17_L5_L0_L0», [], .lq 12 3 36),
    (fn_idx% «level_queries__L32_L0_L4_L24_L18_L6_L0_L0», [], .lq 12 3 31),
    (fn_idx% «level_queries__L32_L0_L4_L24_L14_L2_L0_L0», [], .lq 12 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L15_L3_L0_L0», [], .lq 12 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L16_L4_L0_L0», [], .lq 12 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L17_L5_L0_L0», [], .lq 12 3 22),
    (fn_idx% «level_queries__L22_L0_L4_L24_L13_L7_L3_L1», [], .lq 6 3 21),
    (fn_idx% «level_queries__L20_L0_L4_L24_L14_L2_L3_L1», [], .lq 12 3 19),
    (fn_idx% «level_queries__L19_L0_L4_L24_L15_L3_L3_L1», [], .lq 12 3 18),
    (fn_idx% «level_queries__L17_L0_L4_L24_L16_L4_L3_L1», [], .lq 12 3 16),
    (fn_idx% «level_queries__L223_L1_L6_L32_L17_L5_L0_L0», [(4, 32)], .lq 12 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L18_L6_L0_L0», [(4, 32)], .lq 12 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L19_L7_L0_L0», [(4, 32)], .lq 12 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L20_L2_L0_L0», [(4, 32)], .lq 18 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L16_L4_L0_L0», [], .lq 12 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L17_L5_L0_L0», [], .lq 12 3 44),
    (fn_idx% «level_queries__L37_L0_L4_L24_L18_L6_L0_L0», [], .lq 12 3 36),
    (fn_idx% «level_queries__L32_L0_L4_L24_L19_L7_L0_L0», [], .lq 12 3 31),
    (fn_idx% «level_queries__L32_L0_L4_L24_L15_L3_L0_L0», [], .lq 12 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L16_L4_L0_L0», [], .lq 12 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L17_L5_L0_L0», [], .lq 12 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L18_L6_L0_L0», [], .lq 12 3 22),
    (fn_idx% «level_queries__L22_L0_L4_L24_L14_L2_L4_L1», [], .lq 12 3 21),
    (fn_idx% «level_queries__L21_L0_L4_L24_L15_L3_L4_L1», [], .lq 12 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L16_L4_L4_L1», [], .lq 12 3 18),
    (fn_idx% «level_queries__L17_L0_L4_L24_L17_L5_L4_L1», [], .lq 12 3 16),
    (fn_idx% «level_queries__L223_L1_L6_L32_L18_L6_L0_L0», [(4, 32)], .lq 12 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L19_L7_L0_L0», [(4, 32)], .lq 12 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L20_L2_L0_L0», [(4, 32)], .lq 18 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L21_L3_L0_L0», [(4, 32)], .lq 18 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L17_L5_L0_L0», [], .lq 12 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L18_L6_L0_L0», [], .lq 12 3 44),
    (fn_idx% «level_queries__L38_L0_L4_L24_L19_L7_L0_L0», [], .lq 12 3 37),
    (fn_idx% «level_queries__L32_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 31),
    (fn_idx% «level_queries__L32_L0_L4_L24_L16_L4_L0_L0», [], .lq 12 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L17_L5_L0_L0», [], .lq 12 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L18_L6_L0_L0», [], .lq 12 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L19_L7_L0_L0», [], .lq 12 3 22),
    (fn_idx% «level_queries__L23_L0_L4_L24_L15_L3_L5_L1», [], .lq 12 3 22),
    (fn_idx% «level_queries__L21_L0_L4_L24_L16_L4_L5_L1», [], .lq 12 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L17_L5_L5_L1», [], .lq 12 3 18),
    (fn_idx% «level_queries__L18_L0_L4_L24_L18_L6_L5_L1», [], .lq 12 3 17),
    (fn_idx% «level_queries__L223_L1_L6_L32_L19_L7_L0_L0», [(4, 32)], .lq 12 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L20_L2_L0_L0», [(4, 32)], .lq 18 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L21_L3_L0_L0», [(4, 32)], .lq 18 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L22_L4_L0_L0», [(4, 32)], .lq 18 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L18_L6_L0_L0», [], .lq 12 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L19_L7_L0_L0», [], .lq 12 3 44),
    (fn_idx% «level_queries__L38_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 37),
    (fn_idx% «level_queries__L32_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L18_L6_L0_L0», [], .lq 12 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L19_L7_L0_L0», [], .lq 12 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 22),
    (fn_idx% «level_queries__L21_L0_L4_L24_L17_L5_L0_L0», [], .lq 12 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L18_L6_L0_L0», [], .lq 12 3 18),
    (fn_idx% «level_queries__L18_L0_L4_L24_L19_L7_L0_L0», [], .lq 12 3 17),
    (fn_idx% «level_queries__L16_L0_L4_L24_L16_L4_L2_L1», [], .lq 12 3 15),
    (fn_idx% «level_queries__L15_L0_L4_L24_L17_L5_L2_L1», [], .lq 12 3 14),
    (fn_idx% «level_queries__L14_L0_L4_L24_L18_L6_L2_L1», [], .lq 12 3 13),
    (fn_idx% «level_queries__L223_L1_L6_L32_L20_L8_L0_L0», [(4, 32)], .lq 12 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L21_L3_L0_L0», [(4, 32)], .lq 18 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L22_L4_L0_L0», [(4, 32)], .lq 18 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L23_L5_L0_L0», [(4, 32)], .lq 18 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L19_L7_L0_L0», [], .lq 12 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 44),
    (fn_idx% «level_queries__L38_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 37),
    (fn_idx% «level_queries__L32_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L19_L7_L0_L0», [], .lq 12 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 22),
    (fn_idx% «level_queries__L21_L0_L4_L24_L18_L6_L0_L0», [], .lq 12 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L19_L7_L0_L0», [], .lq 12 3 18),
    (fn_idx% «level_queries__L18_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 17),
    (fn_idx% «level_queries__L16_L0_L4_L24_L17_L5_L3_L1», [], .lq 12 3 15),
    (fn_idx% «level_queries__L15_L0_L4_L24_L18_L6_L3_L1», [], .lq 12 3 14),
    (fn_idx% «level_queries__L14_L0_L4_L24_L19_L7_L3_L1», [], .lq 12 3 13),
    (fn_idx% «level_queries__L223_L1_L6_L32_L21_L3_L0_L0», [(4, 32)], .lq 18 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L22_L4_L0_L0», [(4, 32)], .lq 18 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L23_L5_L0_L0», [(4, 32)], .lq 18 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L24_L6_L0_L0», [(4, 32)], .lq 18 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 44),
    (fn_idx% «level_queries__L38_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 37),
    (fn_idx% «level_queries__L32_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 22),
    (fn_idx% «level_queries__L21_L0_L4_L24_L19_L7_L0_L0», [], .lq 12 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 18),
    (fn_idx% «level_queries__L18_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 17),
    (fn_idx% «level_queries__L16_L0_L4_L24_L18_L6_L4_L1», [], .lq 12 3 15),
    (fn_idx% «level_queries__L15_L0_L4_L24_L19_L7_L4_L1», [], .lq 12 3 14),
    (fn_idx% «level_queries__L14_L0_L4_L24_L20_L2_L4_L1», [], .lq 18 3 13),
    (fn_idx% «level_queries__L223_L1_L6_L32_L22_L4_L0_L0», [(4, 32)], .lq 18 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L23_L5_L0_L0», [(4, 32)], .lq 18 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L24_L6_L0_L0», [(4, 32)], .lq 18 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L25_L7_L0_L0», [(4, 32)], .lq 18 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 44),
    (fn_idx% «level_queries__L38_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 37),
    (fn_idx% «level_queries__L32_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 22),
    (fn_idx% «level_queries__L21_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 18),
    (fn_idx% «level_queries__L18_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 17),
    (fn_idx% «level_queries__L16_L0_L4_L24_L19_L7_L5_L1», [], .lq 12 3 15),
    (fn_idx% «level_queries__L15_L0_L4_L24_L20_L2_L5_L1», [], .lq 18 3 14),
    (fn_idx% «level_queries__L14_L0_L4_L24_L21_L3_L5_L1», [], .lq 18 3 13),
    (fn_idx% «level_queries__L223_L1_L6_L32_L23_L5_L0_L0», [(4, 32)], .lq 18 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L24_L6_L0_L0», [(4, 32)], .lq 18 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L25_L7_L0_L0», [(4, 32)], .lq 18 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L26_L2_L0_L0», [(4, 32)], .lq 24 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 44),
    (fn_idx% «level_queries__L38_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 37),
    (fn_idx% «level_queries__L32_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 22),
    (fn_idx% «level_queries__L21_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 18),
    (fn_idx% «level_queries__L18_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 17),
    (fn_idx% «level_queries__L16_L0_L4_L24_L20_L2_L0_L0», [], .lq 18 3 15),
    (fn_idx% «level_queries__L15_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 14),
    (fn_idx% «level_queries__L14_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 13),
    (fn_idx% «level_queries__L13_L0_L4_L24_L19_L7_L2_L1», [], .lq 12 3 12),
    (fn_idx% «level_queries__L13_L0_L4_L24_L20_L2_L2_L1», [], .lq 18 3 12),
    (fn_idx% «level_queries__L12_L0_L4_L24_L21_L3_L2_L1», [], .lq 18 3 11),
    (fn_idx% «level_queries__L223_L1_L6_L32_L24_L6_L0_L0», [(4, 32)], .lq 18 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L25_L7_L0_L0», [(4, 32)], .lq 18 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L26_L2_L0_L0», [(4, 32)], .lq 24 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L27_L3_L0_L0», [(4, 32)], .lq 24 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 44),
    (fn_idx% «level_queries__L38_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 37),
    (fn_idx% «level_queries__L32_L0_L4_L24_L26_L2_L0_L0», [], .lq 24 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 22),
    (fn_idx% «level_queries__L21_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 18),
    (fn_idx% «level_queries__L18_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 17),
    (fn_idx% «level_queries__L16_L0_L4_L24_L21_L3_L0_L0», [], .lq 18 3 15),
    (fn_idx% «level_queries__L15_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 14),
    (fn_idx% «level_queries__L14_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 13),
    (fn_idx% «level_queries__L13_L0_L4_L24_L20_L2_L3_L1», [], .lq 18 3 12),
    (fn_idx% «level_queries__L13_L0_L4_L24_L21_L3_L3_L1», [], .lq 18 3 12),
    (fn_idx% «level_queries__L12_L0_L4_L24_L22_L4_L3_L1», [], .lq 18 3 11),
    (fn_idx% «level_queries__L223_L1_L6_L32_L25_L7_L0_L0», [(4, 32)], .lq 18 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L26_L2_L0_L0», [(4, 32)], .lq 24 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L27_L3_L0_L0», [(4, 32)], .lq 24 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L28_L4_L0_L0», [(4, 32)], .lq 24 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 44),
    (fn_idx% «level_queries__L38_L0_L4_L24_L26_L2_L0_L0», [], .lq 24 3 37),
    (fn_idx% «level_queries__L32_L0_L4_L24_L27_L3_L0_L0», [], .lq 24 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L26_L2_L0_L0», [], .lq 24 3 22),
    (fn_idx% «level_queries__L21_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 18),
    (fn_idx% «level_queries__L18_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 17),
    (fn_idx% «level_queries__L16_L0_L4_L24_L22_L4_L0_L0», [], .lq 18 3 15),
    (fn_idx% «level_queries__L15_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 14),
    (fn_idx% «level_queries__L14_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 13),
    (fn_idx% «level_queries__L13_L0_L4_L24_L21_L3_L4_L1», [], .lq 18 3 12),
    (fn_idx% «level_queries__L13_L0_L4_L24_L22_L4_L4_L1», [], .lq 18 3 12),
    (fn_idx% «level_queries__L12_L0_L4_L24_L23_L5_L4_L1», [], .lq 18 3 11),
    (fn_idx% «level_queries__L223_L1_L6_L32_L26_L8_L0_L0», [(4, 32)], .lq 18 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L27_L3_L0_L0», [(4, 32)], .lq 24 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L28_L4_L0_L0», [(4, 32)], .lq 24 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L29_L5_L0_L0», [(4, 32)], .lq 24 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L26_L2_L0_L0», [], .lq 24 3 44),
    (fn_idx% «level_queries__L38_L0_L4_L24_L27_L3_L0_L0», [], .lq 24 3 37),
    (fn_idx% «level_queries__L32_L0_L4_L24_L28_L4_L0_L0», [], .lq 24 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L26_L2_L0_L0», [], .lq 24 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L27_L3_L0_L0», [], .lq 24 3 22),
    (fn_idx% «level_queries__L21_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 18),
    (fn_idx% «level_queries__L18_L0_L4_L24_L26_L2_L0_L0», [], .lq 24 3 17),
    (fn_idx% «level_queries__L16_L0_L4_L24_L23_L5_L0_L0», [], .lq 18 3 15),
    (fn_idx% «level_queries__L15_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 14),
    (fn_idx% «level_queries__L14_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 13),
    (fn_idx% «level_queries__L14_L0_L4_L24_L22_L4_L5_L1», [], .lq 18 3 13),
    (fn_idx% «level_queries__L13_L0_L4_L24_L23_L5_L5_L1», [], .lq 18 3 12),
    (fn_idx% «level_queries__L12_L0_L4_L24_L24_L6_L5_L1», [], .lq 18 3 11),
    (fn_idx% «level_queries__L223_L1_L6_L32_L27_L3_L0_L0», [(4, 32)], .lq 24 3 222),
    (fn_idx% «level_queries__L112_L1_L6_L32_L28_L4_L0_L0», [(4, 32)], .lq 24 3 111),
    (fn_idx% «level_queries__L75_L1_L6_L32_L29_L5_L0_L0», [(4, 32)], .lq 24 3 74),
    (fn_idx% «level_queries__L56_L1_L6_L32_L30_L6_L0_L0», [(4, 32)], .lq 24 3 55),
    (fn_idx% «level_queries__L56_L0_L4_L24_L26_L2_L0_L0», [], .lq 24 3 55),
    (fn_idx% «level_queries__L45_L0_L4_L24_L27_L3_L0_L0», [], .lq 24 3 44),
    (fn_idx% «level_queries__L38_L0_L4_L24_L28_L4_L0_L0», [], .lq 24 3 37),
    (fn_idx% «level_queries__L32_L0_L4_L24_L29_L5_L0_L0», [], .lq 24 3 31),
    (fn_idx% «level_queries__L28_L0_L4_L24_L26_L2_L0_L0», [], .lq 24 3 27),
    (fn_idx% «level_queries__L25_L0_L4_L24_L27_L3_L0_L0», [], .lq 24 3 24),
    (fn_idx% «level_queries__L23_L0_L4_L24_L28_L4_L0_L0», [], .lq 24 3 22),
    (fn_idx% «level_queries__L21_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 20),
    (fn_idx% «level_queries__L19_L0_L4_L24_L26_L2_L0_L0», [], .lq 24 3 18),
    (fn_idx% «level_queries__L18_L0_L4_L24_L27_L3_L0_L0», [], .lq 24 3 17),
    (fn_idx% «level_queries__L16_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 15),
    (fn_idx% «level_queries__L15_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 14),
    (fn_idx% «level_queries__L14_L0_L4_L24_L26_L2_L0_L0», [], .lq 24 3 13),
    (fn_idx% «level_queries__L13_L0_L4_L24_L24_L6_L0_L0», [], .lq 18 3 12),
    (fn_idx% «level_queries__L12_L0_L4_L24_L25_L7_L0_L0», [], .lq 18 3 11),
    (fn_idx% «level_queries__L11_L0_L4_L24_L22_L4_L2_L1», [], .lq 18 3 10),
    (fn_idx% «level_queries__L11_L0_L4_L24_L23_L5_L2_L1», [], .lq 18 3 10),
    (fn_idx% «level_queries__L10_L0_L4_L24_L24_L6_L2_L1», [], .lq 18 3 9),
    (fn_idx% «opening_queries__L1_L6_L32_L12», [(8, 32)], .qw 12 3 7),
    (fn_idx% «opening_queries__L0_L4_L24_L12», [], .qw 12 3 7),
    (fn_idx% «opening_queries__L0_L4_L24_L6», [], .qw 6 3 7),
    (fn_idx% «opening_queries__L1_L6_L32_L18», [(8, 32)], .qw 18 3 7),
    (fn_idx% «opening_queries__L0_L4_L24_L18», [], .qw 18 3 7),
    (fn_idx% «opening_queries__L1_L6_L32_L24», [(8, 32)], .qw 24 3 7),
    (fn_idx% «opening_queries__L0_L4_L24_L24», [], .qw 24 3 7),
    (fn_idx% «opening_first__L6_L32_L12», [(7, 32)], .qw 12 3 6),
    (fn_idx% «opening_queries__L1_L6_L32_L12_loop0», [(5, 32)], .qw 12 3 4),
    (fn_idx% «opening_queries__L0_L4_L24_L12_loop0», [], .qw 12 3 4),
    (fn_idx% «opening_queries__L0_L4_L24_L6_loop0», [], .qw 6 3 4),
    (fn_idx% «opening_first__L6_L32_L18», [(7, 32)], .qw 18 3 6),
    (fn_idx% «opening_queries__L1_L6_L32_L18_loop0», [(5, 32)], .qw 18 3 4),
    (fn_idx% «opening_queries__L0_L4_L24_L18_loop0», [], .qw 18 3 4),
    (fn_idx% «opening_first__L6_L32_L24», [(7, 32)], .qw 24 3 6),
    (fn_idx% «opening_queries__L1_L6_L32_L24_loop0», [(5, 32)], .qw 24 3 4),
    (fn_idx% «opening_queries__L0_L4_L24_L24_loop0», [], .qw 24 3 4)]

/-- An `ext` function's relation: its first entry's. -/
def xSpecOf (f : FnId) : Option XSpec := (xTab.find? (fun p => Nat.beq p.1 f)).map (·.2.2)

/-- **The guest's `ext` preconditions**, `X` of `UOf`. -/
def guestX (rd : Reader) (f : FnId) (a : List E) : Prop :=
  ∀ s, xSpecOf f = some s → s.Holds rd a

end
end LeanVM.Guest.Compiled.Obl
