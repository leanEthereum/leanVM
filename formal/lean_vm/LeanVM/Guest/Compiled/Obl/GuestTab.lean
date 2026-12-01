/-
  LeanVM.Guest.Compiled.Obl.GuestTab

  The guest's preconditions and postconditions for the analysis: the weakest the selectors need.
-/

module

public import LeanVM.Guest.Compiled.Obl.GuestX
public import LeanVM.Core.Renumber
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.VsAt
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The guest's table

What each guest function asks of its callers and promises them, in the analysis' terms
(`Obl.Sig`, indices into the arguments and, for `post`, into the arguments then the returns).
Every entry is what a selector of the function, or of a function it is passed to, needs.

* `verify_tables`: argument `9` below `g^34` (dispatched on), the word at argument `10` below
  `g^34` (`dims_g[0]`, dispatched on), read (`memRel`);
* `check_opening_terminal`: the eight words at argument `8` (`kappa_base`) below its arms, read;
* `child_claim_list_any`, `child_claim_list_mono`: argument `6` below `g^17`; `claim_list_tail`:
  argument `2` below `g^17`, which `claim_list_chain` hands it from its argument `4`;
* `gkr_layers__L0`, `__L1`: argument `4` below `g^4` (dispatched on);
* `open_stacked__L0` to `__L10`: argument `0` below `g^4`, argument `10` (`tabs`) in relation `1`,
  the window table (B1's `WinTabs`), which it hands its `level_positions` as their argument `8`;
* `list_split`: return `2` below `g^17`; `log2_ceil_in_the_exponent__L0_L34`: return `0` below
  `g^34`;
* relation `0`, the exponent table and its window section (B1's `ExpTables`, `ExpWinTab`):
  `exponent_tables` returns one, `main_loop4` takes it as argument `14` and `verify_sub` as
  argument `4`, where B1's bounds on `dims_g` and `kappa_base` (`vsDimsKnown0_holds`,
  `vsKnown_holds`) and its window table read it;
* `ext`: the functions of `xTab` (`Obl.GuestX`), whose preconditions are relations between their
  arguments and memory, not of the table's form.

`pows`: `g^255`, the bound of `main_loop2`'s range checks.

`guestXIdx` is written by `lake exe guest-oblgen` (`cli/GuestOblGen.lean`), which checks that every
key of `guestTab` names a function of the guest and that `level_positions` and `open_stacked` have
an entry each.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl

@[expose] public section

/-- The tag of relation `guestRel (memRel c n)`: the word at the argument times `g^c` is read and
is `g^e` with `e < n`, for `n < 2^16`. -/
def memRel (c n : Nat) : Nat := 2 ^ 32 + c * 2 ^ 16 + n

/-- **The guest's table**, keyed by index (`fn_idx% s` elaborates to a numeral). -/
def guestTab : Tab where
  sigs := [
    (fn_idx% «verify_tables», { pre := [(9, 34)], mem := [(10, 0, 34)], xpre := [(10, memRel 0 34)] }),
    (fn_idx% «check_opening_terminal», { mem := [(8, 0, 1), (8, 1, 31), (8, 2, 31), (8, 3, 31),
      (8, 4, 31), (8, 5, 31), (8, 6, 31), (8, 7, 25)], xpre := [(8, memRel 0 1), (8, memRel 1 31),
      (8, memRel 2 31), (8, memRel 3 31), (8, memRel 4 31), (8, memRel 5 31), (8, memRel 6 31),
      (8, memRel 7 25)] }),
    (fn_idx% «child_claim_list_any», { pre := [(6, 17)] }),
    (fn_idx% «child_claim_list_mono», { pre := [(6, 17)] }),
    (fn_idx% «claim_list_tail», { pre := [(2, 17)] }),
    (fn_idx% «claim_list_chain», { pre := [(4, 17)] }),
    (fn_idx% «gkr_layers__L0», { pre := [(4, 4)] }),
    (fn_idx% «gkr_layers__L1», { pre := [(4, 4)] }),
    (fn_idx% «list_split», { post := [(3, 17)] }),
    (fn_idx% «log2_ceil_in_the_exponent__L0_L34», { post := [(2, 34)] }),
    (fn_idx% «exponent_tables», { xpost := [(0, 0)] }),
    (fn_idx% «main_loop4», { xpre := [(14, 0)] }),
    (fn_idx% «verify_sub», { xpre := [(4, 0)] }),
    (fn_idx% «level_positions__L12_L6», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L13_L7», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L14_L2», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L15_L3», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L16_L4», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L17_L5», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L18_L6», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L19_L7», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L20_L2», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L20_L8», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L21_L3», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L22_L4», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L23_L5», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L24_L6», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L25_L7», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L26_L2», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L27_L3», { xpre := [(8, 1)] }),
    (fn_idx% «level_positions__L28_L4», { xpre := [(8, 1)] }),
    (fn_idx% «open_stacked__L0», { pre := [(0, 4)], xpre := [(10, 1)] }),
    (fn_idx% «open_stacked__L1», { pre := [(0, 4)], xpre := [(10, 1)] }),
    (fn_idx% «open_stacked__L2», { pre := [(0, 4)], xpre := [(10, 1)] }),
    (fn_idx% «open_stacked__L3», { pre := [(0, 4)], xpre := [(10, 1)] }),
    (fn_idx% «open_stacked__L4», { pre := [(0, 4)], xpre := [(10, 1)] }),
    (fn_idx% «open_stacked__L5», { pre := [(0, 4)], xpre := [(10, 1)] }),
    (fn_idx% «open_stacked__L6», { pre := [(0, 4)], xpre := [(10, 1)] }),
    (fn_idx% «open_stacked__L7», { pre := [(0, 4)], xpre := [(10, 1)] }),
    (fn_idx% «open_stacked__L8», { pre := [(0, 4)], xpre := [(10, 1)] }),
    (fn_idx% «open_stacked__L9», { pre := [(0, 4)], xpre := [(10, 1)] }),
    (fn_idx% «open_stacked__L10», { pre := [(0, 4)], xpre := [(10, 1)] })] ++
    xTab.map fun p => (p.1, { ext := true })
  pows := [(9223372036854810629, 255)]

/-- The functions (by index in `coreProgram`) the analysis checks with `ext` sites and facts
(`chkFnX`) instead of `chkFn`: the `open_stacked`, `level_queries` and `opening_queries`
specializations and the latter's loop helpers (`GuestXTab`), the callers of `ext` functions and
those whose selectors their own `ext` precondition bounds, and `verify_bus_gkr`, whose selectors
read constant tables (`lookTab`). -/
def guestXIdx : List Nat :=
  [9, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 479, 480, 481, 482, 486, 487, 488, 489,
  492, 493, 494, 495, 497, 498, 499, 500, 510, 511, 512, 513, 515, 516, 517, 518, 520, 521, 522,
  523, 525, 526, 527, 528, 538, 539, 540, 541, 543, 544, 545, 546, 548, 549, 550, 551, 553, 554,
  555, 556, 566, 567, 568, 569, 571, 572, 573, 574, 576, 577, 578, 579, 581, 582, 583, 584, 594,
  595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 617, 618, 619,
  620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 638, 639, 640, 641, 642,
  643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 659, 660, 661, 662, 663, 664, 665,
  666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 680, 681, 682, 683, 684, 685, 686, 687, 688,
  689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 704, 705, 706, 707, 708, 709, 710, 711,
  712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 728, 729, 730, 731, 732, 733, 734,
  735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 779, 786, 790, 793, 794, 806, 807,
  819, 820, 832, 833, 862, 870, 878, 879, 887, 888, 909, 910, 911, 912, 913, 920, 921, 928, 929,
  936, 937, 948, 951, 954, 955, 958, 959]

/-- `verify_sub`, whose calls of `verify_tables` and `check_opening_terminal` take B1's bounds on
`dims_g` and `kappa_base` as facts (`vsFacts`). -/
def vsIdx : Nat := idx% «verify_sub»

/-- The functions the analysis without facts does not cover. -/
def guestSkip (j : Nat) : Bool := j == vsIdx || guestXIdx.contains j

/-- `kappa_base`'s bounds (`lean_ethereum.py`): `kb[0] = g^0`, the memory's log and the
six tables' heights below `g^31`, keccak's `τ` below `g^25`. -/
def kbBound (c : Nat) : Nat := [1, 31, 31, 31, 31, 31, 31, 25].getD c 0

/-- **`verify_sub`'s facts from B1**: after its first `pos% «verify_sub» "fs0@4"` statements the
word at `dims_g` is read and below `g^34` (`vsDimsKnown0_holds`, as `mem` and as `memRel`), before
its call of `verify_tables` (`End.vsDimsAt`); before its dispatch to `open_stacked`
(`End.vsTabsAt`) `tabs` is in relation `1`, the window table (`vsTabsT_holds`); before its call
of `check_opening_terminal` (`End.vsKbAt`) the eight words at `kappa_base` are read and below
`kbBound` (`vsKnown_holds`). -/
def vsFacts : List (Nat × Hyp) :=
  (pos% «verify_sub» "fs0@4", .mem (.n (val% «verify_sub» "dims_g")) 0 34) ::
    (pos% «verify_sub» "fs0@4", .rel (.n (val% «verify_sub» "dims_g")) (memRel 0 34)) ::
    (End.vsTabsAt, .rel (.n End.vsTabs) 1) ::
    ((List.range 8).map fun c => (End.vsKbAt, .mem (.n (val% «verify_sub» "kappa_base")) c (kbBound c))) ++
    (List.range 8).map fun c =>
      (End.vsKbAt, .rel (.n (val% «verify_sub» "kappa_base")) (memRel c (kbBound c)))

end
end LeanVM.Guest.Compiled.Obl
