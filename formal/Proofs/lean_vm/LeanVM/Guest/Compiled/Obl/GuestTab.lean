/-
  LeanVM.Guest.Compiled.Obl.GuestTab

  The guest's preconditions and postconditions for the analysis: the weakest the selectors need.
-/

module

public import LeanVM.Guest.Compiled.Obl.GuestX
public import LeanVM.Core.Renumber
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.VsAt

/-!
# The guest's table

What each guest function asks of its callers and promises them, in the analysis' terms
(`Obl.Sig`, indices into the arguments and, for `post`, into the arguments then the returns).
Every entry is what a selector of the function, or of a function it is passed to, needs.

* `verify_tables`: argument `5` (`g_bus_mu`) below `g^34` (dispatched on), the word at argument
  `6` below `g^34` (`dims_g[0]`, dispatched on), read (`memRel`);
* `check_opening_terminal`: the eight words at argument `8` (`kappa_base`) below its arms, read;
* `child_claim_list_any__L5`, `child_claim_list_mono__L5` and their `__L3` forms (an entry of five
  cells, or of three): argument `6` below `g^17`; `claim_list_tail__L5`, `__L3`: argument `2` below
  `g^17`, which `claim_list_chain__L5`, `__L3` hand it from their argument `4`;
* `gkr_layers__L0`, `__L1`: argument `4` below `g^4` (dispatched on);
* `open_stacked__L0` to `__L10`: argument `0` (the rate's selector) below `g^4`, argument `7`
  (`tabs`) in relation `1`, the window table (B1's `WinTabs`), which its dispatches into
  `level_positions` read (`Obl.Os`);
* `list_split`: return `2` below `g^17`; `log2_ceil_in_the_exponent__L0_L34`: return `0` below
  `g^34`;
* relation `0`, the exponent table and its window section (B1's `ExpTables`, `ExpWinTab`):
  `exponent_tables` returns one, `main_loop7` takes it as argument `5` and `verify_sub` as
  argument `4`, where B1's bounds on `dims_g` and `kappa_base` (`vsDimsKnown0_holds`,
  `vsKnown_holds`) and its window table read it;
* `ext`: the functions of `xTab` (`Obl.GuestX`), whose preconditions are relations between their
  arguments and memory, not of the table's form, with the bounds `xTab` gives them (the level-0
  walks' `zeros`, dispatched on, below `g^32`).

`pows`: `g^255` and `g^127`, the bounds of `main_loop3`'s and `main_loop4`'s range checks.

`guestXIdx` and `vsIdx` are written by `lake exe guest-oblgen` (`cli/GuestOblGen.lean`), which
checks that every key of `guestTab` names a function of the guest and that every `open_stacked`
has an entry.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl

@[expose] public section

/-- The tag of relation `guestRel (memRel c n)`: the word at the argument times `g^c` is read and
is `g^e` with `e < n`, for `n < 2^16`. -/
def memRel (c n : Nat) : Nat := 2 ^ 32 + c * 2 ^ 16 + n

/-- **The guest's table**, by function id. Every key is a numeral (`fn_idx% s` elaborates to
one), which the kernel compares cheaply. -/
def guestTab : Tab where
  sigs := [
    (fn_idx% «verify_tables», { pre := [(5, 34)], mem := [(6, 0, 34)], xpre := [(6, memRel 0 34)] }),
    (fn_idx% «check_opening_terminal», { mem := [(8, 0, 1), (8, 1, 31), (8, 2, 31), (8, 3, 31),
      (8, 4, 31), (8, 5, 31), (8, 6, 31), (8, 7, 25)], xpre := [(8, memRel 0 1), (8, memRel 1 31),
      (8, memRel 2 31), (8, memRel 3 31), (8, memRel 4 31), (8, memRel 5 31), (8, memRel 6 31),
      (8, memRel 7 25)] }),
    (fn_idx% «child_claim_list_any__L5», { pre := [(6, 17)] }),
    (fn_idx% «child_claim_list_any__L3», { pre := [(6, 17)] }),
    (fn_idx% «child_claim_list_mono__L5», { pre := [(6, 17)] }),
    (fn_idx% «child_claim_list_mono__L3», { pre := [(6, 17)] }),
    (fn_idx% «claim_list_tail__L5», { pre := [(2, 17)] }),
    (fn_idx% «claim_list_tail__L3», { pre := [(2, 17)] }),
    (fn_idx% «claim_list_chain__L5», { pre := [(4, 17)] }),
    (fn_idx% «claim_list_chain__L3», { pre := [(4, 17)] }),
    (fn_idx% «gkr_layers__L0», { pre := [(4, 4)] }),
    (fn_idx% «gkr_layers__L1», { pre := [(4, 4)] }),
    (fn_idx% «list_split», { post := [(3, 17)] }),
    (fn_idx% «log2_ceil_in_the_exponent__L0_L34», { post := [(2, 34)] }),
    (fn_idx% «exponent_tables», { xpost := [(0, 0)] }),
    (fn_idx% «main_loop7», { xpre := [(5, 0)] }),
    (fn_idx% «verify_sub», { xpre := [(4, 0)] }),
    (fn_idx% «open_stacked__L0», { pre := [(0, 4)], xpre := [(7, 1)] }),
    (fn_idx% «open_stacked__L1», { pre := [(0, 4)], xpre := [(7, 1)] }),
    (fn_idx% «open_stacked__L2», { pre := [(0, 4)], xpre := [(7, 1)] }),
    (fn_idx% «open_stacked__L3», { pre := [(0, 4)], xpre := [(7, 1)] }),
    (fn_idx% «open_stacked__L4», { pre := [(0, 4)], xpre := [(7, 1)] }),
    (fn_idx% «open_stacked__L5», { pre := [(0, 4)], xpre := [(7, 1)] }),
    (fn_idx% «open_stacked__L6», { pre := [(0, 4)], xpre := [(7, 1)] }),
    (fn_idx% «open_stacked__L7», { pre := [(0, 4)], xpre := [(7, 1)] }),
    (fn_idx% «open_stacked__L8», { pre := [(0, 4)], xpre := [(7, 1)] }),
    (fn_idx% «open_stacked__L9», { pre := [(0, 4)], xpre := [(7, 1)] }),
    (fn_idx% «open_stacked__L10», { pre := [(0, 4)], xpre := [(7, 1)] })] ++
    xTab.map fun p => (p.1, { pre := p.2.1, ext := true })
  pows := [(9223372036854810629, 255), (9223372036854775983, 127)]

/-- The functions (by index in `coreProgram`) the analysis checks with `ext` sites and facts
(`chkFnX`) instead of `chkFn`: the `open_stacked`, `level_queries` and `opening_queries`
specializations, the latter's loop helpers and `opening_first` (`GuestXTab`), the callers of `ext`
functions and those whose selectors their own `ext` precondition bounds, and `verify_bus_gkr`, whose selectors
read constant tables (`lookTab`). -/
def guestXIdx : List Nat :=
  [22, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 619, 620, 621, 622, 624, 625, 626,
  627, 629, 630, 631, 632, 633, 634, 635, 636, 641, 642, 643, 644, 646, 647, 648, 649, 651, 652,
  653, 654, 655, 656, 657, 658, 663, 664, 665, 666, 668, 669, 670, 671, 673, 674, 675, 676, 677,
  678, 679, 680, 685, 686, 687, 688, 690, 691, 692, 693, 695, 696, 697, 698, 699, 700, 701, 702,
  707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 727, 728,
  729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 745, 746, 747, 748,
  749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 763, 764, 765, 766, 767, 768,
  769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 781, 782, 783, 784, 785, 786, 787, 788,
  789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 802, 803, 804, 805, 806, 807, 808,
  809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 823, 824, 825, 826, 827, 828, 829,
  830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 993, 998, 1000, 1007, 1011, 1022,
  1024, 1162, 1163, 1164, 1165, 1178, 1179, 1186, 1201, 1202, 1205]

/-- `verify_sub`, whose calls of `verify_tables` and `check_opening_terminal` take B1's bounds on
`dims_g` and `kappa_base` as facts (`vsFacts`). -/
def vsIdx : Nat := 32

/-- The functions the analysis without facts does not cover. -/
def guestSkip (j : Nat) : Bool := j == vsIdx || guestXIdx.contains j

/-- `kappa_base`'s bounds (`LeanVM/Guest/Program/`): `kb[0] = g^0`, the memory's log and the
six tables' heights below `g^31`, keccak's `τ` below `g^25`. -/
def kbBound (c : Nat) : Nat := [1, 31, 31, 31, 31, 31, 31, 25].getD c 0

/-- **`verify_sub`'s facts from B1**: before its call of `verify_tables` (`End.vsDimsAt`) the word
at `dims_g` (`End.vsDims`) is read and below `g^34` (`vsDimsKnown0_holds`, as `mem` and as
`memRel`); before its dispatch to `open_stacked` (`End.vsTabsAt`) `tabs` is in relation `1`, the
window table (`vsTabsT_holds`); before its call of `check_opening_terminal` (`End.vsKbAt`) the eight
words at `kappa_base` (`End.vsKb`) are read and below `kbBound` (`vsKnown_holds`). -/
def vsFacts : List (Nat × Hyp) :=
  (End.vsDimsAt, .mem (.n End.vsDims) 0 34) ::
    (End.vsDimsAt, .rel (.n End.vsDims) (memRel 0 34)) ::
    (End.vsTabsAt, .rel (.n End.vsTabs) 1) ::
    ((List.range 8).map fun c => (End.vsKbAt, .mem (.n End.vsKb) c (kbBound c))) ++
    (List.range 8).map fun c => (End.vsKbAt, .rel (.n End.vsKb) (memRel c (kbBound c)))

end
end LeanVM.Guest.Compiled.Obl
