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

`guestXIdx` and `vsIdx` are written by `lake exe guest-oblgen` (`cli/GuestOblGen.lean`), which
checks that every key of `guestTab` names a function of the guest and that `level_positions` and
`open_stacked` have an entry each.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl

@[expose] public section

/-- The tag of relation `guestRel (memRel c n)`: the word at the argument times `g^c` is read and
is `g^e` with `e < n`, for `n < 2^16`. -/
def memRel (c n : Nat) : Nat := 2 ^ 32 + c * 2 ^ 16 + n

/-- **The guest's table.** Every key is a literal (`name% s` elaborates to one): comparing strings
is the costly step of evaluating the analysis in the kernel. -/
def guestTab : Tab where
  sigs := [
    ("verify_tables", { pre := [(9, 34)], mem := [(10, 0, 34)], xpre := [(10, memRel 0 34)] }),
    ("check_opening_terminal", { mem := [(8, 0, 1), (8, 1, 31), (8, 2, 31), (8, 3, 31),
      (8, 4, 31), (8, 5, 31), (8, 6, 31), (8, 7, 25)], xpre := [(8, memRel 0 1), (8, memRel 1 31),
      (8, memRel 2 31), (8, memRel 3 31), (8, memRel 4 31), (8, memRel 5 31), (8, memRel 6 31),
      (8, memRel 7 25)] }),
    ("child_claim_list_any", { pre := [(6, 17)] }),
    ("child_claim_list_mono", { pre := [(6, 17)] }),
    ("claim_list_tail", { pre := [(2, 17)] }),
    ("claim_list_chain", { pre := [(4, 17)] }),
    ("gkr_layers__L0", { pre := [(4, 4)] }),
    ("gkr_layers__L1", { pre := [(4, 4)] }),
    ("list_split", { post := [(3, 17)] }),
    ("log2_ceil_in_the_exponent__L0_L34", { post := [(2, 34)] }),
    ("exponent_tables", { xpost := [(0, 0)] }),
    (name% «main_loop4», { xpre := [(14, 0)] }),
    ("verify_sub", { xpre := [(4, 0)] }),
    ("level_positions__L12_L6", { xpre := [(8, 1)] }),
    ("level_positions__L13_L7", { xpre := [(8, 1)] }),
    ("level_positions__L14_L2", { xpre := [(8, 1)] }),
    ("level_positions__L15_L3", { xpre := [(8, 1)] }),
    ("level_positions__L16_L4", { xpre := [(8, 1)] }),
    ("level_positions__L17_L5", { xpre := [(8, 1)] }),
    ("level_positions__L18_L6", { xpre := [(8, 1)] }),
    ("level_positions__L19_L7", { xpre := [(8, 1)] }),
    ("level_positions__L20_L2", { xpre := [(8, 1)] }),
    ("level_positions__L20_L8", { xpre := [(8, 1)] }),
    ("level_positions__L21_L3", { xpre := [(8, 1)] }),
    ("level_positions__L22_L4", { xpre := [(8, 1)] }),
    ("level_positions__L23_L5", { xpre := [(8, 1)] }),
    ("level_positions__L24_L6", { xpre := [(8, 1)] }),
    ("level_positions__L25_L7", { xpre := [(8, 1)] }),
    ("level_positions__L26_L2", { xpre := [(8, 1)] }),
    ("level_positions__L27_L3", { xpre := [(8, 1)] }),
    ("level_positions__L28_L4", { xpre := [(8, 1)] }),
    ("open_stacked__L0", { pre := [(0, 4)], xpre := [(10, 1)] }),
    ("open_stacked__L1", { pre := [(0, 4)], xpre := [(10, 1)] }),
    ("open_stacked__L2", { pre := [(0, 4)], xpre := [(10, 1)] }),
    ("open_stacked__L3", { pre := [(0, 4)], xpre := [(10, 1)] }),
    ("open_stacked__L4", { pre := [(0, 4)], xpre := [(10, 1)] }),
    ("open_stacked__L5", { pre := [(0, 4)], xpre := [(10, 1)] }),
    ("open_stacked__L6", { pre := [(0, 4)], xpre := [(10, 1)] }),
    ("open_stacked__L7", { pre := [(0, 4)], xpre := [(10, 1)] }),
    ("open_stacked__L8", { pre := [(0, 4)], xpre := [(10, 1)] }),
    ("open_stacked__L9", { pre := [(0, 4)], xpre := [(10, 1)] }),
    ("open_stacked__L10", { pre := [(0, 4)], xpre := [(10, 1)] })] ++
    xTab.map fun p => (p.1, { ext := true })
  pows := [(9223372036854810629, 255)]

/-- The functions (by index in `coreProgram`) the analysis checks with `ext` sites and facts
(`chkFnX`) instead of `chkFn`: the `open_stacked`, `level_queries` and `opening_queries`
specializations and the latter's loop helpers (`GuestXTab`), the callers of `ext` functions and
those whose selectors their own `ext` precondition bounds, and `verify_bus_gkr`, whose selectors
read constant tables (`lookTab`). -/
def guestXIdx : List Nat :=
  [9, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 479, 480, 481, 482, 486, 487, 488, 489,
  492, 493, 494, 495, 497, 498, 499, 500, 519, 520, 521, 522, 524, 525, 526, 527, 529, 530, 531,
  532, 534, 535, 536, 537, 556, 557, 558, 559, 561, 562, 563, 564, 566, 567, 568, 569, 571, 572,
  573, 574, 593, 594, 595, 596, 598, 599, 600, 601, 603, 604, 605, 606, 608, 609, 610, 611, 630,
  631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 665, 666, 667,
  668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 698, 699, 700, 701, 702,
  703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 731, 732, 733, 734, 735, 736, 737,
  738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 764, 765, 766, 767, 768, 769, 770, 771, 772,
  773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 803, 804, 805, 806, 807, 808, 809, 810,
  811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 841, 842, 843, 844, 845, 846, 847,
  848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 906, 913, 917, 920, 921, 942, 943,
  964, 965, 986, 987, 1049, 1069, 1089, 1090, 1113, 1114, 1163, 1164, 1165, 1166, 1167, 1180, 1181,
  1194, 1195, 1208, 1209, 1248, 1262, 1276, 1277, 1294, 1295]

/-- `verify_sub`, whose calls of `verify_tables` and `check_opening_terminal` take B1's bounds on
`dims_g` and `kappa_base` as facts (`vsFacts`). -/
def vsIdx : Nat := 18

/-- The functions the analysis without facts does not cover. -/
def guestSkip (j : Nat) : Bool := j == vsIdx || guestXIdx.contains j

/-- `kappa_base`'s bounds (`LeanVM/Guest/Program/`): `kb[0] = g^0`, the memory's log and the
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
