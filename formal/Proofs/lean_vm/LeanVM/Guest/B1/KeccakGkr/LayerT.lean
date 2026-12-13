/-
  LeanVM.Guest.B1.KeccakGkr.LayerT

  `keccak_layer`'s two specializations as one template (`layerT first`), section by section.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Prod
public import LeanVM.Guest.B1.KeccakGkr.LayerRmfe
public import LeanVM.Guest.B1.KeccakGkr.EqFrame
public import LeanVM.Guest.B1.KeccakGkr.Algebra
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.LocalRounds
public import LeanVM.Guest.B1.KeccakGkr.PackLoop
import LeanVM.Guest.Value.Bits

/-!
# `keccak_layer` as a template

The specializations `keccak_layer__L{first}` compile to one statement list up to
the head (`first = 1` copies the waiting word's two cells), the product's table (`prodTab first`,
whose first permutation follows the five loads of the state's cells through `fs0`), the squeeze of
`s`'s challenge (`sqT first`: at `first = 1` a full queue's permutation, at `first = 0` three scalars waiting)
and the first layer's weight section. From the squeeze of `s` on, `__L0`'s values are `__L1`'s plus
`layOff first = 2 - 2·first`. Sections:

* `headT`: (first) the waiting word's cells copied, the claim's sixteen
  instance weights read (`KC_MU`), and the readers, a straight line of sums over them
  (`KECCAK_PROJ_A`, `KECCAK_PROJ_B`);
* `prodT` (`Prod`): the product's 47 coefficients read and absorbed, and their projection, each
  coefficient times its reader (`KECCAK_PROJ_OUT`);
* `checkT`: the projection plus `ι·κ` against the claim's value;
* `sqT`: the squeeze of `s`'s challenge `t`; `pointT`: `s = keccakLayerPoint t`; `rmfeBlockT`
  (`LayerRmfe`): the instance weights at `s`;
* `hornerT`: the product at `s`;
* `packSetupT`: the pack rounds' first record and the two loops;
* `lastT`, `localRoundsT`, `tReadsT`: the last record read, the eleven position rounds, `t`;
* `eqfT` (`EqFrame`): the lane weights of the local point;
* `weightT`: the claim's weights at the local point (first: `lanesEqT`, the output windows from
  `KECCAK_OWIN_*`; later: `shiftsT` and
  `formAll`, `keccak_shifts_eq` and `keccak_form`);
* `tailT`: the final check, the squeeze of `β`, the next claim's record, and its weights where
  `ι` can flip (`lflipT`, `slice_weight`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Helpers -/

variable {C : CallRel} {rd : Reader} {σ : Val}

theorem holdsList_map_atoms (n : ℕ) (A : ℕ → Atom) : ∀ (next : Prop) (kret : List E → Prop),
    Stmt.HoldsList C rd σ ((List.range n).map fun i ↦ .atom (A i)) next kret ↔
      (∀ i < n, (A i).Holds rd σ) ∧ next := by
  induction n with
  | zero => intro next kret; simp [Stmt.HoldsList]
  | succ n ih =>
    intro next kret
    rw [List.range_succ, List.map_append, holdsList_append, ih]
    simp only [List.map_cons, List.map_nil, Stmt.HoldsList, Stmt.Holds]
    constructor
    · rintro ⟨h, h', hn⟩
      refine ⟨fun i hi ↦ ?_, hn⟩
      rcases Nat.lt_or_ge i n with hin | hin
      · exact h i hin
      · obtain rfl : i = n := by omega
        exact h'
    · rintro ⟨h, hn⟩
      exact ⟨fun i hi ↦ h i (by omega), h n (by omega), hn⟩

theorem eq_of_add_eq_zero' {a b : E} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simpa [add_assoc, e_add_self] using this

/-! ## The readers -/

/-- `KECCAK_PROJ_A`: reader `16 + t` is reader `projA t` plus reader `projB t`. -/
def projA : List ℕ := [
  1, 3, 2, 10, 8, 6, 1, 7, 14, 7, 4, 1, 3, 9, 20, 6, 8, 11, 18, 19, 8, 9, 10, 14, 17, 20, 10, 11,
  12, 12, 13, 17, 19, 22, 23, 26, 0, 6, 6, 6, 6, 6, 7, 7, 8, 9, 10, 11, 11, 11, 11, 13, 14, 14,
  14, 15, 17, 17, 17, 18, 18, 20, 20, 21, 22, 23, 23, 24, 24, 24, 24, 25, 25, 25, 26, 26, 26,
  28, 28, 29, 29, 30, 30, 30, 30, 31, 31, 32, 32, 33, 33, 35, 39, 41, 43, 44, 44, 46, 47, 48,
  48, 51, 51, 52, 53, 59, 60, 61, 63, 75, 79]

/-- `KECCAK_PROJ_B`. -/
def projB : List ℕ := [
  5, 16, 4, 13, 9, 12, 18, 11, 17, 19, 16, 2, 22, 21, 23, 7, 24, 12, 20, 21, 14, 13, 21, 28, 25,
  22, 27, 27, 19, 23, 24, 34, 23, 25, 38, 31, 18, 10, 26, 41, 46, 47, 13, 20, 10, 14, 17, 19,
  24, 35, 37, 21, 37, 41, 43, 36, 29, 45, 50, 24, 32, 35, 39, 22, 33, 27, 36, 30, 34, 35, 38,
  26, 27, 28, 29, 36, 50, 29, 45, 40, 49, 39, 42, 54, 62, 32, 37, 33, 67, 34, 42, 81, 66, 65,
  77, 69, 84, 105, 58, 76, 91, 68, 71, 95, 78, 86, 80, 106, 90, 102, 82]

/-- `KECCAK_PROJ_OUT`: coefficient `k`'s reader. -/
def projOut : List ℕ := [
  119, 40, 40, 49, 116, 93, 70, 112, 74, 83, 109, 117, 94, 98, 57, 101, 104, 126, 124, 108, 123,
  113, 121, 85, 122, 99, 120, 107, 114, 56, 103, 96, 87, 89, 88, 115, 72, 64, 111, 92, 97, 110,
  125, 73, 100, 55, 118]

/-- The instance weights' base value. -/
def muB (first : ℕ) : ℕ := 11 + 2 * first

/-- The waiting cells copied (first), the instance weights read, the readers. -/
def headT (first : ℕ) : List Stmt :=
  (List.range (2 * first)).map (fun i ↦ .atom (.copy (.n (11 + i)) (.n (1 + i)))) ⧺
    (List.range 16).map (fun i ↦ .atom (.load (.n (muB first + i)) (.n (valf% «keccak_layer» "claim")) (6 + i))) ⧺
    (List.range 111).map fun t ↦ .atom (.add (.n (muB first + 16 + t))
      (.n (muB first + projA.getD t 0)) (.n (muB first + projB.getD t 0)))

/-- Coefficient `k`'s reader, as `Prod`'s index list. -/
def projR (k : ℕ) : List ℕ := [projOut.getD k 0]

/-! ## The product's tables -/

/-- The product section's table, first = 1. -/
def prodTab1 : List PPos := [
    ⟨140, none, none, 141, [119], 0, 149, none, 149⟩,
    ⟨150, none, none, 151, [40], 0, 159, some 149, 160⟩,
    ⟨161, none, none, 162, [40], 0, 170, some 160, 171⟩,
    ⟨172, some 173, some ([11, 12, 146, 148, 156, 158, 167, 169], 173, 183), 196, [49], 0, 204, some 171, 205⟩,
    ⟨206, none, none, 207, [116], 0, 215, some 205, 216⟩,
    ⟨217, none, none, 218, [93], 0, 226, some 216, 227⟩,
    ⟨228, none, none, 229, [70], 0, 237, some 227, 238⟩,
    ⟨239, none, some ([201, 203, 212, 214, 223, 225, 234, 236], 191, 240), 253, [112], 0, 261, some 238, 262⟩,
    ⟨263, none, none, 264, [74], 0, 272, some 262, 273⟩,
    ⟨274, none, none, 275, [83], 0, 283, some 273, 284⟩,
    ⟨285, none, none, 286, [109], 0, 294, some 284, 295⟩,
    ⟨296, none, some ([258, 260, 269, 271, 280, 282, 291, 293], 248, 297), 310, [117], 0, 318, some 295, 319⟩,
    ⟨320, none, none, 321, [94], 0, 329, some 319, 330⟩,
    ⟨331, none, none, 332, [98], 0, 340, some 330, 341⟩,
    ⟨342, none, none, 343, [57], 0, 351, some 341, 352⟩,
    ⟨353, none, some ([315, 317, 326, 328, 337, 339, 348, 350], 305, 354), 367, [101], 0, 375, some 352, 376⟩,
    ⟨377, none, none, 378, [104], 0, 386, some 376, 387⟩,
    ⟨388, none, none, 389, [126], 0, 397, some 387, 398⟩,
    ⟨399, none, none, 400, [124], 0, 408, some 398, 409⟩,
    ⟨410, none, some ([372, 374, 383, 385, 394, 396, 405, 407], 362, 411), 424, [108], 0, 432, some 409, 433⟩,
    ⟨434, none, none, 435, [123], 0, 443, some 433, 444⟩,
    ⟨445, none, none, 446, [113], 0, 454, some 444, 455⟩,
    ⟨456, none, none, 457, [121], 0, 465, some 455, 466⟩,
    ⟨467, none, some ([429, 431, 440, 442, 451, 453, 462, 464], 419, 468), 481, [85], 0, 489, some 466, 490⟩,
    ⟨491, none, none, 492, [122], 0, 500, some 490, 501⟩,
    ⟨502, none, none, 503, [99], 0, 511, some 501, 512⟩,
    ⟨513, none, none, 514, [120], 0, 522, some 512, 523⟩,
    ⟨524, none, some ([486, 488, 497, 499, 508, 510, 519, 521], 476, 525), 538, [107], 0, 546, some 523, 547⟩,
    ⟨548, none, none, 549, [114], 0, 557, some 547, 558⟩,
    ⟨559, none, none, 560, [56], 0, 568, some 558, 569⟩,
    ⟨570, none, none, 571, [103], 0, 579, some 569, 580⟩,
    ⟨581, none, some ([543, 545, 554, 556, 565, 567, 576, 578], 533, 582), 595, [96], 0, 603, some 580, 604⟩,
    ⟨605, none, none, 606, [87], 0, 614, some 604, 615⟩,
    ⟨616, none, none, 617, [89], 0, 625, some 615, 626⟩,
    ⟨627, none, none, 628, [88], 0, 636, some 626, 637⟩,
    ⟨638, none, some ([600, 602, 611, 613, 622, 624, 633, 635], 590, 639), 652, [115], 0, 660, some 637, 661⟩,
    ⟨662, none, none, 663, [72], 0, 671, some 661, 672⟩,
    ⟨673, none, none, 674, [64], 0, 682, some 672, 683⟩,
    ⟨684, none, none, 685, [111], 0, 693, some 683, 694⟩,
    ⟨695, none, some ([657, 659, 668, 670, 679, 681, 690, 692], 647, 696), 709, [92], 0, 717, some 694, 718⟩,
    ⟨719, none, none, 720, [97], 0, 728, some 718, 729⟩,
    ⟨730, none, none, 731, [110], 0, 739, some 729, 740⟩,
    ⟨741, none, none, 742, [125], 0, 750, some 740, 751⟩,
    ⟨752, none, some ([714, 716, 725, 727, 736, 738, 747, 749], 704, 753), 766, [73], 0, 774, some 751, 775⟩,
    ⟨776, none, none, 777, [100], 0, 785, some 775, 786⟩,
    ⟨787, none, none, 788, [55], 0, 796, some 786, 797⟩,
    ⟨798, none, none, 799, [118], 0, 807, some 797, 808⟩]

/-- The product section's table, first = 0. -/
def prodTab0 : List PPos := [
    ⟨138, none, none, 139, [119], 0, 147, none, 147⟩,
    ⟨148, none, none, 149, [40], 0, 157, some 147, 158⟩,
    ⟨159, none, none, 160, [40], 0, 168, some 158, 169⟩,
    ⟨170, none, none, 171, [49], 0, 179, some 169, 180⟩,
    ⟨181, some 182, some ([144, 146, 154, 156, 165, 167, 176, 178], 182, 192), 205, [116], 0, 213, some 180, 214⟩,
    ⟨215, none, none, 216, [93], 0, 224, some 214, 225⟩,
    ⟨226, none, none, 227, [70], 0, 235, some 225, 236⟩,
    ⟨237, none, none, 238, [112], 0, 246, some 236, 247⟩,
    ⟨248, none, some ([210, 212, 221, 223, 232, 234, 243, 245], 200, 249), 262, [74], 0, 270, some 247, 271⟩,
    ⟨272, none, none, 273, [83], 0, 281, some 271, 282⟩,
    ⟨283, none, none, 284, [109], 0, 292, some 282, 293⟩,
    ⟨294, none, none, 295, [117], 0, 303, some 293, 304⟩,
    ⟨305, none, some ([267, 269, 278, 280, 289, 291, 300, 302], 257, 306), 319, [94], 0, 327, some 304, 328⟩,
    ⟨329, none, none, 330, [98], 0, 338, some 328, 339⟩,
    ⟨340, none, none, 341, [57], 0, 349, some 339, 350⟩,
    ⟨351, none, none, 352, [101], 0, 360, some 350, 361⟩,
    ⟨362, none, some ([324, 326, 335, 337, 346, 348, 357, 359], 314, 363), 376, [104], 0, 384, some 361, 385⟩,
    ⟨386, none, none, 387, [126], 0, 395, some 385, 396⟩,
    ⟨397, none, none, 398, [124], 0, 406, some 396, 407⟩,
    ⟨408, none, none, 409, [108], 0, 417, some 407, 418⟩,
    ⟨419, none, some ([381, 383, 392, 394, 403, 405, 414, 416], 371, 420), 433, [123], 0, 441, some 418, 442⟩,
    ⟨443, none, none, 444, [113], 0, 452, some 442, 453⟩,
    ⟨454, none, none, 455, [121], 0, 463, some 453, 464⟩,
    ⟨465, none, none, 466, [85], 0, 474, some 464, 475⟩,
    ⟨476, none, some ([438, 440, 449, 451, 460, 462, 471, 473], 428, 477), 490, [122], 0, 498, some 475, 499⟩,
    ⟨500, none, none, 501, [99], 0, 509, some 499, 510⟩,
    ⟨511, none, none, 512, [120], 0, 520, some 510, 521⟩,
    ⟨522, none, none, 523, [107], 0, 531, some 521, 532⟩,
    ⟨533, none, some ([495, 497, 506, 508, 517, 519, 528, 530], 485, 534), 547, [114], 0, 555, some 532, 556⟩,
    ⟨557, none, none, 558, [56], 0, 566, some 556, 567⟩,
    ⟨568, none, none, 569, [103], 0, 577, some 567, 578⟩,
    ⟨579, none, none, 580, [96], 0, 588, some 578, 589⟩,
    ⟨590, none, some ([552, 554, 563, 565, 574, 576, 585, 587], 542, 591), 604, [87], 0, 612, some 589, 613⟩,
    ⟨614, none, none, 615, [89], 0, 623, some 613, 624⟩,
    ⟨625, none, none, 626, [88], 0, 634, some 624, 635⟩,
    ⟨636, none, none, 637, [115], 0, 645, some 635, 646⟩,
    ⟨647, none, some ([609, 611, 620, 622, 631, 633, 642, 644], 599, 648), 661, [72], 0, 669, some 646, 670⟩,
    ⟨671, none, none, 672, [64], 0, 680, some 670, 681⟩,
    ⟨682, none, none, 683, [111], 0, 691, some 681, 692⟩,
    ⟨693, none, none, 694, [92], 0, 702, some 692, 703⟩,
    ⟨704, none, some ([666, 668, 677, 679, 688, 690, 699, 701], 656, 705), 718, [97], 0, 726, some 703, 727⟩,
    ⟨728, none, none, 729, [110], 0, 737, some 727, 738⟩,
    ⟨739, none, none, 740, [125], 0, 748, some 738, 749⟩,
    ⟨750, none, none, 751, [73], 0, 759, some 749, 760⟩,
    ⟨761, none, some ([723, 725, 734, 736, 745, 747, 756, 758], 713, 762), 775, [100], 0, 783, some 760, 784⟩,
    ⟨785, none, none, 786, [55], 0, 794, some 784, 795⟩,
    ⟨796, none, none, 797, [118], 0, 805, some 795, 806⟩]

/-- The product section's table. -/
def prodTab (first : ℕ) : List PPos := if first = 1 then prodTab1 else prodTab0

/-- The last running sum. -/
def accL (first : ℕ) : ℕ := if first = 1 then 808 else 806

/-- The offset of the values from the squeeze of `s` on: `__L0`'s are `__L1`'s plus `2`. -/
def layOff (first : ℕ) : ℕ := 2 - 2 * first

/-- The padding run's first zero (`fs_perm`'s value slots), the run set at the product's first
permutation. -/
def zeroV (first : ℕ) : ℕ := if first = 1 then 179 else 188

/-! ## Head, check, squeeze, Horner -/

/-- The projection plus `ι·κ` against the claim's value. -/
def checkT (a : ℕ) : List Stmt :=
  [.atom (.load (.n (a + 1)) (.n (valf% «keccak_layer» "claim")) 1), .atom (.mul (.n (a + 2)) (.n (valf% «keccak_layer» "iota")) (.n (a + 1))),
    .atom (.add (.n (a + 3)) (.n a) (.n (a + 2))), .atom (.load (.n (a + 4)) (.n (valf% «keccak_layer» "claim")) 0),
    .atom (.assertEq (.n (a + 3)) (.n (a + 4)))]

/-- The capacity values the product leaves: the cells `8..12` of its last permutation's run. -/
def capF (first : ℕ) : List V := if first = 1 then vRun 761 5 else vRun 770 5

/-- The waiting cells the product leaves. -/
def pendF (first : ℕ) : List (V × V) :=
  if first = 1 then [(.n 771, .n 773), (.n 782, .n 784), (.n 793, .n 795), (.n 804, .n 806)]
  else [(.n 780, .n 782), (.n 791, .n 793), (.n 802, .n 804)]

/-- The squeeze of `s`'s challenge: at `first = 1` the full queue's permutation, at `first = 0` the
three waiting scalars' (the third's cells copied into the tail run from `811`, `tail3T`), its run
from `layOff first + 813`, its value slots at the padding run's zeros `zeroV first`; the challenge
(`challengeT`) at `layOff first + 828`. -/
def sqT (first : ℕ) : List Stmt :=
  if first = 1 then
    [permA (pendCellsV (pendF 1) ++ capF 1) (vRun 813 13) 179] ⧺ challengeT (.n 813) (.n 814) 826
  else
    tail3T (.n 802) (.n 804) 811 ⧺
      [permA (rateIns 3 [.n 780, .n 782, .n 791, .n 793, .n 802, .n 804] 811 ++ capF 0) (vRun 815 13) 188] ⧺
        challengeT (.n 815) (.n 816) 828

/-- The point `s = (t^2 + t + x^61)·y⁻¹` (`keccakLayerPoint`) from the challenge `t` at `o + 828`,
at `o + 834`. -/
def pointT (o : ℕ) : List Stmt :=
  [.atom (.mul (.n (o + 829)) (.n (o + 828)) (.n (o + 828))),
    .atom (.add (.n (o + 830)) (.n (o + 829)) (.n (o + 828))),
    .atom (.const (.n (o + 831)) (word 2305843009213693952 0)),
    .atom (.add (.n (o + 832)) (.n (o + 830)) (.n (o + 831))),
    .atom (.const (.n (o + 833)) (word 1 0 1)),
    .atom (.mul (.n (o + 834)) (.n (o + 832)) (.n (o + 833)))]

/-- The product at `s`, Horner from the top coefficient `a 46`, from the value `b`. -/
def hornerT (a : ℕ → ℕ) (s b : ℕ) : List Stmt :=
  ((List.range 46).map fun j ↦
    [.atom (.mul (.n (b + 2 * j)) (.n (if j = 0 then a 46 else b + 2 * j - 1)) (.n s)),
      .atom (.add (.n (b + 2 * j + 1)) (.n (b + 2 * j)) (.n (a (45 - j))))]).flatten

/-! ## The pack rounds and the local rounds -/

/-- The pack rounds' first record (`rounds`, `o + 1010`: the address of `s`'s run, the cursor past
the product, the product at `s`), the eight-round loop on `step_g`, and the remainder loop on
`rem_g` from `rounds·step_g`, `prev_point·step_g⁸`, `point·step_g⁸`. -/
def packSetupT (o first : ℕ) : List Stmt :=
  [.atom (.load (.n (o + 1008)) (.n (valf% «keccak_layer» "claim")) 2),
    .atom (.hint (.allocDyn (.n (o + 1009)) (.n (valf% «keccak_layer» "y_g")))),
    .atom (.hint (.alloc (.n (o + 1010)) 33)),
    addrT (o + 1011) (vRun (o + 813) 13),
    .atom (.load (.n (o + 1011)) (.n (o + 1010)) 0),
    .atom (.const (.n (o + 1012)) (word 140737488355328 0)),
    .atom (.mul (.n (o + 1013)) (.n (valf% «keccak_layer» "cursor@1")) (.n (o + 1012))),
    .atom (.load (.n (o + 1013)) (.n (o + 1010)) 11), .atom (.load (.n (o + 1007)) (.n (o + 1010)) 22),
    .atom (.const (.n (o + 1014)) (word 1 0)),
    .atom (.add (.n (o + 1015)) (.n (o + 1014)) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.const (.n (o + 1016)) (word 1 0)),
    .callIf (.n (o + 1015)) (packLoopName first)
      [.n (o + 1016), .n (valf% «keccak_layer» "step_g"), .n (o + 1010), .n (o + 1008), .n (o + 1009)],
    .atom (.mul (.n (o + 1017)) (.n (o + 1010)) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 1018)) (.n (valf% «keccak_layer» "step_g")) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 1019)) (.n (o + 1018)) (.n (o + 1018))),
    .atom (.mul (.n (o + 1020)) (.n (o + 1019)) (.n (o + 1019))),
    .atom (.mul (.n (o + 1021)) (.n (o + 1008)) (.n (o + 1020))),
    .atom (.mul (.n (o + 1022)) (.n (valf% «keccak_layer» "step_g")) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 1023)) (.n (o + 1022)) (.n (o + 1022))),
    .atom (.mul (.n (o + 1024)) (.n (o + 1023)) (.n (o + 1023))),
    .atom (.mul (.n (o + 1025)) (.n (o + 1009)) (.n (o + 1024))),
    .atom (.const (.n (o + 1026)) (word 1 0)),
    .atom (.add (.n (o + 1027)) (.n (o + 1026)) (.n (valf% «keccak_layer» "rem_g"))),
    .atom (.const (.n (o + 1028)) (word 1 0)),
    .callIf (.n (o + 1027)) (remLoopName first)
      [.n (o + 1028), .n (valf% «keccak_layer» "rem_g"), .n (o + 1017), .n (o + 1021), .n (o + 1025)]]

/-- The last record (`rounds·step_g·rem_g`) read, the local point allocated. -/
def lastT (o : ℕ) : List Stmt :=
  [.atom (.mul (.n (o + 1029)) (.n (o + 1017)) (.n (valf% «keccak_layer» "rem_g")))] ⧺
    (List.range 3).map (fun j ↦ .atom (.load (.n (o + 1030 + j)) (.n (o + 1029)) (11 * j))) ⧺
    [.atom (.hint (.alloc (.n (o + 1033)) 11))]

/-- The first local round's loads of the state's cells through the last record's pointer. -/
def loc0Pre (first : ℕ) : List Stmt := stLoadT (.n (layOff first + 1030)) (layOff first + 1061)

/-- The eleven local rounds. -/
def layerLocalT (first : ℕ) : List Stmt :=
  localRoundsT (.n (layOff first + 1031)) (.n (layOff first + 1033)) (.n (layOff first + 1032))
    (loc0Pre first) (vRun (layOff first + 1061) 5) (zeroV first) (layOff first + 1034)
    (layOff first + 1070) 11

/-- `t`'s three words, from the cursor `o + 1031`. -/
def tReadsT (o : ℕ) : List Stmt :=
  fsNextT (.n (o + 1031)) 33 (o + 1644) ⧺ fsNextT (.n (o + 1031)) 34 (o + 1653) ⧺
    fsNextT (.n (o + 1031)) 35 (o + 1662)

/-- The lane weights of the local point (`f_lanes[LANE_OFF + i]`). -/
def laneW (o i : ℕ) : ℕ := eqfVal (o + 1671) 5 25 4 i

/-! ## The first claim's weight -/

/-- The low four slice coordinates' factor from `B` (at `B + 22`): `1 + local_0 (1 + g)`, times
`1 + local_t (1 + g^(2^t))` for `t = 1, 2, 3`. -/
def lowT (loc : V) (B : ℕ) : List Stmt :=
  [.atom (.const (.n B) (word 1 0)), .atom (.load (.n (B + 1)) loc 0),
    .atom (.const (.n (B + 2)) (word 3 0)), .atom (.mul (.n (B + 3)) (.n (B + 1)) (.n (B + 2))),
    .atom (.add (.n (B + 4)) (.n B) (.n (B + 3)))] ⧺
  ((List.range 3).map fun t ↦
    [.atom (.const (.n (B + 5 + 6 * t)) (word 1 0)),
      .atom (.load (.n (B + 6 + 6 * t)) loc (t + 1)),
      .atom (.const (.n (B + 7 + 6 * t)) (word (2 ^ (2 ^ (t + 1)) + 1) 0)),
      .atom (.mul (.n (B + 8 + 6 * t)) (.n (B + 6 + 6 * t)) (.n (B + 7 + 6 * t))),
      .atom (.add (.n (B + 9 + 6 * t)) (.n (B + 5 + 6 * t)) (.n (B + 8 + 6 * t))),
      .atom (.mul (.n (B + 10 + 6 * t)) (.n (B + 4 + 6 * t)) (.n (B + 9 + 6 * t)))]).flatten

/-- The blocks from `B` (`z4`, `z5` at `B`, `B + 1`): `Q_0 = 0` at `B + 6`, `Q_k` at
`blkV B k = B + 3 + 4k`, `k = 1 … 4`. -/
def blocksT (loc : V) (B : ℕ) : List Stmt :=
  [.atom (.load (.n B) loc 4), .atom (.load (.n (B + 1)) loc 5),
    .atom (.const (.n (B + 2)) (word 1 0)), .atom (.add (.n (B + 3)) (.n (B + 2)) (.n B)),
    .atom (.const (.n (B + 4)) (word 1 0)), .atom (.add (.n (B + 5)) (.n (B + 4)) (.n (B + 1))),
    .atom (.const (.n (B + 6)) 0),
    .atom (.mul (.n (B + 7)) (.n (B + 3)) (.n (B + 5))),
    .atom (.const (.n (B + 8)) (word (2 ^ 16) 0)), .atom (.mul (.n (B + 9)) (.n B) (.n (B + 5))),
    .atom (.mul (.n (B + 10)) (.n (B + 8)) (.n (B + 9))), .atom (.add (.n (B + 11)) (.n (B + 7)) (.n (B + 10))),
    .atom (.const (.n (B + 12)) (word (2 ^ 32) 0)), .atom (.mul (.n (B + 13)) (.n (B + 3)) (.n (B + 1))),
    .atom (.mul (.n (B + 14)) (.n (B + 12)) (.n (B + 13))),
    .atom (.add (.n (B + 15)) (.n (B + 11)) (.n (B + 14))),
    .atom (.const (.n (B + 16)) (word (2 ^ 48) 0)), .atom (.mul (.n (B + 17)) (.n B) (.n (B + 1))),
    .atom (.mul (.n (B + 18)) (.n (B + 16)) (.n (B + 17))),
    .atom (.add (.n (B + 19)) (.n (B + 15)) (.n (B + 18)))]

/-- Where `blocksT B` writes `Q_k`, `k ≤ 4`. -/
def blkV (B k : ℕ) : ℕ := if k = 0 then B + 6 else B + 3 + 4 * k

/-- `Σ_lane f[lane]·words[lane]` from `B` (at `B + 73`). -/
def lanesSumT (lp : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt :=
  [.atom (.load (.n B) lp 0), .atom (.mul (.n (B + 1)) (.n (f 0)) (.n B))] ⧺
  ((List.range 24).map fun i ↦
    [.atom (.load (.n (B + 2 + 3 * i)) lp (i + 1)),
      .atom (.mul (.n (B + 3 + 3 * i)) (.n (f (i + 1))) (.n (B + 2 + 3 * i))),
      .atom (.add (.n (B + 4 + 3 * i)) (.n (B + 1 + 3 * i)) (.n (B + 3 + 3 * i)))]).flatten

/-- Output window `k` from `b`: its word read at `lp` times `SCALE` (no product when
`SCALE = 1`), times its blocks `Q_END + Q_FROM`. Returns the statements and the product's value,
the last. -/
def owinCore (lp : V) (blk : ℕ → ℕ) (k b : ℕ) : List Stmt × ℕ :=
  let sv := if owScaleW k = (1, 0, 0) then b else b + 2
  ((if owScaleW k = (1, 0, 0) then [.atom (.load (.n b) lp (owWord k))] else
      [.atom (.load (.n b) lp (owWord k)), .atom (.const (.n (b + 1)) (owScale k)),
        .atom (.mul (.n (b + 2)) (.n b) (.n (b + 1)))]) ++
    [.atom (.add (.n (sv + 1)) (.n (blk (owEnd k / 16))) (.n (blk (owFrom k / 16)))),
      .atom (.mul (.n (sv + 2)) (.n sv) (.n (sv + 1)))],
    sv + 2)

/-- Window `k` from `b` onto the lane's running sum `acc`: the statements, the next value and the
sum's value. -/
def owinT (lp : V) (blk : ℕ → ℕ) (k b : ℕ) : Option ℕ → List Stmt × ℕ × ℕ
  | none => ((owinCore lp blk k b).1, (owinCore lp blk k b).2 + 1, (owinCore lp blk k b).2)
  | some t => ((owinCore lp blk k b).1 ++
      [.atom (.add (.n ((owinCore lp blk k b).2 + 1)) (.n t) (.n (owinCore lp blk k b).2))],
      (owinCore lp blk k b).2 + 2, (owinCore lp blk k b).2 + 1)

/-- The windows `ks` of a lane from `b`, onto `acc`. -/
def owinsT (lp : V) (blk : ℕ → ℕ) : List ℕ → ℕ → Option ℕ → List Stmt × ℕ × Option ℕ
  | [], b, acc => ([], b, acc)
  | k :: ks, b, acc =>
      let r := owinT lp blk k b acc
      let s := owinsT lp blk ks r.2.1 (some r.2.2)
      (r.1 ++ s.1, s.2.1, s.2.2)

/-- The lanes `ls` from `b`, onto the total `tot`: a lane with windows adds `f[lane]` times their
sum. Returns the statements, the next value and the total's value. -/
def lanesWinT (lp : V) (blk f : ℕ → ℕ) : List ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ
  | [], b, tot => ([], b, tot)
  | l :: ls, b, tot =>
      match owinsT lp blk (owLanes l) b none with
      | (_, _, none) => lanesWinT lp blk f ls b tot
      | (s, b', some w) =>
          let r := lanesWinT lp blk f ls (b' + 2) (b' + 1)
          (s ++ [.atom (.mul (.n b') (.n (f l)) (.n w)), .atom (.add (.n (b' + 1)) (.n tot) (.n b'))] ++ r.1,
            r.2.1, r.2.2)

/-- The lanes' windows of the first weight section from `B`. -/
def firstWins (lp : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt × ℕ × ℕ :=
  lanesWinT lp (blkV (B + 23)) f (List.range 25) (B + 118) (B + 117)

/-- **The first claim's weight** from `B` (`verifier::keccak::output_weights` at the local point):
`low` (`lowT`), the blocks (`blocksT`), `Σ_lane f[lane]·words[lane]` times `Q_4` (`B + 117`),
the lanes' windows (`lanesWinT`), and `low` times the total. -/
def lanesEqT (lp loc : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt :=
  lowT loc B ⧺ blocksT loc (B + 23) ⧺ lanesSumT lp f (B + 43) ⧺
    [.atom (.mul (.n (B + 117)) (.n (B + 116)) (.n (blkV (B + 23) 4)))] ⧺ (firstWins lp f B).1 ⧺
    [.atom (.mul (.n (firstWins lp f B).2.1) (.n (B + 22)) (.n (firstWins lp f B).2.2))]

/-! ## A later claim's weight: `keccak_shifts_eq` -/

/-- Bit `t` of the two points from `B`: `a_t`, `b_t`, `1`, `1 + a_t`, `1`, `1 + b_t`,
`(1 + a_t)(1 + b_t)`, `a_t b_t`, then the weights `e_t = (1 + a_t)(1 + b_t) + a_t b_t`, and below
the top bit `u_t = a_t (1 + b_t)`, `v_t = (1 + a_t) b_t`, at the top bit `s_t = a_t + b_t`
. -/
def bitT (aP bP : V) (t B : ℕ) : List Stmt :=
  [.atom (.load (.n B) aP t), .atom (.load (.n (B + 1)) bP t),
    .atom (.const (.n (B + 2)) (word 1 0)), .atom (.add (.n (B + 3)) (.n (B + 2)) (.n B)),
    .atom (.const (.n (B + 4)) (word 1 0)), .atom (.add (.n (B + 5)) (.n (B + 4)) (.n (B + 1))),
    .atom (.mul (.n (B + 6)) (.n (B + 3)) (.n (B + 5))), .atom (.mul (.n (B + 7)) (.n B) (.n (B + 1))),
    .atom (.add (.n (B + 8)) (.n (B + 6)) (.n (B + 7)))] ⧺
  if t = 5 then [.atom (.add (.n (B + 9)) (.n B) (.n (B + 1)))]
  else [.atom (.mul (.n (B + 9)) (.n B) (.n (B + 5))), .atom (.mul (.n (B + 10)) (.n (B + 3)) (.n (B + 1)))]

/-- `carry_step(c0, c1, n0, n1, e, u, v, t)` from `B`. -/
def carryT (c0 c1 : ℕ → ℕ) (e u v : ℕ) (t B : ℕ) : List Stmt :=
  [.atom (.mul (.n B) (.n (c0 0)) (.n e)), .atom (.mul (.n (B + 1)) (.n (c0 0)) (.n u)),
    .atom (.mul (.n (B + 2)) (.n (c0 0)) (.n v))] ⧺
  ((List.range (2 ^ t - 1)).map fun i ↦
    [.atom (.mul (.n (B + 3 + 8 * i)) (.n (c0 (i + 1))) (.n e)),
      .atom (.mul (.n (B + 4 + 8 * i)) (.n (c1 (i + 1))) (.n u)),
      .atom (.add (.n (B + 5 + 8 * i)) (.n (B + 3 + 8 * i)) (.n (B + 4 + 8 * i))),
      .atom (.mul (.n (B + 6 + 8 * i)) (.n (c1 (i + 1))) (.n v)),
      .atom (.mul (.n (B + 7 + 8 * i)) (.n (c0 (i + 1))) (.n u)),
      .atom (.mul (.n (B + 8 + 8 * i)) (.n (c0 (i + 1))) (.n v)),
      .atom (.mul (.n (B + 9 + 8 * i)) (.n (c1 (i + 1))) (.n e)),
      .atom (.add (.n (B + 10 + 8 * i)) (.n (B + 8 + 8 * i)) (.n (B + 9 + 8 * i)))]).flatten

/-- Where `carryT` writes `n0[q]`. -/
def carryN0 (t B q : ℕ) : ℕ :=
  if q = 0 then B else if q = 2 ^ t then B + 1 else if q < 2 ^ t then B + 5 + 8 * (q - 1)
  else B + 7 + 8 * (q - 2 ^ t - 1)

/-- Where `carryT` writes `n1[q]` (`q ≠ 0`). -/
def carryN1 (t B q : ℕ) : ℕ :=
  if q = 2 ^ t then B + 2 else if q < 2 ^ t then B + 6 + 8 * (q - 1)
  else B + 10 + 8 * (q - 2 ^ t - 1)

/-- `carry_wrap(c0, c1, out, e, s, t)` from `B`. -/
def carryWrapT (c0 c1 : ℕ → ℕ) (e s : ℕ) (t B : ℕ) : List Stmt :=
  [.atom (.mul (.n B) (.n (c0 0)) (.n e)), .atom (.mul (.n (B + 1)) (.n (c0 0)) (.n s))] ⧺
  ((List.range (2 ^ t - 1)).map fun i ↦
    [.atom (.mul (.n (B + 2 + 6 * i)) (.n (c0 (i + 1))) (.n e)),
      .atom (.mul (.n (B + 3 + 6 * i)) (.n (c1 (i + 1))) (.n s)),
      .atom (.add (.n (B + 4 + 6 * i)) (.n (B + 2 + 6 * i)) (.n (B + 3 + 6 * i))),
      .atom (.mul (.n (B + 5 + 6 * i)) (.n (c0 (i + 1))) (.n s)),
      .atom (.mul (.n (B + 6 + 6 * i)) (.n (c1 (i + 1))) (.n e)),
      .atom (.add (.n (B + 7 + 6 * i)) (.n (B + 5 + 6 * i)) (.n (B + 6 + 6 * i)))]).flatten

/-- Where `carryWrapT` writes `out[q]`. -/
def wrapOut (t B q : ℕ) : ℕ :=
  if q = 0 then B else if q = 2 ^ t then B + 1 else if q < 2 ^ t then B + 4 + 6 * (q - 1)
  else B + 7 + 6 * (q - 2 ^ t - 1)

/-- The shifts `keccak_form` uses: `ρ` and `ρ + 1`, ascending (`KECCAK_SHIFT_USED`). -/
def shiftUsed : List ℕ :=
  ((List.range 64).filter fun r ↦ keccakRho.contains r || keccakRho.contains ((r + 63) % 64))

/-- `shifts[r]` for the used `r` from `b`: `low0[r % 8]·high[r / 8]`, plus
`low1[r % 8]·high[r / 8 + 1]` unless `r % 8 = 0`. -/
def shOutT (low0 low1 high : ℕ → ℕ) : List ℕ → ℕ → List Stmt
  | [], _ => []
  | r :: rs, b =>
      if r % 8 = 0 then
        .atom (.mul (.n b) (.n (low0 0)) (.n (high (r / 8)))) :: shOutT low0 low1 high rs (b + 1)
      else
        [.atom (.mul (.n b) (.n (low0 (r % 8))) (.n (high (r / 8)))),
          .atom (.mul (.n (b + 1)) (.n (low1 (r % 8))) (.n (high ((r / 8 + 1) % 8)))),
          .atom (.add (.n (b + 2)) (.n b) (.n (b + 1)))] ⧺ shOutT low0 low1 high rs (b + 3)

/-- Where `shOutT` writes `shifts[r]`. -/
def shOutV : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: rs, b, q =>
      if r % 8 = 0 then (if q = r then b else shOutV rs (b + 1) q)
      else (if q = r then b + 2 else shOutV rs (b + 3) q)

/-- The bit weights' values from `B0`. -/
def bitEv (B0 t : ℕ) : ℕ := B0 + 11 * t + 8
def bitUv (B0 t : ℕ) : ℕ := B0 + 11 * t + 9
def bitVv (B0 t : ℕ) : ℕ := B0 + 11 * t + 10
def bitSv (B0 t : ℕ) : ℕ := B0 + 11 * t + 9

/-- `keccak_shifts_eq(a, b, shifts)` from `B0`: the six bits, the low carries (bits `1`, `2` on
bit `0`), the high ones (bit `4` on bit `3`, bit `5` wrapping), the used shifts. -/
def shiftsT (aP bP : V) (B0 : ℕ) : List Stmt :=
  ((List.range 6).map fun t ↦ bitT aP bP t (B0 + 11 * t)).flatten ⧺
  carryT (fun p ↦ if p = 0 then bitEv B0 0 else bitUv B0 0) (fun _ ↦ bitVv B0 0)
    (bitEv B0 1) (bitUv B0 1) (bitVv B0 1) 1 (B0 + 65) ⧺
  carryT (carryN0 1 (B0 + 65)) (carryN1 1 (B0 + 65)) (bitEv B0 2) (bitUv B0 2) (bitVv B0 2) 2
    (B0 + 76) ⧺
  carryT (fun p ↦ if p = 0 then bitEv B0 3 else bitUv B0 3) (fun _ ↦ bitVv B0 3)
    (bitEv B0 4) (bitUv B0 4) (bitVv B0 4) 1 (B0 + 103) ⧺
  carryWrapT (carryN0 1 (B0 + 103)) (carryN1 1 (B0 + 103)) (bitEv B0 5) (bitSv B0 5) 2 (B0 + 114) ⧺
  shOutT (carryN0 2 (B0 + 76)) (carryN1 2 (B0 + 76)) (wrapOut 2 (B0 + 114)) shiftUsed (B0 + 134)

/-- Where `shiftsT` writes `shifts[r]`. -/
def shiftsV (B0 r : ℕ) : ℕ := shOutV shiftUsed (B0 + 134) r

/-- The value after `shiftsT`. -/
def shiftsEnd (B0 : ℕ) : ℕ := B0 + 244

/-! ## A later claim's weight: `keccak_form` -/

/-- An addition onto a running sum (none: the first term, no statement). -/
def addOpt (o : Option ℕ) (v b : ℕ) : List Stmt × ℕ × ℕ :=
  match o with
  | none => ([], b, v)
  | some t => ([.atom (.add (.n b) (.n t) (.n v))], b + 1, b)

/-- The running sums of `keccak_form`: the total, a column's sums and its `f` sum. -/
structure FAcc where
  tot : Option ℕ
  acc : Option ℕ
  accn : Option ℕ
  facc : Option ℕ

/-- Lane `lane` from `b`: its weight read, `moved`, `f·moved` onto the total, `moved` and the
next shift's product onto the column, `f` onto the column's. -/
def formEnt (lp : V) (sh f : ℕ → ℕ) (lane b : ℕ) (st : FAcc) : List Stmt × ℕ × FAcc :=
  let r1 := addOpt st.tot (b + 2) (b + 3)
  let r2 := addOpt st.acc (b + 1) r1.2.1
  let r3 := addOpt st.accn r2.2.1 (r2.2.1 + 1)
  let r4 := addOpt st.facc (f lane) r3.2.1
  ([.atom (.load (.n b) lp (keccakPi lane)),
    .atom (.mul (.n (b + 1)) (.n b) (.n (sh (keccakRho.getD lane 0)))),
    .atom (.mul (.n (b + 2)) (.n (f lane)) (.n (b + 1)))] ⧺ r1.1 ++ r2.1 ⧺
    [.atom (.mul (.n r2.2.1) (.n b) (.n (sh ((keccakRho.getD lane 0 + 1) % 64))))] ⧺ r3.1 ++ r4.1,
    r4.2.1, ⟨some r1.2.2, some r2.2.2, some r3.2.2, some r4.2.2⟩)

/-- The lanes `x + 5y` of a column, `y ∈ ys`. -/
def formEnts (lp : V) (sh f : ℕ → ℕ) (x : ℕ) : List ℕ → ℕ → FAcc → List Stmt × ℕ × FAcc
  | [], b, st => ([], b, st)
  | y :: ys, b, st =>
      let e := formEnt lp sh f (x + 5 * y) b st
      let r := formEnts lp sh f x ys e.2.1 e.2.2
      (e.1 ++ r.1, r.2.1, r.2.2)

/-- The columns `x ∈ xs`: each one's lanes, then its sums copied (`column`, `column_next`,
`f_column`). Returns the statements, the next value, the total and the copies. -/
def formCols (lp : V) (sh f : ℕ → ℕ) : List ℕ → ℕ → Option ℕ →
    List Stmt × ℕ × Option ℕ × List (ℕ × ℕ × ℕ)
  | [], b, tot => ([], b, tot, [])
  | x :: xs, b, tot =>
      let e := formEnts lp sh f x [0, 1, 2, 3, 4] b ⟨tot, none, none, none⟩
      let b1 := e.2.1
      let r := formCols lp sh f xs (b1 + 3) e.2.2.tot
      (e.1 ⧺ [.atom (.copy (.n b1) (.n (e.2.2.acc.getD 0))),
          .atom (.copy (.n (b1 + 1)) (.n (e.2.2.accn.getD 0))),
          .atom (.copy (.n (b1 + 2)) (.n (e.2.2.facc.getD 0)))] ⧺ r.1,
        r.2.1, r.2.2.1, (b1, b1 + 1, b1 + 2) :: r.2.2.2)

/-- The final loop: `total += f_column[x]·(column[x + 1] + column_next[x - 1])`. -/
def formFin (cols : List (ℕ × ℕ × ℕ)) : List ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ
  | [], b, tot => ([], b, tot)
  | x :: xs, b, tot =>
      let r := formFin cols xs (b + 3) (b + 2)
      ([.atom (.add (.n b) (.n (cols.getD ((x + 1) % 5) default).1)
          (.n (cols.getD ((x + 4) % 5) default).2.1)),
        .atom (.mul (.n (b + 1)) (.n (cols.getD x default).2.2) (.n b)),
        .atom (.add (.n (b + 2)) (.n tot) (.n (b + 1)))] ⧺ r.1, r.2.1, r.2.2)

/-- `keccak_form(lanes, shifts, f_lanes, LANE_OFF)` from `B`: the statements, the next value and
the total's value. -/
def formAll (lp : V) (sh f : ℕ → ℕ) (B : ℕ) : List Stmt × ℕ × ℕ :=
  let c := formCols lp sh f [0, 1, 2, 3, 4] B none
  let r := formFin c.2.2.2 [0, 1, 2, 3, 4] c.2.1 (c.2.2.1.getD 0)
  (c.1 ++ r.1, r.2.1, r.2.2)

/-! ## The weight section and the tail -/

/-- The weight section; a later claim's weight copied out of `keccak_form`'s total. -/
def weightT (first o : ℕ) : List Stmt :=
  if first = 1 then
    .atom (.load (.n (o + 1740)) (.n (valf% «keccak_layer» "claim")) 3) ::
      lanesEqT (.n (o + 1740)) (.n (o + 1033)) (laneW o) (o + 1741)
  else
    [.atom (.load (.n (o + 1740)) (.n (valf% «keccak_layer» "claim")) 3),
      .atom (.load (.n (o + 1741)) (.n (valf% «keccak_layer» "claim")) 4)] ⧺
      shiftsT (.n (o + 1741)) (.n (o + 1033)) (o + 1742) ⧺
      (formAll (.n (o + 1740)) (shiftsV (o + 1742)) (laneW o) (shiftsEnd (o + 1742))).1 ⧺
      [.atom (.copy (.n (formAll (.n (o + 1740)) (shiftsV (o + 1742)) (laneW o)
        (shiftsEnd (o + 1742))).2.1)
        (.n (formAll (.n (o + 1740)) (shiftsV (o + 1742)) (laneW o) (shiftsEnd (o + 1742))).2.2))]

/-- The weight's value. -/
def weightVal (first o : ℕ) : ℕ :=
  if first = 1 then (firstWins (.n (o + 1740)) (laneW o) (o + 1741)).2.1
  else (formAll (.n (o + 1740)) (shiftsV (o + 1742)) (laneW o) (shiftsEnd (o + 1742))).2.1

/-- The value after the weight section. -/
def weightEnd (first o : ℕ) : ℕ :=
  if first = 1 then (firstWins (.n (o + 1740)) (laneW o) (o + 1741)).2.1 + 1
  else (formAll (.n (o + 1740)) (shiftsV (o + 1742)) (laneW o) (shiftsEnd (o + 1742))).2.1 + 1

/-- The next claim's lanes: `f[x] + β (f[x - 1] + β f[x - 2])` in each row, from `B`. -/
def lanesOutT (beta : ℕ) (f : ℕ → ℕ) (lp B : ℕ) : List Stmt :=
  ((List.range 25).map fun i ↦
    [.atom (.mul (.n (B + 4 * i)) (.n beta) (.n (f ((i % 5 + 3) % 5 + 5 * (i / 5))))),
      .atom (.add (.n (B + 4 * i + 1)) (.n (f ((i % 5 + 4) % 5 + 5 * (i / 5)))) (.n (B + 4 * i))),
      .atom (.mul (.n (B + 4 * i + 2)) (.n beta) (.n (B + 4 * i + 1))),
      .atom (.add (.n (B + 4 * i + 3)) (.n (f i)) (.n (B + 4 * i + 2))),
      .atom (.load (.n (B + 4 * i + 3)) (.n lp) i)]).flatten

/-- The value after `eqfT pt off n count b`. -/
def eqfEnd (n count b : ℕ) : ℕ := eqfBase b (n - 1) + 3 + 2 ^ (n - 1) + eqfK n count (n - 1)

/-- The lane and slice offsets of a later claim's weight at position `2^i - 1` of lane `0`: `θ`'s
transpose through `ρ`, `π`. -/
def flipOffs (i : ℕ) : List (ℕ × ℕ) :=
  (keccakPi 0, (2 ^ i - 1 + keccakRho.getD 0 0) % 64) ::
    (List.range 5).flatMap fun y ↦
      [(keccakPi (1 + 5 * y), (2 ^ i - 1 + keccakRho.getD (1 + 5 * y) 0) % 64),
        (keccakPi (4 + 5 * y), (2 ^ i + keccakRho.getD (4 + 5 * y) 0) % 64)]

/-- `slice_weight`'s factor for slice `z`: the top coordinate's (`top`) when `z ≥ 32`, else
`1 + top` (`top1`). -/
def topOf (top top1 z : ℕ) : ℕ := if z / 32 = 1 then top else top1

/-- Flip `i` from `b`: over `flipOffs i`, the lane weight read at `lp`, the slice
weight `slices[z % 32]·top(z)`, their product, summed; the flip at `b + 42`. -/
def lflipT (lp : V) (sl : ℕ → ℕ) (top top1 i b : ℕ) : List Stmt :=
  match flipOffs i with
  | [] => []
  | o :: os =>
      [.atom (.load (.n b) lp o.1), .atom (.mul (.n (b + 1)) (.n (sl (o.2 % 32))) (.n (topOf top top1 o.2))),
        .atom (.mul (.n (b + 2)) (.n b) (.n (b + 1)))] ⧺
      ((List.range os.length).map fun k ↦
        [.atom (.load (.n (b + 3 + 4 * k)) lp (os.getD k default).1),
          .atom (.mul (.n (b + 4 + 4 * k)) (.n (sl ((os.getD k default).2 % 32)))
            (.n (topOf top top1 (os.getD k default).2))),
          .atom (.mul (.n (b + 5 + 4 * k)) (.n (b + 3 + 4 * k)) (.n (b + 4 + 4 * k))),
          .atom (.add (.n (b + 6 + 4 * k)) (.n (b + 2 + 4 * k))
            (.n (b + 5 + 4 * k)))]).flatten

/-- The slice tree of the local point's first five coordinates. -/
def sliceB (W : ℕ) : ℕ := W + 113

/-- The top coordinate, `top`; `top1 = 1 + top` at `+ 2`; the flips' buffer at `+ 3`. -/
def topV (W : ℕ) : ℕ := eqfEnd 5 32 (sliceB W)

/-- The flips, from `topV W + 4`, each `43` values; then their stores and the flips' pointer. -/
def lflipsT (W : ℕ) : List Stmt :=
  ((List.range 7).map fun i ↦
    lflipT (.n (W + 12)) (eqfVal (sliceB W) 5 32 4) (topV W) (topV W + 2) i (topV W + 4 + 43 * i) ⧺
      [.atom (.load (.n (topV W + 4 + 43 * i + 42)) (.n (topV W + 3)) i)]).flatten

/-- The final check, the squeeze of `β` (continuing the last local round's run, its tail run from
`W + 5`, the value slots at `z`, `z + 1`) into the run from `W + 9`, `β` its challenge at `W + 24`
(`challengeT`), the next claim's record, its flips, the return (the address of `β`'s run and the
cursor); `W` the first value, `wv` the weight's, `o` the offset. -/
def tailT (o W wv z : ℕ) : List Stmt :=
  [.atom (.mul (.n W) (.n (o + 915)) (.n (o + 1644))),
    .atom (.add (.n (W + 1)) (.n (o + 915)) (.n (o + 1653))),
    .atom (.mul (.n (W + 2)) (.n (W + 1)) (.n (o + 1662))),
    .atom (.add (.n (W + 3)) (.n W) (.n (W + 2))),
    .atom (.mul (.n (W + 4)) (.n wv) (.n (W + 3))),
    .atom (.assertEq (.n (W + 4)) (.n (o + 1643)))] ⧺
  tail3T (.n (o + 1668)) (.n (o + 1670)) (W + 5) ⧺
  [permA (rate3 (o + 1644) (W + 5) ++ vRun (o + 1628) 5) (vRun (W + 9) 13) z] ⧺
  challengeT (.n (W + 9)) (.n (W + 10)) (W + 22) ⧺
  [.atom (.mul (.n (W + 25)) (.n (W + 24)) (.n (o + 1662))),
    .atom (.add (.n (W + 26)) (.n (o + 1653)) (.n (W + 25))),
    .atom (.mul (.n (W + 27)) (.n (W + 24)) (.n (W + 26))),
    .atom (.add (.n (W + 28)) (.n (o + 1644)) (.n (W + 27))),
    .atom (.load (.n (W + 28)) (.n (valf% «keccak_layer» "out")) 0),
    .atom (.load (.n (o + 1009)) (.n (valf% «keccak_layer» "out")) 2),
    .atom (.load (.n (o + 1033)) (.n (valf% «keccak_layer» "out")) 4),
    .atom (.hint (.alloc (.n (W + 29)) 25))] ⧺
  lanesOutT (W + 24) (laneW o) (W + 29) (W + 30) ⧺
  [.atom (.load (.n (W + 29)) (.n (valf% «keccak_layer» "out")) 3)] ⧺
  eqfT (.n (o + 1033)) 0 5 32 (sliceB (W + 17)) ⧺
  [.atom (.load (.n (topV (W + 17))) (.n (o + 1033)) 5),
    .atom (.const (.n (topV (W + 17) + 1)) (word 1 0)),
    .atom (.add (.n (topV (W + 17) + 2)) (.n (topV (W + 17) + 1)) (.n (topV (W + 17)))),
    .atom (.hint (.alloc (.n (topV (W + 17) + 3)) 7))] ⧺
  lflipsT (W + 17) ⧺
  [.atom (.load (.n (topV (W + 17) + 3)) (.n (valf% «keccak_layer» "out")) 5),
    addrT (topV (W + 17) + 305) (vRun (W + 9) 13),
    .atom (.copy (.n (topV (W + 17) + 306)) (.n (topV (W + 17) + 305))),
    .atom (.const (.n (topV (W + 17) + 307)) (word 68719476736 0)),
    .atom (.mul (.n (topV (W + 17) + 308)) (.n (o + 1031)) (.n (topV (W + 17) + 307))),
    .atom (.copy (.n (topV (W + 17) + 309)) (.n (topV (W + 17) + 308))),
    .ret [.n (topV (W + 17) + 306), .n (topV (W + 17) + 309)]]

/-! ## The template -/

/-- **`keccak_layer__L{first}`'s body.** -/
def layerT (first : ℕ) : List Stmt :=
  headT first ⧺
    prodT (.n (valf% «keccak_layer» "sp@1")) (.n (valf% «keccak_layer» "cursor@1")) (muB first)
      (zeroV first) (prodTab first) ⧺
    checkT (accL first) ⧺ sqT first ⧺ pointT (layOff first) ⧺ rmfeBlockT (layOff first + 352) ⧺
    hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + 834) (layOff first + 916) ⧺
    packSetupT (layOff first) first ⧺ lastT (layOff first) ⧺ layerLocalT first ⧺
    tReadsT (layOff first) ⧺ eqfT (.n (layOff first + 1033)) 6 5 25 (layOff first + 1671) ⧺
    weightT first (layOff first) ⧺
    tailT (layOff first) (weightEnd first (layOff first)) (weightVal first (layOff first))
      (zeroV first)

end
end LeanVM.Guest.B1.VerifySub
