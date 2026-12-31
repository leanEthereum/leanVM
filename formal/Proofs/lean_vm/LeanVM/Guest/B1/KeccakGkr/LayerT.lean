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
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.LocalRounds
public import LeanVM.Guest.B1.KeccakGkr.PackLoop
import LeanVM.Core.Value.Bits

/-!
# `keccak_layer` as a template

The specializations `keccak_layer__L{first}` compile to one statement list up to
the head (`first = 1` copies the waiting word's two cells), the product's table (`prodTab first`,
whose first permutation follows the five loads of the state's cells through `fs0`), the squeeze of
`s`'s challenge (`sqT first`: at `first = 1` a full queue's permutation, at `first = 0` three scalars waiting)
and the first layer's weight section. From the squeeze of `s` on the values are at one of two offsets:
`o = layOff first` up to the first local round's loads, `q = locOff first` from its run on. Sections:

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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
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
    ⟨172, some 173, some ([11, 12, 146, 148, 156, 158, 167, 169], 173, 178), 191, [49], 0, 199, some 171, 200⟩,
    ⟨201, none, none, 202, [116], 0, 210, some 200, 211⟩,
    ⟨212, none, none, 213, [93], 0, 221, some 211, 222⟩,
    ⟨223, none, none, 224, [70], 0, 232, some 222, 233⟩,
    ⟨234, none, some ([196, 198, 207, 209, 218, 220, 229, 231], 186, 235), 248, [112], 0, 256, some 233, 257⟩,
    ⟨258, none, none, 259, [74], 0, 267, some 257, 268⟩,
    ⟨269, none, none, 270, [83], 0, 278, some 268, 279⟩,
    ⟨280, none, none, 281, [109], 0, 289, some 279, 290⟩,
    ⟨291, none, some ([253, 255, 264, 266, 275, 277, 286, 288], 243, 292), 305, [117], 0, 313, some 290, 314⟩,
    ⟨315, none, none, 316, [94], 0, 324, some 314, 325⟩,
    ⟨326, none, none, 327, [98], 0, 335, some 325, 336⟩,
    ⟨337, none, none, 338, [57], 0, 346, some 336, 347⟩,
    ⟨348, none, some ([310, 312, 321, 323, 332, 334, 343, 345], 300, 349), 362, [101], 0, 370, some 347, 371⟩,
    ⟨372, none, none, 373, [104], 0, 381, some 371, 382⟩,
    ⟨383, none, none, 384, [126], 0, 392, some 382, 393⟩,
    ⟨394, none, none, 395, [124], 0, 403, some 393, 404⟩,
    ⟨405, none, some ([367, 369, 378, 380, 389, 391, 400, 402], 357, 406), 419, [108], 0, 427, some 404, 428⟩,
    ⟨429, none, none, 430, [123], 0, 438, some 428, 439⟩,
    ⟨440, none, none, 441, [113], 0, 449, some 439, 450⟩,
    ⟨451, none, none, 452, [121], 0, 460, some 450, 461⟩,
    ⟨462, none, some ([424, 426, 435, 437, 446, 448, 457, 459], 414, 463), 476, [85], 0, 484, some 461, 485⟩,
    ⟨486, none, none, 487, [122], 0, 495, some 485, 496⟩,
    ⟨497, none, none, 498, [99], 0, 506, some 496, 507⟩,
    ⟨508, none, none, 509, [120], 0, 517, some 507, 518⟩,
    ⟨519, none, some ([481, 483, 492, 494, 503, 505, 514, 516], 471, 520), 533, [107], 0, 541, some 518, 542⟩,
    ⟨543, none, none, 544, [114], 0, 552, some 542, 553⟩,
    ⟨554, none, none, 555, [56], 0, 563, some 553, 564⟩,
    ⟨565, none, none, 566, [103], 0, 574, some 564, 575⟩,
    ⟨576, none, some ([538, 540, 549, 551, 560, 562, 571, 573], 528, 577), 590, [96], 0, 598, some 575, 599⟩,
    ⟨600, none, none, 601, [87], 0, 609, some 599, 610⟩,
    ⟨611, none, none, 612, [89], 0, 620, some 610, 621⟩,
    ⟨622, none, none, 623, [88], 0, 631, some 621, 632⟩,
    ⟨633, none, some ([595, 597, 606, 608, 617, 619, 628, 630], 585, 634), 647, [115], 0, 655, some 632, 656⟩,
    ⟨657, none, none, 658, [72], 0, 666, some 656, 667⟩,
    ⟨668, none, none, 669, [64], 0, 677, some 667, 678⟩,
    ⟨679, none, none, 680, [111], 0, 688, some 678, 689⟩,
    ⟨690, none, some ([652, 654, 663, 665, 674, 676, 685, 687], 642, 691), 704, [92], 0, 712, some 689, 713⟩,
    ⟨714, none, none, 715, [97], 0, 723, some 713, 724⟩,
    ⟨725, none, none, 726, [110], 0, 734, some 724, 735⟩,
    ⟨736, none, none, 737, [125], 0, 745, some 735, 746⟩,
    ⟨747, none, some ([709, 711, 720, 722, 731, 733, 742, 744], 699, 748), 761, [73], 0, 769, some 746, 770⟩,
    ⟨771, none, none, 772, [100], 0, 780, some 770, 781⟩,
    ⟨782, none, none, 783, [55], 0, 791, some 781, 792⟩,
    ⟨793, none, none, 794, [118], 0, 802, some 792, 803⟩]

/-- The product section's table, first = 0. -/
def prodTab0 : List PPos := [
    ⟨138, none, none, 139, [119], 0, 147, none, 147⟩,
    ⟨148, none, none, 149, [40], 0, 157, some 147, 158⟩,
    ⟨159, none, none, 160, [40], 0, 168, some 158, 169⟩,
    ⟨170, none, none, 171, [49], 0, 179, some 169, 180⟩,
    ⟨181, some 182, some ([144, 146, 154, 156, 165, 167, 176, 178], 182, 187), 200, [116], 0, 208, some 180, 209⟩,
    ⟨210, none, none, 211, [93], 0, 219, some 209, 220⟩,
    ⟨221, none, none, 222, [70], 0, 230, some 220, 231⟩,
    ⟨232, none, none, 233, [112], 0, 241, some 231, 242⟩,
    ⟨243, none, some ([205, 207, 216, 218, 227, 229, 238, 240], 195, 244), 257, [74], 0, 265, some 242, 266⟩,
    ⟨267, none, none, 268, [83], 0, 276, some 266, 277⟩,
    ⟨278, none, none, 279, [109], 0, 287, some 277, 288⟩,
    ⟨289, none, none, 290, [117], 0, 298, some 288, 299⟩,
    ⟨300, none, some ([262, 264, 273, 275, 284, 286, 295, 297], 252, 301), 314, [94], 0, 322, some 299, 323⟩,
    ⟨324, none, none, 325, [98], 0, 333, some 323, 334⟩,
    ⟨335, none, none, 336, [57], 0, 344, some 334, 345⟩,
    ⟨346, none, none, 347, [101], 0, 355, some 345, 356⟩,
    ⟨357, none, some ([319, 321, 330, 332, 341, 343, 352, 354], 309, 358), 371, [104], 0, 379, some 356, 380⟩,
    ⟨381, none, none, 382, [126], 0, 390, some 380, 391⟩,
    ⟨392, none, none, 393, [124], 0, 401, some 391, 402⟩,
    ⟨403, none, none, 404, [108], 0, 412, some 402, 413⟩,
    ⟨414, none, some ([376, 378, 387, 389, 398, 400, 409, 411], 366, 415), 428, [123], 0, 436, some 413, 437⟩,
    ⟨438, none, none, 439, [113], 0, 447, some 437, 448⟩,
    ⟨449, none, none, 450, [121], 0, 458, some 448, 459⟩,
    ⟨460, none, none, 461, [85], 0, 469, some 459, 470⟩,
    ⟨471, none, some ([433, 435, 444, 446, 455, 457, 466, 468], 423, 472), 485, [122], 0, 493, some 470, 494⟩,
    ⟨495, none, none, 496, [99], 0, 504, some 494, 505⟩,
    ⟨506, none, none, 507, [120], 0, 515, some 505, 516⟩,
    ⟨517, none, none, 518, [107], 0, 526, some 516, 527⟩,
    ⟨528, none, some ([490, 492, 501, 503, 512, 514, 523, 525], 480, 529), 542, [114], 0, 550, some 527, 551⟩,
    ⟨552, none, none, 553, [56], 0, 561, some 551, 562⟩,
    ⟨563, none, none, 564, [103], 0, 572, some 562, 573⟩,
    ⟨574, none, none, 575, [96], 0, 583, some 573, 584⟩,
    ⟨585, none, some ([547, 549, 558, 560, 569, 571, 580, 582], 537, 586), 599, [87], 0, 607, some 584, 608⟩,
    ⟨609, none, none, 610, [89], 0, 618, some 608, 619⟩,
    ⟨620, none, none, 621, [88], 0, 629, some 619, 630⟩,
    ⟨631, none, none, 632, [115], 0, 640, some 630, 641⟩,
    ⟨642, none, some ([604, 606, 615, 617, 626, 628, 637, 639], 594, 643), 656, [72], 0, 664, some 641, 665⟩,
    ⟨666, none, none, 667, [64], 0, 675, some 665, 676⟩,
    ⟨677, none, none, 678, [111], 0, 686, some 676, 687⟩,
    ⟨688, none, none, 689, [92], 0, 697, some 687, 698⟩,
    ⟨699, none, some ([661, 663, 672, 674, 683, 685, 694, 696], 651, 700), 713, [97], 0, 721, some 698, 722⟩,
    ⟨723, none, none, 724, [110], 0, 732, some 722, 733⟩,
    ⟨734, none, none, 735, [125], 0, 743, some 733, 744⟩,
    ⟨745, none, none, 746, [73], 0, 754, some 744, 755⟩,
    ⟨756, none, some ([718, 720, 729, 731, 740, 742, 751, 753], 708, 757), 770, [100], 0, 778, some 755, 779⟩,
    ⟨780, none, none, 781, [55], 0, 789, some 779, 790⟩,
    ⟨791, none, none, 792, [118], 0, 800, some 790, 801⟩]

/-- The product section's table. -/
def prodTab (first : ℕ) : List PPos := if first = 1 then prodTab1 else prodTab0

/-- The last running sum. -/
def accL (first : ℕ) : ℕ := if first = 1 then 803 else 801

/-- The offset of the values from the squeeze of `s` to the first local round's loads: `__L0`'s are `__L1`'s plus
`3`, the padding run it sets at that squeeze less the two cells `__L1` copies. -/
def layOff (first : ℕ) : ℕ := 3 - 3 * first

/-- The offset of the values from the first local round's run on: `__L1`'s, which sets the padding run at that
round's permutation, are `__L0`'s plus the two cells it copies. -/
def locOff (first : ℕ) : ℕ := 2 * first

/-- The padding run's first value: the run is set at the first permutation with a missing cell, the squeeze of
`s` at `first = 0` (its queue holds three scalars), the first local round's at `first = 1`. -/
def padV (first : ℕ) : ℕ := if first = 1 then 1061 else 806

/-- The padding run's zero, which every missing rate cell reads. -/
def zeroV (first : ℕ) : ℕ := padV first + 1

/-! ## Head, check, squeeze, Horner -/

/-- The projection plus `ι·κ` against the claim's value. -/
def checkT (a : ℕ) : List Stmt :=
  [.atom (.load (.n (a + 1)) (.n (valf% «keccak_layer» "claim")) 1), .atom (.mul (.n (a + 2)) (.n (valf% «keccak_layer» "iota")) (.n (a + 1))),
    .atom (.add (.n (a + 3)) (.n a) (.n (a + 2))), .atom (.load (.n (a + 4)) (.n (valf% «keccak_layer» "claim")) 0),
    .atom (.assertEq (.n (a + 3)) (.n (a + 4)))]

/-- The capacity values the product leaves: the cells `8..12` of its last permutation's run. -/
def capF (first : ℕ) : List V := if first = 1 then vRun 756 5 else vRun 765 5

/-- The waiting cells the product leaves. -/
def pendF (first : ℕ) : List (V × V) :=
  if first = 1 then [(.n 766, .n 768), (.n 777, .n 779), (.n 788, .n 790), (.n 799, .n 801)]
  else [(.n 775, .n 777), (.n 786, .n 788), (.n 797, .n 799)]

/-- The squeeze of `s`'s challenge: at `first = 1` the full queue's permutation, at `first = 0` the
padding run and the three waiting scalars', its run from `layOff first + 808`; the challenge
(`challengeT`) at `layOff first + 823`. -/
def sqT (first : ℕ) : List Stmt :=
  if first = 1 then
    [permA (pendCellsV (pendF 1) ++ capF 1) (vRun 808 13)] ⧺ challengeT (.n 808) (.n 809) 821
  else
    padRunT (padV 0) ⧺
      [permA (rateIns 3 (pendCellsV (pendF 0)) (zeroV 0) ++ capF 0) (vRun 811 13)] ⧺
        challengeT (.n 811) (.n 812) 824

/-- The point `s = (t^2 + t + x^61)·y⁻¹` (`keccakLayerPoint`) from the challenge `t` at `o + 823`,
at `o + 829`. -/
def pointT (o : ℕ) : List Stmt :=
  [.atom (.mul (.n (o + 824)) (.n (o + 823)) (.n (o + 823))),
    .atom (.add (.n (o + 825)) (.n (o + 824)) (.n (o + 823))),
    .atom (.const (.n (o + 826)) (word 2305843009213693952 0)),
    .atom (.add (.n (o + 827)) (.n (o + 825)) (.n (o + 826))),
    .atom (.const (.n (o + 828)) (word 1 0 1)),
    .atom (.mul (.n (o + 829)) (.n (o + 827)) (.n (o + 828)))]

/-- The product at `s`, Horner from the top coefficient `a 46`, from the value `b`. -/
def hornerT (a : ℕ → ℕ) (s b : ℕ) : List Stmt :=
  ((List.range 46).map fun j ↦
    [.atom (.mul (.n (b + 2 * j)) (.n (if j = 0 then a 46 else b + 2 * j - 1)) (.n s)),
      .atom (.add (.n (b + 2 * j + 1)) (.n (b + 2 * j)) (.n (a (45 - j))))]).flatten

/-! ## The pack rounds and the local rounds -/

/-- The pack rounds' first record (`rounds`, `o + 1005`: the address of `s`'s run, the cursor past
the product, the product at `s`), the eight-round loop on `step_g`, and the remainder loop on
`rem_g` from `rounds·step_g`, `prev_point·step_g⁸`, `point·step_g⁸`. -/
def packSetupT (o first : ℕ) : List Stmt :=
  [.atom (.load (.n (o + 1003)) (.n (valf% «keccak_layer» "claim")) 2),
    .atom (.hint (.allocDyn (.n (o + 1004)) (.n (valf% «keccak_layer» "y_g")))),
    .atom (.hint (.alloc (.n (o + 1005)) 33)),
    addrT (o + 1006) (vRun (o + 808) 13),
    .atom (.load (.n (o + 1006)) (.n (o + 1005)) 0),
    .atom (.const (.n (o + 1007)) (word 140737488355328 0)),
    .atom (.mul (.n (o + 1008)) (.n (valf% «keccak_layer» "cursor@1")) (.n (o + 1007))),
    .atom (.load (.n (o + 1008)) (.n (o + 1005)) 11), .atom (.load (.n (o + 1002)) (.n (o + 1005)) 22),
    .atom (.const (.n (o + 1009)) (word 1 0)),
    .atom (.add (.n (o + 1010)) (.n (o + 1009)) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.const (.n (o + 1011)) (word 1 0)),
    .callIf (.n (o + 1010)) (packLoopName first)
      [.n (o + 1011), .n (valf% «keccak_layer» "step_g"), .n (o + 1005), .n (o + 1003), .n (o + 1004)],
    .atom (.mul (.n (o + 1012)) (.n (o + 1005)) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 1013)) (.n (valf% «keccak_layer» "step_g")) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 1014)) (.n (o + 1013)) (.n (o + 1013))),
    .atom (.mul (.n (o + 1015)) (.n (o + 1014)) (.n (o + 1014))),
    .atom (.mul (.n (o + 1016)) (.n (o + 1003)) (.n (o + 1015))),
    .atom (.mul (.n (o + 1017)) (.n (valf% «keccak_layer» "step_g")) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 1018)) (.n (o + 1017)) (.n (o + 1017))),
    .atom (.mul (.n (o + 1019)) (.n (o + 1018)) (.n (o + 1018))),
    .atom (.mul (.n (o + 1020)) (.n (o + 1004)) (.n (o + 1019))),
    .atom (.const (.n (o + 1021)) (word 1 0)),
    .atom (.add (.n (o + 1022)) (.n (o + 1021)) (.n (valf% «keccak_layer» "rem_g"))),
    .atom (.const (.n (o + 1023)) (word 1 0)),
    .callIf (.n (o + 1022)) (remLoopName first)
      [.n (o + 1023), .n (valf% «keccak_layer» "rem_g"), .n (o + 1012), .n (o + 1016), .n (o + 1020)]]

/-- The last record (`rounds·step_g·rem_g`) read, the local point allocated. -/
def lastT (o : ℕ) : List Stmt :=
  [.atom (.mul (.n (o + 1024)) (.n (o + 1012)) (.n (valf% «keccak_layer» "rem_g")))] ⧺
    (List.range 3).map (fun j ↦ .atom (.load (.n (o + 1025 + j)) (.n (o + 1024)) (11 * j))) ⧺
    [.atom (.hint (.alloc (.n (o + 1028)) 11))]

/-- Before the first local round's permutation: the loads of the state's cells through the last
record's pointer and, at `first = 1`, the padding run. -/
def loc0Pre (first : ℕ) : List Stmt :=
  stLoadT (.n (layOff first + 1025)) (layOff first + 1056) ⧺ if first = 1 then padRunT (padV 1) else []

/-- The eleven local rounds. -/
def layerLocalT (first : ℕ) : List Stmt :=
  localRoundsT (.n (layOff first + 1026)) (.n (layOff first + 1028)) (.n (layOff first + 1027))
    (loc0Pre first) (vRun (layOff first + 1056) 5) (zeroV first) (layOff first + 1029)
    (locOff first + 1064) 11

/-- `t`'s three words, from the cursor `o + 1026`. -/
def tReadsT (o q : ℕ) : List Stmt :=
  fsNextT (.n (o + 1026)) 33 (q + 1598) ⧺ fsNextT (.n (o + 1026)) 34 (q + 1607) ⧺
    fsNextT (.n (o + 1026)) 35 (q + 1616)

/-- The lane weights of the local point (`f_lanes[LANE_OFF + i]`). -/
def laneW (q i : ℕ) : ℕ := eqfVal (q + 1625) 5 25 4 i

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
def weightT (first o q : ℕ) : List Stmt :=
  if first = 1 then
    .atom (.load (.n (q + 1694)) (.n (valf% «keccak_layer» "claim")) 3) ::
      lanesEqT (.n (q + 1694)) (.n (o + 1028)) (laneW q) (q + 1695)
  else
    [.atom (.load (.n (q + 1694)) (.n (valf% «keccak_layer» "claim")) 3),
      .atom (.load (.n (q + 1695)) (.n (valf% «keccak_layer» "claim")) 4)] ⧺
      shiftsT (.n (q + 1695)) (.n (o + 1028)) (q + 1696) ⧺
      (formAll (.n (q + 1694)) (shiftsV (q + 1696)) (laneW q) (shiftsEnd (q + 1696))).1 ⧺
      [.atom (.copy (.n (formAll (.n (q + 1694)) (shiftsV (q + 1696)) (laneW q)
        (shiftsEnd (q + 1696))).2.1)
        (.n (formAll (.n (q + 1694)) (shiftsV (q + 1696)) (laneW q) (shiftsEnd (q + 1696))).2.2))]

/-- The weight's value. -/
def weightVal (first q : ℕ) : ℕ :=
  if first = 1 then (firstWins (.n (q + 1694)) (laneW q) (q + 1695)).2.1
  else (formAll (.n (q + 1694)) (shiftsV (q + 1696)) (laneW q) (shiftsEnd (q + 1696))).2.1

/-- The value after the weight section. -/
def weightEnd (first q : ℕ) : ℕ :=
  if first = 1 then (firstWins (.n (q + 1694)) (laneW q) (q + 1695)).2.1 + 1
  else (formAll (.n (q + 1694)) (shiftsV (q + 1696)) (laneW q) (shiftsEnd (q + 1696))).2.1 + 1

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

/-- The final check, the squeeze of `β` (continuing the last local round's run, its missing cells the
padding run's zero `z`) into the run from `W + 5`, `β` its challenge at `W + 20` (`challengeT`), the
next claim's record, its flips, the return (the address of `β`'s run and the cursor); `W` the first
value, `wv` the weight's, `o` and `q` the offsets. -/
def tailT (o q W wv z : ℕ) : List Stmt :=
  [.atom (.mul (.n W) (.n (o + 910)) (.n (q + 1598))),
    .atom (.add (.n (W + 1)) (.n (o + 910)) (.n (q + 1607))),
    .atom (.mul (.n (W + 2)) (.n (W + 1)) (.n (q + 1616))),
    .atom (.add (.n (W + 3)) (.n W) (.n (W + 2))),
    .atom (.mul (.n (W + 4)) (.n wv) (.n (W + 3))),
    .atom (.assertEq (.n (W + 4)) (.n (q + 1597)))] ⧺
  [permA (rate3 (q + 1598) z ++ vRun (q + 1582) 5) (vRun (W + 5) 13)] ⧺
  challengeT (.n (W + 5)) (.n (W + 6)) (W + 18) ⧺
  [.atom (.mul (.n (W + 21)) (.n (W + 20)) (.n (q + 1616))),
    .atom (.add (.n (W + 22)) (.n (q + 1607)) (.n (W + 21))),
    .atom (.mul (.n (W + 23)) (.n (W + 20)) (.n (W + 22))),
    .atom (.add (.n (W + 24)) (.n (q + 1598)) (.n (W + 23))),
    .atom (.load (.n (W + 24)) (.n (valf% «keccak_layer» "out")) 0),
    .atom (.load (.n (o + 1004)) (.n (valf% «keccak_layer» "out")) 2),
    .atom (.load (.n (o + 1028)) (.n (valf% «keccak_layer» "out")) 4),
    .atom (.hint (.alloc (.n (W + 25)) 25))] ⧺
  lanesOutT (W + 20) (laneW q) (W + 25) (W + 26) ⧺
  [.atom (.load (.n (W + 25)) (.n (valf% «keccak_layer» "out")) 3)] ⧺
  eqfT (.n (o + 1028)) 0 5 32 (sliceB (W + 13)) ⧺
  [.atom (.load (.n (topV (W + 13))) (.n (o + 1028)) 5),
    .atom (.const (.n (topV (W + 13) + 1)) (word 1 0)),
    .atom (.add (.n (topV (W + 13) + 2)) (.n (topV (W + 13) + 1)) (.n (topV (W + 13)))),
    .atom (.hint (.alloc (.n (topV (W + 13) + 3)) 7))] ⧺
  lflipsT (W + 13) ⧺
  [.atom (.load (.n (topV (W + 13) + 3)) (.n (valf% «keccak_layer» "out")) 5),
    addrT (topV (W + 13) + 305) (vRun (W + 5) 13),
    .atom (.copy (.n (topV (W + 13) + 306)) (.n (topV (W + 13) + 305))),
    .atom (.const (.n (topV (W + 13) + 307)) (word 68719476736 0)),
    .atom (.mul (.n (topV (W + 13) + 308)) (.n (o + 1026)) (.n (topV (W + 13) + 307))),
    .atom (.copy (.n (topV (W + 13) + 309)) (.n (topV (W + 13) + 308))),
    .ret [.n (topV (W + 13) + 306), .n (topV (W + 13) + 309)]]

/-! ## The template -/

/-- **`keccak_layer__L{first}`'s body.** -/
def layerT (first : ℕ) : List Stmt :=
  headT first ⧺
    prodT (.n (valf% «keccak_layer» "sp@1")) (.n (valf% «keccak_layer» "cursor@1")) (muB first)
      (prodTab first) ⧺
    checkT (accL first) ⧺ sqT first ⧺ pointT (layOff first) ⧺ rmfeBlockT (layOff first + 347) ⧺
    hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + 829) (layOff first + 911) ⧺
    packSetupT (layOff first) first ⧺ lastT (layOff first) ⧺ layerLocalT first ⧺
    tReadsT (layOff first) (locOff first) ⧺ eqfT (.n (layOff first + 1028)) 6 5 25 (locOff first + 1625) ⧺
    weightT first (layOff first) (locOff first) ⧺
    tailT (layOff first) (locOff first) (weightEnd first (locOff first)) (weightVal first (locOff first))
      (zeroV first)

end
end LeanVM.Guest.B1.VerifySub
