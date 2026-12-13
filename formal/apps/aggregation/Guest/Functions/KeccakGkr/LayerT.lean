/-
  Guest.Functions.KeccakGkr.LayerT

  `keccak_layer`'s two specializations as one template (`layerT first`), section by section.
-/

module

public import Guest.Functions.KeccakGkr.Prod
public import Guest.Functions.KeccakGkr.LayerRmfe
public import Guest.Functions.KeccakGkr.EqFrame
public import Guest.Functions.KeccakGkr.Algebra
import Guest.ValRef
import Guest.Data.ValNames.keccak_layer__L
import Guest.StmtsAppend
public import Guest.Functions.KeccakGkr.LocalRounds
public import Guest.Functions.KeccakGkr.PackLoop
public import Guest.Functions.Bits.GrindT
import Guest.Value.Bits

/-!
# `keccak_layer` as a template

The specializations `keccak_layer__L{first}` compile to one statement list up to
the head (`first = 1` copies the waiting word's two cells), the product's table (`prodTab first`,
whose first permutation follows the five loads of the state's cells through `fs0`), the grind
before `s` (`sqT first`: at `first = 1` a full queue's permutation, then the padding run and the
nonce's; at `first = 0` the nonce the fourth scalar waiting), the first local round (the padding
run at `first = 0`, its zeros `zeroV first`) and the first layer's weight section. From the
nonce's permutation to the first local round's loads, `__L1`'s values are `__L0`'s plus
`layOff first = 20 * first`; from the first local round's permutation on, plus
`layOffB first = 15 * first`. Sections:

* `headT`: (first) the waiting word's cells copied, the claim's sixteen
  instance weights read (`KC_MU`), and the readers, a straight line of sums over them
  (`KECCAK_PROJ_A`, `KECCAK_PROJ_B`);
* `prodT` (`Prod`): the product's 47 coefficients read and absorbed, and their projection, each
  coefficient times its reader (`KECCAK_PROJ_OUT`);
* `checkT`: the projection plus `ι·κ` against the claim's value;
* `sqT`: the grind of `3` bits and the squeeze of `s`; `rmfeBlockT` (`LayerRmfe`): the instance weights at `s`;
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

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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
def muB (first : ℕ) : ℕ := 12 + 2 * first

/-- The waiting cells copied (first), the instance weights read, the readers. -/
def headT (first : ℕ) : List Stmt :=
  (List.range (2 * first)).map (fun i ↦ .atom (.copy (.n (12 + i)) (.n (1 + i)))) ⧺
    (List.range 16).map (fun i ↦ .atom (.load (.n (muB first + i)) (.n (valf% «keccak_layer» "claim")) (6 + i))) ⧺
    (List.range 111).map fun t ↦ .atom (.add (.n (muB first + 16 + t))
      (.n (muB first + projA.getD t 0)) (.n (muB first + projB.getD t 0)))

/-- Coefficient `k`'s reader, as `Prod`'s index list. -/
def projR (k : ℕ) : List ℕ := [projOut.getD k 0]

/-! ## The product's tables -/

/-- The product section's table, first = 1. -/
def prodTab1 : List PPos := [
    ⟨141, none, none, 142, [119], 0, 144, none, 144⟩,
    ⟨145, none, none, 146, [40], 0, 148, some 144, 149⟩,
    ⟨150, none, none, 151, [40], 0, 153, some 149, 154⟩,
    ⟨155, some 156, some ([12, 13, 142, 143, 146, 147, 151, 152], 156, 166), 179, [49], 0, 181, some 154, 182⟩,
    ⟨183, none, none, 184, [116], 0, 186, some 182, 187⟩,
    ⟨188, none, none, 189, [93], 0, 191, some 187, 192⟩,
    ⟨193, none, none, 194, [70], 0, 196, some 192, 197⟩,
    ⟨198, none, some ([179, 180, 184, 185, 189, 190, 194, 195], 174, 199), 212, [112], 0, 214, some 197, 215⟩,
    ⟨216, none, none, 217, [74], 0, 219, some 215, 220⟩,
    ⟨221, none, none, 222, [83], 0, 224, some 220, 225⟩,
    ⟨226, none, none, 227, [109], 0, 229, some 225, 230⟩,
    ⟨231, none, some ([212, 213, 217, 218, 222, 223, 227, 228], 207, 232), 245, [117], 0, 247, some 230, 248⟩,
    ⟨249, none, none, 250, [94], 0, 252, some 248, 253⟩,
    ⟨254, none, none, 255, [98], 0, 257, some 253, 258⟩,
    ⟨259, none, none, 260, [57], 0, 262, some 258, 263⟩,
    ⟨264, none, some ([245, 246, 250, 251, 255, 256, 260, 261], 240, 265), 278, [101], 0, 280, some 263, 281⟩,
    ⟨282, none, none, 283, [104], 0, 285, some 281, 286⟩,
    ⟨287, none, none, 288, [126], 0, 290, some 286, 291⟩,
    ⟨292, none, none, 293, [124], 0, 295, some 291, 296⟩,
    ⟨297, none, some ([278, 279, 283, 284, 288, 289, 293, 294], 273, 298), 311, [108], 0, 313, some 296, 314⟩,
    ⟨315, none, none, 316, [123], 0, 318, some 314, 319⟩,
    ⟨320, none, none, 321, [113], 0, 323, some 319, 324⟩,
    ⟨325, none, none, 326, [121], 0, 328, some 324, 329⟩,
    ⟨330, none, some ([311, 312, 316, 317, 321, 322, 326, 327], 306, 331), 344, [85], 0, 346, some 329, 347⟩,
    ⟨348, none, none, 349, [122], 0, 351, some 347, 352⟩,
    ⟨353, none, none, 354, [99], 0, 356, some 352, 357⟩,
    ⟨358, none, none, 359, [120], 0, 361, some 357, 362⟩,
    ⟨363, none, some ([344, 345, 349, 350, 354, 355, 359, 360], 339, 364), 377, [107], 0, 379, some 362, 380⟩,
    ⟨381, none, none, 382, [114], 0, 384, some 380, 385⟩,
    ⟨386, none, none, 387, [56], 0, 389, some 385, 390⟩,
    ⟨391, none, none, 392, [103], 0, 394, some 390, 395⟩,
    ⟨396, none, some ([377, 378, 382, 383, 387, 388, 392, 393], 372, 397), 410, [96], 0, 412, some 395, 413⟩,
    ⟨414, none, none, 415, [87], 0, 417, some 413, 418⟩,
    ⟨419, none, none, 420, [89], 0, 422, some 418, 423⟩,
    ⟨424, none, none, 425, [88], 0, 427, some 423, 428⟩,
    ⟨429, none, some ([410, 411, 415, 416, 420, 421, 425, 426], 405, 430), 443, [115], 0, 445, some 428, 446⟩,
    ⟨447, none, none, 448, [72], 0, 450, some 446, 451⟩,
    ⟨452, none, none, 453, [64], 0, 455, some 451, 456⟩,
    ⟨457, none, none, 458, [111], 0, 460, some 456, 461⟩,
    ⟨462, none, some ([443, 444, 448, 449, 453, 454, 458, 459], 438, 463), 476, [92], 0, 478, some 461, 479⟩,
    ⟨480, none, none, 481, [97], 0, 483, some 479, 484⟩,
    ⟨485, none, none, 486, [110], 0, 488, some 484, 489⟩,
    ⟨490, none, none, 491, [125], 0, 493, some 489, 494⟩,
    ⟨495, none, some ([476, 477, 481, 482, 486, 487, 491, 492], 471, 496), 509, [73], 0, 511, some 494, 512⟩,
    ⟨513, none, none, 514, [100], 0, 516, some 512, 517⟩,
    ⟨518, none, none, 519, [55], 0, 521, some 517, 522⟩,
    ⟨523, none, none, 524, [118], 0, 526, some 522, 527⟩]

/-- The product section's table, first = 0. -/
def prodTab0 : List PPos := [
    ⟨139, none, none, 140, [119], 0, 142, none, 142⟩,
    ⟨143, none, none, 144, [40], 0, 146, some 142, 147⟩,
    ⟨148, none, none, 149, [40], 0, 151, some 147, 152⟩,
    ⟨153, none, none, 154, [49], 0, 156, some 152, 157⟩,
    ⟨158, some 159, some ([140, 141, 144, 145, 149, 150, 154, 155], 159, 169), 182, [116], 0, 184, some 157, 185⟩,
    ⟨186, none, none, 187, [93], 0, 189, some 185, 190⟩,
    ⟨191, none, none, 192, [70], 0, 194, some 190, 195⟩,
    ⟨196, none, none, 197, [112], 0, 199, some 195, 200⟩,
    ⟨201, none, some ([182, 183, 187, 188, 192, 193, 197, 198], 177, 202), 215, [74], 0, 217, some 200, 218⟩,
    ⟨219, none, none, 220, [83], 0, 222, some 218, 223⟩,
    ⟨224, none, none, 225, [109], 0, 227, some 223, 228⟩,
    ⟨229, none, none, 230, [117], 0, 232, some 228, 233⟩,
    ⟨234, none, some ([215, 216, 220, 221, 225, 226, 230, 231], 210, 235), 248, [94], 0, 250, some 233, 251⟩,
    ⟨252, none, none, 253, [98], 0, 255, some 251, 256⟩,
    ⟨257, none, none, 258, [57], 0, 260, some 256, 261⟩,
    ⟨262, none, none, 263, [101], 0, 265, some 261, 266⟩,
    ⟨267, none, some ([248, 249, 253, 254, 258, 259, 263, 264], 243, 268), 281, [104], 0, 283, some 266, 284⟩,
    ⟨285, none, none, 286, [126], 0, 288, some 284, 289⟩,
    ⟨290, none, none, 291, [124], 0, 293, some 289, 294⟩,
    ⟨295, none, none, 296, [108], 0, 298, some 294, 299⟩,
    ⟨300, none, some ([281, 282, 286, 287, 291, 292, 296, 297], 276, 301), 314, [123], 0, 316, some 299, 317⟩,
    ⟨318, none, none, 319, [113], 0, 321, some 317, 322⟩,
    ⟨323, none, none, 324, [121], 0, 326, some 322, 327⟩,
    ⟨328, none, none, 329, [85], 0, 331, some 327, 332⟩,
    ⟨333, none, some ([314, 315, 319, 320, 324, 325, 329, 330], 309, 334), 347, [122], 0, 349, some 332, 350⟩,
    ⟨351, none, none, 352, [99], 0, 354, some 350, 355⟩,
    ⟨356, none, none, 357, [120], 0, 359, some 355, 360⟩,
    ⟨361, none, none, 362, [107], 0, 364, some 360, 365⟩,
    ⟨366, none, some ([347, 348, 352, 353, 357, 358, 362, 363], 342, 367), 380, [114], 0, 382, some 365, 383⟩,
    ⟨384, none, none, 385, [56], 0, 387, some 383, 388⟩,
    ⟨389, none, none, 390, [103], 0, 392, some 388, 393⟩,
    ⟨394, none, none, 395, [96], 0, 397, some 393, 398⟩,
    ⟨399, none, some ([380, 381, 385, 386, 390, 391, 395, 396], 375, 400), 413, [87], 0, 415, some 398, 416⟩,
    ⟨417, none, none, 418, [89], 0, 420, some 416, 421⟩,
    ⟨422, none, none, 423, [88], 0, 425, some 421, 426⟩,
    ⟨427, none, none, 428, [115], 0, 430, some 426, 431⟩,
    ⟨432, none, some ([413, 414, 418, 419, 423, 424, 428, 429], 408, 433), 446, [72], 0, 448, some 431, 449⟩,
    ⟨450, none, none, 451, [64], 0, 453, some 449, 454⟩,
    ⟨455, none, none, 456, [111], 0, 458, some 454, 459⟩,
    ⟨460, none, none, 461, [92], 0, 463, some 459, 464⟩,
    ⟨465, none, some ([446, 447, 451, 452, 456, 457, 461, 462], 441, 466), 479, [97], 0, 481, some 464, 482⟩,
    ⟨483, none, none, 484, [110], 0, 486, some 482, 487⟩,
    ⟨488, none, none, 489, [125], 0, 491, some 487, 492⟩,
    ⟨493, none, none, 494, [73], 0, 496, some 492, 497⟩,
    ⟨498, none, some ([479, 480, 484, 485, 489, 490, 494, 495], 474, 499), 512, [100], 0, 514, some 497, 515⟩,
    ⟨516, none, none, 517, [55], 0, 519, some 515, 520⟩,
    ⟨521, none, none, 522, [118], 0, 524, some 520, 525⟩]

/-- The product section's table. -/
def prodTab (first : ℕ) : List PPos := if first = 1 then prodTab1 else prodTab0

/-- The last running sum. -/
def accL (first : ℕ) : ℕ := if first = 1 then 527 else 525

/-- The offset of the values from the nonce's permutation on: `__L1`'s are `__L0`'s plus `15`. -/
def layOff (first : ℕ) : ℕ := 15 * first

/-- The padding run's first zero (`fs_perm`'s value slots), the run set at the product's first
permutation. -/
def zeroV (first : ℕ) : ℕ := if first = 1 then 162 else 165

/-! ## Head, check, squeeze, Horner -/

/-- The projection plus `ι·κ` against the claim's value. -/
def checkT (a : ℕ) : List Stmt :=
  [.atom (.load (.n (a + 1)) (.n (valf% «keccak_layer» "claim")) 1), .atom (.mul (.n (a + 2)) (.n (valf% «keccak_layer» "iota")) (.n (a + 1))),
    .atom (.add (.n (a + 3)) (.n a) (.n (a + 2))), .atom (.load (.n (a + 4)) (.n (valf% «keccak_layer» "claim")) 0),
    .atom (.assertEq (.n (a + 3)) (.n (a + 4)))]

/-- The capacity values the product leaves: the cells `8..12` of its last permutation's run. -/
def capF (first : ℕ) : List V := if first = 1 then vRun 504 5 else vRun 507 5

/-- The waiting cells the product leaves. -/
def pendF (first : ℕ) : List (V × V) :=
  if first = 1 then [(.n 509, .n 510), (.n 514, .n 515), (.n 519, .n 520), (.n 524, .n 525)]
  else [(.n 512, .n 513), (.n 517, .n 518), (.n 522, .n 523)]

/-- The value the grind's nonce is read into. -/
def nonceV (first : ℕ) : ℕ := if first = 1 then 545 else 530

/-- The grind before `s` and its squeeze: at `first = 1` the full queue's permutation, the nonce
read at the cursor's word `47` (`fs_absorb_nonce`), its permutation (its run from
`layOff first + 533`), `grind_check` of `3` bits inlined on its cell `1` (`gcInlineT`, its own
values from `layOff first + 546`), and `s` its cell `0`, `layOff first + 533`; every value slot at
the padding run's zeros `zeroV first`. -/
def sqT (first : ℕ) : List Stmt :=
  if first = 1 then
    [permA (pendCellsV (pendF 1) ++ capF 1) (vRun 532 13) 162] ⧺
      fsNonceT (.n (valf% «keccak_layer» "cursor@1")) 47 545 ⧺
      [permA (rateIns 1 [.n 546, .n 547] 162 ++ vRun 540 5) (vRun 548 13) 162] ⧺
        gcInlineT 3 561 (.n 549) (.n (valf% «keccak_layer» "tabs"))
  else
    fsNonceT (.n (valf% «keccak_layer» "cursor@1")) 47 530 ⧺
      [permA (pendCellsV (pendF 0 ++ [(.n 531, .n 532)]) ++ capF 0) (vRun 533 13) 165] ⧺
        gcInlineT 3 546 (.n 534) (.n (valf% «keccak_layer» "tabs"))

/-- The product at `s`, Horner from the top coefficient `a 46`, from the value `b`. -/
def hornerT (a : ℕ → ℕ) (s b : ℕ) : List Stmt :=
  ((List.range 46).map fun j ↦
    [.atom (.mul (.n (b + 2 * j)) (.n (if j = 0 then a 46 else b + 2 * j - 1)) (.n s)),
      .atom (.add (.n (b + 2 * j + 1)) (.n (b + 2 * j)) (.n (a (45 - j))))]).flatten

/-! ## The pack rounds and the local rounds -/

/-- The pack rounds' first record (`rounds`, `o + 785`: the address of `s`'s run, the cursor past
the product and the nonce, the product at `s`), the eight-round loop on `step_g`, and the remainder
loop on `rem_g` from `rounds·step_g`, `prev_point·step_g⁸`, `point·step_g⁸`. -/
def packSetupT (o first : ℕ) : List Stmt :=
  [.atom (.load (.n (o + 783)) (.n (valf% «keccak_layer» "claim")) 2),
    .atom (.hint (.allocDyn (.n (o + 784)) (.n (valf% «keccak_layer» "y_g")))),
    .atom (.hint (.alloc (.n (o + 785)) 33)),
    addrT (o + 786) (vRun (o + 533) 13),
    .atom (.load (.n (o + 786)) (.n (o + 785)) 0),
    .atom (.const (.n (o + 787)) (word 281474976710656 0)),
    .atom (.mul (.n (o + 788)) (.n (valf% «keccak_layer» "cursor@1")) (.n (o + 787))),
    .atom (.load (.n (o + 788)) (.n (o + 785)) 11), .atom (.load (.n (o + 782)) (.n (o + 785)) 22),
    .atom (.const (.n (o + 789)) (word 1 0)),
    .atom (.add (.n (o + 790)) (.n (o + 789)) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.const (.n (o + 791)) (word 1 0)),
    .callIf (.n (o + 790)) (packLoopName first)
      [.n (o + 791), .n (valf% «keccak_layer» "step_g"), .n (o + 785), .n (o + 783), .n (o + 784),
        .n (valf% «keccak_layer» "tabs")],
    .atom (.mul (.n (o + 792)) (.n (o + 785)) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 793)) (.n (valf% «keccak_layer» "step_g")) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 794)) (.n (o + 793)) (.n (o + 793))),
    .atom (.mul (.n (o + 795)) (.n (o + 794)) (.n (o + 794))),
    .atom (.mul (.n (o + 796)) (.n (o + 783)) (.n (o + 795))),
    .atom (.mul (.n (o + 797)) (.n (valf% «keccak_layer» "step_g")) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 798)) (.n (o + 797)) (.n (o + 797))),
    .atom (.mul (.n (o + 799)) (.n (o + 798)) (.n (o + 798))),
    .atom (.mul (.n (o + 800)) (.n (o + 784)) (.n (o + 799))),
    .atom (.const (.n (o + 801)) (word 1 0)),
    .atom (.add (.n (o + 802)) (.n (o + 801)) (.n (valf% «keccak_layer» "rem_g"))),
    .atom (.const (.n (o + 803)) (word 1 0)),
    .callIf (.n (o + 802)) (remLoopName first)
      [.n (o + 803), .n (valf% «keccak_layer» "rem_g"), .n (o + 792), .n (o + 796),
        .n (valf% «keccak_layer» "tabs"), .n (o + 800)]]

/-- The last record (`rounds·step_g·rem_g`) read, the local point allocated. -/
def lastT (o : ℕ) : List Stmt :=
  [.atom (.mul (.n (o + 804)) (.n (o + 792)) (.n (valf% «keccak_layer» "rem_g")))] ⧺
    (List.range 3).map (fun j ↦ .atom (.load (.n (o + 805 + j)) (.n (o + 804)) (11 * j))) ⧺
    [.atom (.hint (.alloc (.n (o + 808)) 11))]

/-- The first local round's loads of the state's cells through the last record's pointer. -/
def loc0Pre (first : ℕ) : List Stmt := stLoadT (.n (layOff first + 805)) (layOff first + 818)

/-- The eleven local rounds. -/
def layerLocalT (first : ℕ) : List Stmt :=
  localRoundsT (.n (layOff first + 806)) (.n (layOff first + 808)) (.n (layOff first + 807))
    (loc0Pre first) (vRun (layOff first + 818) 5) (zeroV first) (layOff first + 809)
    (layOff first + 827) 11

/-- `t`'s three words, from the cursor `o + 806`. -/
def tReadsT (o : ℕ) : List Stmt :=
  fsNextT (.n (o + 806)) 33 (o + 1188) ⧺ fsNextT (.n (o + 806)) 34 (o + 1191) ⧺
    fsNextT (.n (o + 806)) 35 (o + 1194)

/-- The lane weights of the local point (`f_lanes[LANE_OFF + i]`). -/
def laneW (o i : ℕ) : ℕ := eqfVal (o + 1197) 5 25 4 i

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
  let sv := if owScaleW k = (1, 0) then b else b + 2
  ((if owScaleW k = (1, 0) then [.atom (.load (.n b) lp (owWord k))] else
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
    .atom (.load (.n (o + 1266)) (.n (valf% «keccak_layer» "claim")) 3) ::
      lanesEqT (.n (o + 1266)) (.n (o + 808)) (laneW o) (o + 1267)
  else
    [.atom (.load (.n (o + 1266)) (.n (valf% «keccak_layer» "claim")) 3),
      .atom (.load (.n (o + 1267)) (.n (valf% «keccak_layer» "claim")) 4)] ⧺
      shiftsT (.n (o + 1267)) (.n (o + 808)) (o + 1268) ⧺
      (formAll (.n (o + 1266)) (shiftsV (o + 1268)) (laneW o) (shiftsEnd (o + 1268))).1 ⧺
      [.atom (.copy (.n (formAll (.n (o + 1266)) (shiftsV (o + 1268)) (laneW o)
        (shiftsEnd (o + 1268))).2.1)
        (.n (formAll (.n (o + 1266)) (shiftsV (o + 1268)) (laneW o) (shiftsEnd (o + 1268))).2.2))]

/-- The weight's value. -/
def weightVal (first o : ℕ) : ℕ :=
  if first = 1 then (firstWins (.n (o + 1266)) (laneW o) (o + 1267)).2.1
  else (formAll (.n (o + 1266)) (shiftsV (o + 1268)) (laneW o) (shiftsEnd (o + 1268))).2.1

/-- The value after the weight section. -/
def weightEnd (first o : ℕ) : ℕ :=
  if first = 1 then (firstWins (.n (o + 1266)) (laneW o) (o + 1267)).2.1 + 1
  else (formAll (.n (o + 1266)) (shiftsV (o + 1268)) (laneW o) (shiftsEnd (o + 1268))).2.1 + 1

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
`W + 5`, the value slots at `z`, `z + 1`) into the run from `W + 9`, the next claim's record, its
flips, the return (the address of `β`'s run and the cursor); `W` the first value, `wv` the
weight's, `o` the offset. -/
def tailT (o W wv z : ℕ) : List Stmt :=
  [.atom (.mul (.n W) (.n (o + 690)) (.n (o + 1188))),
    .atom (.add (.n (W + 1)) (.n (o + 690)) (.n (o + 1191))),
    .atom (.mul (.n (W + 2)) (.n (W + 1)) (.n (o + 1194))),
    .atom (.add (.n (W + 3)) (.n W) (.n (W + 2))),
    .atom (.mul (.n (W + 4)) (.n wv) (.n (W + 3))),
    .atom (.assertEq (.n (W + 4)) (.n (o + 1187)))] ⧺
  tail3T (.n (o + 1195)) (.n (o + 1196)) (W + 5) ⧺
  [permA (rate3 (o + 1188) (W + 5) ++ vRun (o + 1175) 5) (vRun (W + 9) 13) z,
    .atom (.mul (.n (W + 22)) (.n (W + 9)) (.n (o + 1194))),
    .atom (.add (.n (W + 23)) (.n (o + 1191)) (.n (W + 22))),
    .atom (.mul (.n (W + 24)) (.n (W + 9)) (.n (W + 23))),
    .atom (.add (.n (W + 25)) (.n (o + 1188)) (.n (W + 24))),
    .atom (.load (.n (W + 25)) (.n (valf% «keccak_layer» "out")) 0),
    .atom (.load (.n (o + 784)) (.n (valf% «keccak_layer» "out")) 2),
    .atom (.load (.n (o + 808)) (.n (valf% «keccak_layer» "out")) 4),
    .atom (.hint (.alloc (.n (W + 26)) 25))] ⧺
  lanesOutT (W + 9) (laneW o) (W + 26) (W + 27) ⧺
  [.atom (.load (.n (W + 26)) (.n (valf% «keccak_layer» "out")) 3)] ⧺
  eqfT (.n (o + 808)) 0 5 32 (sliceB (W + 14)) ⧺
  [.atom (.load (.n (topV (W + 14))) (.n (o + 808)) 5),
    .atom (.const (.n (topV (W + 14) + 1)) (word 1 0)),
    .atom (.add (.n (topV (W + 14) + 2)) (.n (topV (W + 14) + 1)) (.n (topV (W + 14)))),
    .atom (.hint (.alloc (.n (topV (W + 14) + 3)) 7))] ⧺
  lflipsT (W + 14) ⧺
  [.atom (.load (.n (topV (W + 14) + 3)) (.n (valf% «keccak_layer» "out")) 5),
    addrT (topV (W + 14) + 305) (vRun (W + 9) 13),
    .atom (.copy (.n (topV (W + 14) + 306)) (.n (topV (W + 14) + 305))),
    .atom (.const (.n (topV (W + 14) + 307)) (word 68719476736 0)),
    .atom (.mul (.n (topV (W + 14) + 308)) (.n (o + 806)) (.n (topV (W + 14) + 307))),
    .atom (.copy (.n (topV (W + 14) + 309)) (.n (topV (W + 14) + 308))),
    .ret [.n (topV (W + 14) + 306), .n (topV (W + 14) + 309)]]

/-! ## The template -/

/-- **`keccak_layer__L{first}`'s body.** -/
def layerT (first : ℕ) : List Stmt :=
  headT first ⧺
    prodT (.n (valf% «keccak_layer» "sp@1")) (.n (valf% «keccak_layer» "cursor@1")) (muB first)
      (zeroV first) (prodTab first) ⧺
    checkT (accL first) ⧺ sqT first ⧺ rmfeBlockT (layOff first + 127) ⧺
    hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + 533) (layOff first + 691) ⧺
    packSetupT (layOff first) first ⧺ lastT (layOff first) ⧺ layerLocalT first ⧺
    tReadsT (layOff first) ⧺ eqfT (.n (layOff first + 808)) 6 5 25 (layOff first + 1197) ⧺
    weightT first (layOff first) ⧺
    tailT (layOff first) (weightEnd first (layOff first)) (weightVal first (layOff first))
      (zeroV first)

end
end LeanVM.Guest.Functions.VerifySub
