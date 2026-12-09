/-
  LeanVM.Guest.B1.KeccakGkr.LayerT

  `keccak_layer`'s two specializations as one template (`layerT first`), section by section.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Prod
public import LeanVM.Guest.B1.KeccakGkr.LayerRmfe
public import LeanVM.Guest.B1.KeccakGkr.EqFrame
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.LocalRounds
public import LeanVM.Guest.B1.KeccakGkr.PackLoop
public import LeanVM.Guest.B1.Bits.GrindT
import LeanVM.Guest.Value.Bits

/-!
# `keccak_layer` as a template

The specializations `keccak_layer__L{first}` compile to one statement list up to
the head (`first = 1` copies the waiting word's two cells), the product's table (`prodTab first`),
the grind before `s` (`sqT first`: at `first = 1` a full queue's permutation, then the nonce's
with the padding run; at `first = 0` the nonce the fourth scalar waiting), and the first layer's
weight section; from the nonce's permutation on, `__L1`'s values are `__L0`'s plus
`layOff first = 20 * first` (the templates' `o`). Sections:

* `headT`: the carried capacity (and, first, the waiting word's cells) copied, the claim's sixteen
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
* `weightT`: the claim's weights at the local point (first: `firstWeightT`; later: `shiftsT` and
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
def muB (_first : ℕ) : ℕ := 19

/-- The capacity copied, the instance weights read, the readers. -/
def headT (first : ℕ) : List Stmt :=
  (List.range 5).map (fun i ↦ .atom (.copy (.n (14 + i)) (.n i))) ⧺
    (List.range 16).map (fun i ↦ .atom (.load (.n (muB first + i)) (.n (valf% «keccak_layer» "claim")) (6 + i))) ⧺
    (List.range 111).map fun t ↦ .atom (.add (.n (muB first + 16 + t))
      (.n (muB first + projA.getD t 0)) (.n (muB first + projB.getD t 0)))

/-- Coefficient `k`'s reader, as `Prod`'s index list. -/
def projR (k : ℕ) : List ℕ := [projOut.getD k 0]

/-! ## The product's tables -/

/-- The product section's table. -/
def prodTab0 : List PPos := [
    ⟨146, none, 147, [119], 0, 149, none, 149⟩,
    ⟨150, none, 151, [40], 0, 153, some 149, 154⟩,
    ⟨155, none, 156, [40], 0, 158, some 154, 159⟩,
    ⟨160, none, 161, [49], 0, 163, some 159, 164⟩,
    ⟨165, some ([147, 148, 151, 152, 156, 157, 161, 162, 14, 15, 16, 17, 18], 166), 179, [116], 0, 181, some 164, 182⟩,
    ⟨183, none, 184, [93], 0, 186, some 182, 187⟩,
    ⟨188, none, 189, [70], 0, 191, some 187, 192⟩,
    ⟨193, none, 194, [112], 0, 196, some 192, 197⟩,
    ⟨198, some ([179, 180, 184, 185, 189, 190, 194, 195, 174, 175, 176, 177, 178], 199), 212, [74], 0, 214, some 197, 215⟩,
    ⟨216, none, 217, [83], 0, 219, some 215, 220⟩,
    ⟨221, none, 222, [109], 0, 224, some 220, 225⟩,
    ⟨226, none, 227, [117], 0, 229, some 225, 230⟩,
    ⟨231, some ([212, 213, 217, 218, 222, 223, 227, 228, 207, 208, 209, 210, 211], 232), 245, [94], 0, 247, some 230, 248⟩,
    ⟨249, none, 250, [98], 0, 252, some 248, 253⟩,
    ⟨254, none, 255, [57], 0, 257, some 253, 258⟩,
    ⟨259, none, 260, [101], 0, 262, some 258, 263⟩,
    ⟨264, some ([245, 246, 250, 251, 255, 256, 260, 261, 240, 241, 242, 243, 244], 265), 278, [104], 0, 280, some 263, 281⟩,
    ⟨282, none, 283, [126], 0, 285, some 281, 286⟩,
    ⟨287, none, 288, [124], 0, 290, some 286, 291⟩,
    ⟨292, none, 293, [108], 0, 295, some 291, 296⟩,
    ⟨297, some ([278, 279, 283, 284, 288, 289, 293, 294, 273, 274, 275, 276, 277], 298), 311, [123], 0, 313, some 296, 314⟩,
    ⟨315, none, 316, [113], 0, 318, some 314, 319⟩,
    ⟨320, none, 321, [121], 0, 323, some 319, 324⟩,
    ⟨325, none, 326, [85], 0, 328, some 324, 329⟩,
    ⟨330, some ([311, 312, 316, 317, 321, 322, 326, 327, 306, 307, 308, 309, 310], 331), 344, [122], 0, 346, some 329, 347⟩,
    ⟨348, none, 349, [99], 0, 351, some 347, 352⟩,
    ⟨353, none, 354, [120], 0, 356, some 352, 357⟩,
    ⟨358, none, 359, [107], 0, 361, some 357, 362⟩,
    ⟨363, some ([344, 345, 349, 350, 354, 355, 359, 360, 339, 340, 341, 342, 343], 364), 377, [114], 0, 379, some 362, 380⟩,
    ⟨381, none, 382, [56], 0, 384, some 380, 385⟩,
    ⟨386, none, 387, [103], 0, 389, some 385, 390⟩,
    ⟨391, none, 392, [96], 0, 394, some 390, 395⟩,
    ⟨396, some ([377, 378, 382, 383, 387, 388, 392, 393, 372, 373, 374, 375, 376], 397), 410, [87], 0, 412, some 395, 413⟩,
    ⟨414, none, 415, [89], 0, 417, some 413, 418⟩,
    ⟨419, none, 420, [88], 0, 422, some 418, 423⟩,
    ⟨424, none, 425, [115], 0, 427, some 423, 428⟩,
    ⟨429, some ([410, 411, 415, 416, 420, 421, 425, 426, 405, 406, 407, 408, 409], 430), 443, [72], 0, 445, some 428, 446⟩,
    ⟨447, none, 448, [64], 0, 450, some 446, 451⟩,
    ⟨452, none, 453, [111], 0, 455, some 451, 456⟩,
    ⟨457, none, 458, [92], 0, 460, some 456, 461⟩,
    ⟨462, some ([443, 444, 448, 449, 453, 454, 458, 459, 438, 439, 440, 441, 442], 463), 476, [97], 0, 478, some 461, 479⟩,
    ⟨480, none, 481, [110], 0, 483, some 479, 484⟩,
    ⟨485, none, 486, [125], 0, 488, some 484, 489⟩,
    ⟨490, none, 491, [73], 0, 493, some 489, 494⟩,
    ⟨495, some ([476, 477, 481, 482, 486, 487, 491, 492, 471, 472, 473, 474, 475], 496), 509, [100], 0, 511, some 494, 512⟩,
    ⟨513, none, 514, [55], 0, 516, some 512, 517⟩,
    ⟨518, none, 519, [118], 0, 521, some 517, 522⟩]

/-- The product section's table. -/
def prodTab (_first : ℕ) : List PPos := prodTab0

/-- The last running sum. -/
def accL (_first : ℕ) : ℕ := 522

/-- The offset of the values from the nonce's permutation on, the same in both specializations: their
values agree up to the weight section. -/
def layOff (_first : ℕ) : ℕ := 0

/-! ## Head, check, squeeze, Horner -/

/-- The projection plus `ι·κ` against the claim's value. -/
def checkT (a : ℕ) : List Stmt :=
  [.atom (.load (.n (a + 1)) (.n (valf% «keccak_layer» "claim")) 1), .atom (.mul (.n (a + 2)) (.n (valf% «keccak_layer» "iota")) (.n (a + 1))),
    .atom (.add (.n (a + 3)) (.n a) (.n (a + 2))), .atom (.load (.n (a + 4)) (.n (valf% «keccak_layer» "claim")) 0),
    .atom (.assertEq (.n (a + 3)) (.n (a + 4)))]

/-- The cells of the permutation of the waiting scalars and the nonce. -/
def sqIns (_first : ℕ) : List V :=
  [.n 509, .n 510, .n 514, .n 515, .n 519, .n 520, .n 528, .n 529, .n 504, .n 505, .n 506, .n 507,
    .n 508]

/-- The grind before `s` and its squeeze: the nonce read at the cursor's word `47`
(`fs_absorb_nonce`), the fourth scalar waiting, its permutation (outputs from `530`),
`grind_check` of `3` bits inlined on its output `1` (`gcInlineT`, its own values from `543`), and
`s` its output `0`, `530`. -/
def sqT (first : ℕ) : List Stmt :=
  fsNonceT (.n (valf% «keccak_layer» "cursor@1")) 47 527 ⧺
    [keccakA (sqIns first) ((List.range 13).map fun k ↦ .n (530 + k))] ⧺
      gcInlineT 3 543 (.n 531) (.n (valf% «keccak_layer» "tabs"))

/-- The product at `s`, Horner from the top coefficient `a 46`, from the value `b`. -/
def hornerT (a : ℕ → ℕ) (s b : ℕ) : List Stmt :=
  ((List.range 46).map fun j ↦
    [.atom (.mul (.n (b + 2 * j)) (.n (if j = 0 then a 46 else b + 2 * j - 1)) (.n s)),
      .atom (.add (.n (b + 2 * j + 1)) (.n (b + 2 * j)) (.n (a (45 - j))))]).flatten

/-! ## The pack rounds and the local rounds -/

/-- The pack rounds' first record (`rounds`, `o + 782`: the capacity after `s`, the cursor past the
product and the nonce, the product at `s`), the eight-round loop on `step_g`, and
the remainder loop on `rem_g` from `rounds·step_g`, `prev_point·step_g⁸`, `point·step_g⁸`. -/
def packSetupT (o first : ℕ) : List Stmt :=
  [.atom (.load (.n (o + 780)) (.n (valf% «keccak_layer» "claim")) 2), .atom (.hint (.allocDyn (.n (o + 781)) (.n (valf% «keccak_layer» "y_g")))),
    .atom (.hint (.alloc (.n (o + 782)) 77)),
    .atom (.load (.n (o + 538)) (.n (o + 782)) 0), .atom (.load (.n (o + 539)) (.n (o + 782)) 11),
    .atom (.load (.n (o + 540)) (.n (o + 782)) 22), .atom (.load (.n (o + 541)) (.n (o + 782)) 33),
    .atom (.load (.n (o + 542)) (.n (o + 782)) 44),
    .atom (.const (.n (o + 783)) (word 281474976710656 0)),
    .atom (.mul (.n (o + 784)) (.n (valf% «keccak_layer» "cursor@1")) (.n (o + 783))),
    .atom (.load (.n (o + 784)) (.n (o + 782)) 55), .atom (.load (.n (o + 779)) (.n (o + 782)) 66),
    .atom (.const (.n (o + 785)) (word 1 0)), .atom (.add (.n (o + 786)) (.n (o + 785)) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.const (.n (o + 787)) (word 1 0)),
    .callIf (.n (o + 786)) (packLoopName first)
      [.n (o + 787), .n (valf% «keccak_layer» "step_g"), .n (o + 782), .n (o + 780), .n (o + 781), .n (valf% «keccak_layer» "tabs")],
    .atom (.mul (.n (o + 788)) (.n (o + 782)) (.n (valf% «keccak_layer» "step_g"))), .atom (.mul (.n (o + 789)) (.n (valf% «keccak_layer» "step_g")) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 790)) (.n (o + 789)) (.n (o + 789))),
    .atom (.mul (.n (o + 791)) (.n (o + 790)) (.n (o + 790))),
    .atom (.mul (.n (o + 792)) (.n (o + 780)) (.n (o + 791))),
    .atom (.mul (.n (o + 793)) (.n (valf% «keccak_layer» "step_g")) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 794)) (.n (o + 793)) (.n (o + 793))),
    .atom (.mul (.n (o + 795)) (.n (o + 794)) (.n (o + 794))),
    .atom (.mul (.n (o + 796)) (.n (o + 781)) (.n (o + 795))),
    .atom (.const (.n (o + 797)) (word 1 0)), .atom (.add (.n (o + 798)) (.n (o + 797)) (.n (valf% «keccak_layer» "rem_g"))),
    .atom (.const (.n (o + 799)) (word 1 0)),
    .callIf (.n (o + 798)) (remLoopName first)
      [.n (o + 799), .n (valf% «keccak_layer» "rem_g"), .n (o + 788), .n (o + 792), .n (valf% «keccak_layer» "tabs"), .n (o + 796)]]

/-- The last record (`rounds·step_g·rem_g`) read, the local point allocated. -/
def lastT (o : ℕ) : List Stmt :=
  [.atom (.mul (.n (o + 800)) (.n (o + 788)) (.n (valf% «keccak_layer» "rem_g")))] ⧺
    (List.range 7).map (fun j ↦ .atom (.load (.n (o + 801 + j)) (.n (o + 800)) (11 * j))) ⧺
    [.atom (.hint (.alloc (.n (o + 808)) 11))]

/-- `t`'s three words. -/
def tReadsT (o : ℕ) : List Stmt :=
  fsNextT (.n (o + 806)) 33 (o + 1161) ⧺ fsNextT (.n (o + 806)) 34 (o + 1164) ⧺
    fsNextT (.n (o + 806)) 35 (o + 1167)

/-- The lane weights of the local point (`f_lanes[LANE_OFF + i]`). -/
def laneW (o i : ℕ) : ℕ := eqfVal (o + 1170) 5 25 4 i

/-! ## The first claim's weight -/

/-- The lane part of the first claim's weight from `B`: `Σ_lane f[lane]·words[lane]`, the twenty-five
words read at `lp`, its value `B + 73`. -/
def lanesDotT (lp : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt :=
  [.atom (.load (.n B) lp 0), .atom (.mul (.n (B + 1)) (.n (f 0)) (.n B))] ⧺
  ((List.range 24).map fun i ↦
    [.atom (.load (.n (B + 2 + 3 * i)) lp (i + 1)),
      .atom (.mul (.n (B + 3 + 3 * i)) (.n (f (i + 1))) (.n (B + 2 + 3 * i))),
      .atom (.add (.n (B + 4 + 3 * i)) (.n (B + 1 + 3 * i)) (.n (B + 3 + 3 * i)))]).flatten

/-- `low = Π_{t < 4} (1 + l_t (1 + g^(2^t)))` over the local point at `loc`, from `B + 74`, its
value `B + 96`. -/
def lowT (loc : V) (B : ℕ) : List Stmt :=
  [.atom (.const (.n (B + 74)) (word 1 0)), .atom (.load (.n (B + 75)) loc 0),
    .atom (.const (.n (B + 76)) (word 3 0)), .atom (.mul (.n (B + 77)) (.n (B + 75)) (.n (B + 76))),
    .atom (.add (.n (B + 78)) (.n (B + 74)) (.n (B + 77)))] ⧺
  ((List.range 3).map fun t ↦
    [.atom (.const (.n (B + 79 + 6 * t)) (word 1 0)), .atom (.load (.n (B + 80 + 6 * t)) loc (t + 1)),
      .atom (.const (.n (B + 81 + 6 * t)) (word (2 ^ (2 ^ (t + 1)) + 1) 0)),
      .atom (.mul (.n (B + 82 + 6 * t)) (.n (B + 80 + 6 * t)) (.n (B + 81 + 6 * t))),
      .atom (.add (.n (B + 83 + 6 * t)) (.n (B + 79 + 6 * t)) (.n (B + 82 + 6 * t))),
      .atom (.mul (.n (B + 84 + 6 * t)) (.n (B + 78 + 6 * t)) (.n (B + 83 + 6 * t)))]).flatten

/-- The top slice coordinates `z₄`, `z₅` read from `B + 97`, and the four weights
`top[m] = eq((z₄, z₅), m)` at `B + 103 + m`. -/
def topT (loc : V) (B : ℕ) : List Stmt :=
  [.atom (.load (.n (B + 97)) loc 4), .atom (.load (.n (B + 98)) loc 5),
    .atom (.const (.n (B + 99)) (word 1 0)), .atom (.add (.n (B + 100)) (.n (B + 99)) (.n (B + 97))),
    .atom (.const (.n (B + 101)) (word 1 0)), .atom (.add (.n (B + 102)) (.n (B + 101)) (.n (B + 98))),
    .atom (.mul (.n (B + 103)) (.n (B + 100)) (.n (B + 102))),
    .atom (.mul (.n (B + 104)) (.n (B + 97)) (.n (B + 102))),
    .atom (.mul (.n (B + 105)) (.n (B + 100)) (.n (B + 98))),
    .atom (.mul (.n (B + 106)) (.n (B + 97)) (.n (B + 98)))]

/-- The pieces' part from `B + 107`: `Σ_{i < 9} f[i / 4]·top[i % 4]·words[25 + i]`, its value
`B + 141`. -/
def piecesT (lp : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt :=
  [.atom (.mul (.n (B + 107)) (.n (f 0)) (.n (B + 103))), .atom (.load (.n (B + 108)) lp 25),
    .atom (.mul (.n (B + 109)) (.n (B + 107)) (.n (B + 108)))] ⧺
  ((List.range 8).map fun i ↦
    [.atom (.mul (.n (B + 110 + 4 * i)) (.n (f ((i + 1) / 4))) (.n (B + 103 + (i + 1) % 4))),
      .atom (.load (.n (B + 111 + 4 * i)) lp (26 + i)),
      .atom (.mul (.n (B + 112 + 4 * i)) (.n (B + 110 + 4 * i)) (.n (B + 111 + 4 * i))),
      .atom (.add (.n (B + 113 + 4 * i)) (.n (B + 109 + 4 * i)) (.n (B + 112 + 4 * i)))]).flatten

/-- **The first claim's weight at the local point from `B`**: the lanes' part times
`(1 + z₄ (1 + g^16))(1 + z₅ (1 + g^32))`, plus the pieces' part, times `low`; its value
`B + 153`. -/
def firstWeightT (lp loc : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt :=
  lanesDotT lp f B ⧺ lowT loc B ⧺ topT loc B ⧺ piecesT lp f B ⧺
  [.atom (.const (.n (B + 142)) (word 1 0)), .atom (.const (.n (B + 143)) (word 65537 0)),
    .atom (.mul (.n (B + 144)) (.n (B + 97)) (.n (B + 143))),
    .atom (.add (.n (B + 145)) (.n (B + 142)) (.n (B + 144))),
    .atom (.const (.n (B + 146)) (word 1 0)), .atom (.const (.n (B + 147)) (word 4294967297 0)),
    .atom (.mul (.n (B + 148)) (.n (B + 98)) (.n (B + 147))),
    .atom (.add (.n (B + 149)) (.n (B + 146)) (.n (B + 148))),
    .atom (.mul (.n (B + 150)) (.n (B + 145)) (.n (B + 149))),
    .atom (.mul (.n (B + 151)) (.n (B + 73)) (.n (B + 150))),
    .atom (.add (.n (B + 152)) (.n (B + 151)) (.n (B + 141))),
    .atom (.mul (.n (B + 153)) (.n (B + 96)) (.n (B + 152)))]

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

/-- The weight section. -/
def weightT (first o : ℕ) : List Stmt :=
  if first = 1 then
    .atom (.load (.n (o + 1239)) (.n (valf% «keccak_layer» "claim")) 3) ::
      firstWeightT (.n (o + 1239)) (.n (o + 808)) (laneW o) (o + 1240)
  else
    [.atom (.load (.n (o + 1239)) (.n (valf% «keccak_layer» "claim")) 3), .atom (.load (.n (o + 1240)) (.n (valf% «keccak_layer» "claim")) 4)] ⧺
      shiftsT (.n (o + 1240)) (.n (o + 808)) (o + 1241) ⧺
      (formAll (.n (o + 1239)) (shiftsV (o + 1241)) (laneW o) (shiftsEnd (o + 1241))).1

/-- The weight's value. -/
def weightVal (first o : ℕ) : ℕ :=
  if first = 1 then o + 1393
  else (formAll (.n (o + 1239)) (shiftsV (o + 1241)) (laneW o) (shiftsEnd (o + 1241))).2.2

/-- The value after the weight section. -/
def weightEnd (first o : ℕ) : ℕ :=
  if first = 1 then o + 1393
  else (formAll (.n (o + 1239)) (shiftsV (o + 1241)) (laneW o) (shiftsEnd (o + 1241))).2.1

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

/-- The slice tree of the local point's first five coordinates, from `E0`. -/
def sliceB (W : ℕ) : ℕ := W + 126

/-- The top coordinate, `top`; `top1 = 1 + top` at `+ 2`; the flips' buffer at `+ 3`. -/
def topV (W : ℕ) : ℕ := eqfEnd 5 32 (sliceB W)

/-- The flips, from `topV W + 4`, each `43` values; then their stores and the flips' pointer. -/
def lflipsT (W : ℕ) : List Stmt :=
  ((List.range 7).map fun i ↦
    lflipT (.n (W + 25)) (eqfVal (sliceB W) 5 32 4) (topV W) (topV W + 2) i (topV W + 4 + 43 * i) ⧺
      [.atom (.load (.n (topV W + 4 + 43 * i + 42)) (.n (topV W + 3)) i)]).flatten

/-- The weight copied into `W`, unless it is `W` itself (the first claim's, written in place). -/
def copyIfT (W wv : ℕ) : List Stmt := if W = wv then [] else [.atom (.copy (.n W) (.n wv))]

/-- The final check, the squeeze of `β`, the next claim's record, its flips, the return; `W` the
first value, `wv` the weight's. -/
def tailT (o W wv : ℕ) : List Stmt :=
  copyIfT W wv ⧺
  [.atom (.mul (.n (W + 1)) (.n (o + 687)) (.n (o + 1161))),
    .atom (.add (.n (W + 2)) (.n (o + 687)) (.n (o + 1164))),
    .atom (.mul (.n (W + 3)) (.n (W + 2)) (.n (o + 1167))),
    .atom (.add (.n (W + 4)) (.n (W + 1)) (.n (W + 3))),
    .atom (.mul (.n (W + 5)) (.n W) (.n (W + 4))),
    .atom (.assertEq (.n (W + 5)) (.n (o + 1160))),
    .atom (.const (.n (W + 6)) (word 0 0)), .atom (.const (.n (W + 7)) (word 0 0)),
    keccakA ([.n (o + 1162), .n (o + 1163), .n (o + 1165), .n (o + 1166), .n (o + 1168),
      .n (o + 1169), .n (W + 6), .n (W + 7)] ++ cap5 (o + 1148))
      ((List.range 13).map fun k ↦ .n (W + 8 + k))] ⧺
  [.atom (.mul (.n (W + 21)) (.n (W + 8)) (.n (o + 1167))),
    .atom (.add (.n (W + 22)) (.n (o + 1164)) (.n (W + 21))),
    .atom (.mul (.n (W + 23)) (.n (W + 8)) (.n (W + 22))),
    .atom (.add (.n (W + 24)) (.n (o + 1161)) (.n (W + 23))),
    .atom (.load (.n (W + 24)) (.n (valf% «keccak_layer» "out")) 0), .atom (.load (.n (o + 781)) (.n (valf% «keccak_layer» "out")) 2),
    .atom (.load (.n (o + 808)) (.n (valf% «keccak_layer» "out")) 4), .atom (.hint (.alloc (.n (W + 25)) 25))] ⧺
  lanesOutT (W + 8) (laneW o) (W + 25) (W + 26) ⧺
  [.atom (.load (.n (W + 25)) (.n (valf% «keccak_layer» "out")) 3)] ⧺
  eqfT (.n (o + 808)) 0 5 32 (sliceB W) ⧺
  [.atom (.load (.n (topV W)) (.n (o + 808)) 5), .atom (.const (.n (topV W + 1)) (word 1 0)),
    .atom (.add (.n (topV W + 2)) (.n (topV W + 1)) (.n (topV W))),
    .atom (.hint (.alloc (.n (topV W + 3)) 7))] ⧺
  lflipsT W ⧺
  [.atom (.load (.n (topV W + 3)) (.n (valf% «keccak_layer» "out")) 5)] ⧺
  (List.range 5).map (fun j ↦ .atom (.copy (.n (topV W + 305 + j)) (.n (W + 16 + j)))) ⧺
  [.atom (.const (.n (topV W + 310)) (word 68719476736 0)),
    .atom (.mul (.n (topV W + 311)) (.n (o + 806)) (.n (topV W + 310))),
    .atom (.copy (.n (topV W + 312)) (.n (topV W + 311))),
    .ret [.n (topV W + 305), .n (topV W + 306), .n (topV W + 307), .n (topV W + 308),
      .n (topV W + 309), .n (topV W + 312)]]

/-! ## The template -/

/-- **`keccak_layer__L{first}`'s body.** -/
def layerT (first : ℕ) : List Stmt :=
  headT first ⧺ prodT (.n (valf% «keccak_layer» "cursor@1")) (muB first) (prodTab first) ⧺ checkT (accL first) ⧺
    sqT first ⧺ rmfeBlockT (layOff first) ⧺
    hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + 530) (layOff first + 688) ⧺
    packSetupT (layOff first) first ⧺ lastT (layOff first) ⧺
    localRoundsT (.n (layOff first + 806)) (.n (layOff first + 808)) (.n (layOff first + 807))
      (cap5 (layOff first + 801)) (layOff first + 809) 11 ⧺
    tReadsT (layOff first) ⧺ eqfT (.n (layOff first + 808)) 6 5 25 (layOff first + 1170) ⧺
    weightT first (layOff first) ⧺
    tailT (layOff first) (weightEnd first (layOff first)) (weightVal first (layOff first))

end
end LeanVM.Guest.B1.VerifySub
