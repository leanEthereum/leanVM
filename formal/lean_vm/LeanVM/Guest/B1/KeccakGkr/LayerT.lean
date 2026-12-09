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
public import LeanVM.Guest.B1.Bits.GrindT
import LeanVM.Guest.Value.Bits

/-!
# `keccak_layer` as a template

The specializations `keccak_layer__L{first}` compile to one statement list up to
the head (`first = 1` copies the waiting word's two cells), the product's table (`prodTab first`, whose first permutation follows the padding run, its zero
`zeroV first`), the grind before `s` (`sqT first`: at `first = 1` a full queue's permutation,
then the nonce's; at `first = 0` the nonce the fourth scalar waiting), and the first layer's
weight section; from the nonce's permutation on, `__L1`'s values are `__L0`'s plus
`layOff first = 5 * first` (the templates' `o`). Sections:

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
    ⟨155, some 156, some ([12, 13, 142, 143, 146, 147, 151, 152, 157], 0, 159), 162, [49], 0, 164, some 154, 165⟩,
    ⟨166, none, none, 167, [116], 0, 169, some 165, 170⟩,
    ⟨171, none, none, 172, [93], 0, 174, some 170, 175⟩,
    ⟨176, none, none, 177, [70], 0, 179, some 175, 180⟩,
    ⟨181, none, some ([162, 163, 167, 168, 172, 173, 177, 178, 157], 161, 182), 185, [112], 0, 187, some 180, 188⟩,
    ⟨189, none, none, 190, [74], 0, 192, some 188, 193⟩,
    ⟨194, none, none, 195, [83], 0, 197, some 193, 198⟩,
    ⟨199, none, none, 200, [109], 0, 202, some 198, 203⟩,
    ⟨204, none, some ([185, 186, 190, 191, 195, 196, 200, 201, 157], 184, 205), 208, [117], 0, 210, some 203, 211⟩,
    ⟨212, none, none, 213, [94], 0, 215, some 211, 216⟩,
    ⟨217, none, none, 218, [98], 0, 220, some 216, 221⟩,
    ⟨222, none, none, 223, [57], 0, 225, some 221, 226⟩,
    ⟨227, none, some ([208, 209, 213, 214, 218, 219, 223, 224, 157], 207, 228), 231, [101], 0, 233, some 226, 234⟩,
    ⟨235, none, none, 236, [104], 0, 238, some 234, 239⟩,
    ⟨240, none, none, 241, [126], 0, 243, some 239, 244⟩,
    ⟨245, none, none, 246, [124], 0, 248, some 244, 249⟩,
    ⟨250, none, some ([231, 232, 236, 237, 241, 242, 246, 247, 157], 230, 251), 254, [108], 0, 256, some 249, 257⟩,
    ⟨258, none, none, 259, [123], 0, 261, some 257, 262⟩,
    ⟨263, none, none, 264, [113], 0, 266, some 262, 267⟩,
    ⟨268, none, none, 269, [121], 0, 271, some 267, 272⟩,
    ⟨273, none, some ([254, 255, 259, 260, 264, 265, 269, 270, 157], 253, 274), 277, [85], 0, 279, some 272, 280⟩,
    ⟨281, none, none, 282, [122], 0, 284, some 280, 285⟩,
    ⟨286, none, none, 287, [99], 0, 289, some 285, 290⟩,
    ⟨291, none, none, 292, [120], 0, 294, some 290, 295⟩,
    ⟨296, none, some ([277, 278, 282, 283, 287, 288, 292, 293, 157], 276, 297), 300, [107], 0, 302, some 295, 303⟩,
    ⟨304, none, none, 305, [114], 0, 307, some 303, 308⟩,
    ⟨309, none, none, 310, [56], 0, 312, some 308, 313⟩,
    ⟨314, none, none, 315, [103], 0, 317, some 313, 318⟩,
    ⟨319, none, some ([300, 301, 305, 306, 310, 311, 315, 316, 157], 299, 320), 323, [96], 0, 325, some 318, 326⟩,
    ⟨327, none, none, 328, [87], 0, 330, some 326, 331⟩,
    ⟨332, none, none, 333, [89], 0, 335, some 331, 336⟩,
    ⟨337, none, none, 338, [88], 0, 340, some 336, 341⟩,
    ⟨342, none, some ([323, 324, 328, 329, 333, 334, 338, 339, 157], 322, 343), 346, [115], 0, 348, some 341, 349⟩,
    ⟨350, none, none, 351, [72], 0, 353, some 349, 354⟩,
    ⟨355, none, none, 356, [64], 0, 358, some 354, 359⟩,
    ⟨360, none, none, 361, [111], 0, 363, some 359, 364⟩,
    ⟨365, none, some ([346, 347, 351, 352, 356, 357, 361, 362, 157], 345, 366), 369, [92], 0, 371, some 364, 372⟩,
    ⟨373, none, none, 374, [97], 0, 376, some 372, 377⟩,
    ⟨378, none, none, 379, [110], 0, 381, some 377, 382⟩,
    ⟨383, none, none, 384, [125], 0, 386, some 382, 387⟩,
    ⟨388, none, some ([369, 370, 374, 375, 379, 380, 384, 385, 157], 368, 389), 392, [73], 0, 394, some 387, 395⟩,
    ⟨396, none, none, 397, [100], 0, 399, some 395, 400⟩,
    ⟨401, none, none, 402, [55], 0, 404, some 400, 405⟩,
    ⟨406, none, none, 407, [118], 0, 409, some 405, 410⟩]

/-- The product section's table, first = 0. -/
def prodTab0 : List PPos := [
    ⟨139, none, none, 140, [119], 0, 142, none, 142⟩,
    ⟨143, none, none, 144, [40], 0, 146, some 142, 147⟩,
    ⟨148, none, none, 149, [40], 0, 151, some 147, 152⟩,
    ⟨153, none, none, 154, [49], 0, 156, some 152, 157⟩,
    ⟨158, some 159, some ([140, 141, 144, 145, 149, 150, 154, 155, 160], 0, 162), 165, [116], 0, 167, some 157, 168⟩,
    ⟨169, none, none, 170, [93], 0, 172, some 168, 173⟩,
    ⟨174, none, none, 175, [70], 0, 177, some 173, 178⟩,
    ⟨179, none, none, 180, [112], 0, 182, some 178, 183⟩,
    ⟨184, none, some ([165, 166, 170, 171, 175, 176, 180, 181, 160], 164, 185), 188, [74], 0, 190, some 183, 191⟩,
    ⟨192, none, none, 193, [83], 0, 195, some 191, 196⟩,
    ⟨197, none, none, 198, [109], 0, 200, some 196, 201⟩,
    ⟨202, none, none, 203, [117], 0, 205, some 201, 206⟩,
    ⟨207, none, some ([188, 189, 193, 194, 198, 199, 203, 204, 160], 187, 208), 211, [94], 0, 213, some 206, 214⟩,
    ⟨215, none, none, 216, [98], 0, 218, some 214, 219⟩,
    ⟨220, none, none, 221, [57], 0, 223, some 219, 224⟩,
    ⟨225, none, none, 226, [101], 0, 228, some 224, 229⟩,
    ⟨230, none, some ([211, 212, 216, 217, 221, 222, 226, 227, 160], 210, 231), 234, [104], 0, 236, some 229, 237⟩,
    ⟨238, none, none, 239, [126], 0, 241, some 237, 242⟩,
    ⟨243, none, none, 244, [124], 0, 246, some 242, 247⟩,
    ⟨248, none, none, 249, [108], 0, 251, some 247, 252⟩,
    ⟨253, none, some ([234, 235, 239, 240, 244, 245, 249, 250, 160], 233, 254), 257, [123], 0, 259, some 252, 260⟩,
    ⟨261, none, none, 262, [113], 0, 264, some 260, 265⟩,
    ⟨266, none, none, 267, [121], 0, 269, some 265, 270⟩,
    ⟨271, none, none, 272, [85], 0, 274, some 270, 275⟩,
    ⟨276, none, some ([257, 258, 262, 263, 267, 268, 272, 273, 160], 256, 277), 280, [122], 0, 282, some 275, 283⟩,
    ⟨284, none, none, 285, [99], 0, 287, some 283, 288⟩,
    ⟨289, none, none, 290, [120], 0, 292, some 288, 293⟩,
    ⟨294, none, none, 295, [107], 0, 297, some 293, 298⟩,
    ⟨299, none, some ([280, 281, 285, 286, 290, 291, 295, 296, 160], 279, 300), 303, [114], 0, 305, some 298, 306⟩,
    ⟨307, none, none, 308, [56], 0, 310, some 306, 311⟩,
    ⟨312, none, none, 313, [103], 0, 315, some 311, 316⟩,
    ⟨317, none, none, 318, [96], 0, 320, some 316, 321⟩,
    ⟨322, none, some ([303, 304, 308, 309, 313, 314, 318, 319, 160], 302, 323), 326, [87], 0, 328, some 321, 329⟩,
    ⟨330, none, none, 331, [89], 0, 333, some 329, 334⟩,
    ⟨335, none, none, 336, [88], 0, 338, some 334, 339⟩,
    ⟨340, none, none, 341, [115], 0, 343, some 339, 344⟩,
    ⟨345, none, some ([326, 327, 331, 332, 336, 337, 341, 342, 160], 325, 346), 349, [72], 0, 351, some 344, 352⟩,
    ⟨353, none, none, 354, [64], 0, 356, some 352, 357⟩,
    ⟨358, none, none, 359, [111], 0, 361, some 357, 362⟩,
    ⟨363, none, none, 364, [92], 0, 366, some 362, 367⟩,
    ⟨368, none, some ([349, 350, 354, 355, 359, 360, 364, 365, 160], 348, 369), 372, [97], 0, 374, some 367, 375⟩,
    ⟨376, none, none, 377, [110], 0, 379, some 375, 380⟩,
    ⟨381, none, none, 382, [125], 0, 384, some 380, 385⟩,
    ⟨386, none, none, 387, [73], 0, 389, some 385, 390⟩,
    ⟨391, none, some ([372, 373, 377, 378, 382, 383, 387, 388, 160], 371, 392), 395, [100], 0, 397, some 390, 398⟩,
    ⟨399, none, none, 400, [55], 0, 402, some 398, 403⟩,
    ⟨404, none, none, 405, [118], 0, 407, some 403, 408⟩]

/-- The product section's table. -/
def prodTab (first : ℕ) : List PPos := if first = 1 then prodTab1 else prodTab0

/-- The last running sum. -/
def accL (first : ℕ) : ℕ := if first = 1 then 410 else 408

/-- The offset of the values from the nonce's permutation on: `__L1`'s are `__L0`'s plus `5`. -/
def layOff (first : ℕ) : ℕ := 5 * first

/-- The zero of the padding run, which the permutations' missing message cells read. -/
def zeroV (first : ℕ) : ℕ := if first = 1 then 157 else 160

/-! ## Head, check, squeeze, Horner -/

/-- The projection plus `ι·κ` against the claim's value. -/
def checkT (a : ℕ) : List Stmt :=
  [.atom (.load (.n (a + 1)) (.n (valf% «keccak_layer» "claim")) 1), .atom (.mul (.n (a + 2)) (.n (valf% «keccak_layer» "iota")) (.n (a + 1))),
    .atom (.add (.n (a + 3)) (.n a) (.n (a + 2))), .atom (.load (.n (a + 4)) (.n (valf% «keccak_layer» "claim")) 0),
    .atom (.assertEq (.n (a + 3)) (.n (a + 4)))]

/-- The message values of the permutation of the waiting scalars and the nonce (`first = 0`), or
of the full queue (`first = 1`). -/
def sqIns : ℕ → List V
  | 1 => [.n 392, .n 393, .n 397, .n 398, .n 402, .n 403, .n 407, .n 408, .n 157]
  | _ => [.n 395, .n 396, .n 400, .n 401, .n 405, .n 406, .n 414, .n 415, .n 160]

/-- The grind before `s` and its squeeze: the nonce read at the cursor's word `47`
(`fs_absorb_nonce`), its permutation (outputs from `layOff first + 416`, after the full queue's at
`first = 1`), `grind_check` of `3` bits inlined on its output `1` (`gcInlineT`, its own values from
`layOff first + 419`), and `s` its output `0`, `layOff first + 416`. -/
def sqT (first : ℕ) : List Stmt :=
  if first = 1 then
    [permA (sqIns 1) (.n 391) [.n 415, .n 416, .n 417]] ⧺
      fsNonceT (.n (valf% «keccak_layer» "cursor@1")) 47 418 ⧺
      [permA (permIns 1 [.n 419, .n 420] 157) (.n 417) [.n 421, .n 422, .n 423]] ⧺
        gcInlineT 3 424 (.n 422) (.n (valf% «keccak_layer» "tabs"))
  else
    fsNonceT (.n (valf% «keccak_layer» "cursor@1")) 47 413 ⧺
      [permA (sqIns 0) (.n 394) [.n 416, .n 417, .n 418]] ⧺
        gcInlineT 3 419 (.n 417) (.n (valf% «keccak_layer» "tabs"))

/-- The product at `s`, Horner from the top coefficient `a 46`, from the value `b`. -/
def hornerT (a : ℕ → ℕ) (s b : ℕ) : List Stmt :=
  ((List.range 46).map fun j ↦
    [.atom (.mul (.n (b + 2 * j)) (.n (if j = 0 then a 46 else b + 2 * j - 1)) (.n s)),
      .atom (.add (.n (b + 2 * j + 1)) (.n (b + 2 * j)) (.n (a (45 - j))))]).flatten

/-! ## The pack rounds and the local rounds -/

/-- The pack rounds' first record (`rounds`, `o + 658`: the token after `s`, the cursor past the
product and the nonce, the product at `s`), the eight-round loop on `step_g`, and the remainder
loop on `rem_g` from `rounds·step_g`, `prev_point·step_g⁸`, `point·step_g⁸`. -/
def packSetupT (o first : ℕ) : List Stmt :=
  [.atom (.load (.n (o + 656)) (.n (valf% «keccak_layer» "claim")) 2),
    .atom (.hint (.allocDyn (.n (o + 657)) (.n (valf% «keccak_layer» "y_g")))),
    .atom (.hint (.alloc (.n (o + 658)) 33)),
    .atom (.load (.n (o + 418)) (.n (o + 658)) 0),
    .atom (.const (.n (o + 659)) (word 281474976710656 0)),
    .atom (.mul (.n (o + 660)) (.n (valf% «keccak_layer» "cursor@1")) (.n (o + 659))),
    .atom (.load (.n (o + 660)) (.n (o + 658)) 11), .atom (.load (.n (o + 655)) (.n (o + 658)) 22),
    .atom (.const (.n (o + 661)) (word 1 0)),
    .atom (.add (.n (o + 662)) (.n (o + 661)) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.const (.n (o + 663)) (word 1 0)),
    .callIf (.n (o + 662)) (packLoopName first)
      [.n (o + 663), .n (valf% «keccak_layer» "step_g"), .n (o + 658), .n (o + 656), .n (o + 657),
        .n (valf% «keccak_layer» "tabs")],
    .atom (.mul (.n (o + 664)) (.n (o + 658)) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 665)) (.n (valf% «keccak_layer» "step_g")) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 666)) (.n (o + 665)) (.n (o + 665))),
    .atom (.mul (.n (o + 667)) (.n (o + 666)) (.n (o + 666))),
    .atom (.mul (.n (o + 668)) (.n (o + 656)) (.n (o + 667))),
    .atom (.mul (.n (o + 669)) (.n (valf% «keccak_layer» "step_g")) (.n (valf% «keccak_layer» "step_g"))),
    .atom (.mul (.n (o + 670)) (.n (o + 669)) (.n (o + 669))),
    .atom (.mul (.n (o + 671)) (.n (o + 670)) (.n (o + 670))),
    .atom (.mul (.n (o + 672)) (.n (o + 657)) (.n (o + 671))),
    .atom (.const (.n (o + 673)) (word 1 0)),
    .atom (.add (.n (o + 674)) (.n (o + 673)) (.n (valf% «keccak_layer» "rem_g"))),
    .atom (.const (.n (o + 675)) (word 1 0)),
    .callIf (.n (o + 674)) (remLoopName first)
      [.n (o + 675), .n (valf% «keccak_layer» "rem_g"), .n (o + 664), .n (o + 668),
        .n (valf% «keccak_layer» "tabs"), .n (o + 672)]]

/-- The last record (`rounds·step_g·rem_g`) read, the local point allocated. -/
def lastT (o : ℕ) : List Stmt :=
  [.atom (.mul (.n (o + 676)) (.n (o + 664)) (.n (valf% «keccak_layer» "rem_g")))] ⧺
    (List.range 3).map (fun j ↦ .atom (.load (.n (o + 677 + j)) (.n (o + 676)) (11 * j))) ⧺
    [.atom (.hint (.alloc (.n (o + 680)) 11))]

/-- `t`'s three words. -/
def tReadsT (o : ℕ) : List Stmt :=
  fsNextT (.n (o + 678)) 33 (o + 901) ⧺ fsNextT (.n (o + 678)) 34 (o + 904) ⧺
    fsNextT (.n (o + 678)) 35 (o + 907)

/-- The lane weights of the local point (`f_lanes[LANE_OFF + i]`). -/
def laneW (o i : ℕ) : ℕ := eqfVal (o + 910) 5 25 4 i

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

/-- The blocks from `B` (`z4`, `z5` at `B`, `B + 1`): `Q_k` at `blkV B k = B + 2 + 4k`, `k = 1 … 4`. -/
def blocksT (loc : V) (B : ℕ) : List Stmt :=
  [.atom (.load (.n B) loc 4), .atom (.load (.n (B + 1)) loc 5),
    .atom (.const (.n (B + 2)) (word 1 0)), .atom (.add (.n (B + 3)) (.n (B + 2)) (.n B)),
    .atom (.const (.n (B + 4)) (word 1 0)), .atom (.add (.n (B + 5)) (.n (B + 4)) (.n (B + 1))),
    .atom (.mul (.n (B + 6)) (.n (B + 3)) (.n (B + 5))),
    .atom (.const (.n (B + 7)) (word (2 ^ 16) 0)), .atom (.mul (.n (B + 8)) (.n B) (.n (B + 5))),
    .atom (.mul (.n (B + 9)) (.n (B + 7)) (.n (B + 8))), .atom (.add (.n (B + 10)) (.n (B + 6)) (.n (B + 9))),
    .atom (.const (.n (B + 11)) (word (2 ^ 32) 0)), .atom (.mul (.n (B + 12)) (.n (B + 3)) (.n (B + 1))),
    .atom (.mul (.n (B + 13)) (.n (B + 11)) (.n (B + 12))),
    .atom (.add (.n (B + 14)) (.n (B + 10)) (.n (B + 13))),
    .atom (.const (.n (B + 15)) (word (2 ^ 48) 0)), .atom (.mul (.n (B + 16)) (.n B) (.n (B + 1))),
    .atom (.mul (.n (B + 17)) (.n (B + 15)) (.n (B + 16))),
    .atom (.add (.n (B + 18)) (.n (B + 14)) (.n (B + 17)))]

/-- Where `blocksT B` writes `Q_k`, `1 ≤ k ≤ 4`. -/
def blkV (B k : ℕ) : ℕ := B + 2 + 4 * k

/-- `Σ_lane f[lane]·words[lane]` from `B` (at `B + 73`). -/
def lanesSumT (lp : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt :=
  [.atom (.load (.n B) lp 0), .atom (.mul (.n (B + 1)) (.n (f 0)) (.n B))] ⧺
  ((List.range 24).map fun i ↦
    [.atom (.load (.n (B + 2 + 3 * i)) lp (i + 1)),
      .atom (.mul (.n (B + 3 + 3 * i)) (.n (f (i + 1))) (.n (B + 2 + 3 * i))),
      .atom (.add (.n (B + 4 + 3 * i)) (.n (B + 1 + 3 * i)) (.n (B + 3 + 3 * i)))]).flatten

/-- Output window `k` from `b`: its blocks `Q_END + Q_FROM` (`Q_END` alone when `FROM = 0`), its
word read at `lp` times `SCALE` (no product when `SCALE = 1`), times the blocks. Returns the
statements and the product's value, the last. -/
def owinCore (lp : V) (blk : ℕ → ℕ) (k b : ℕ) : List Stmt × ℕ :=
  let b1 := if owFrom k = 0 then b else b + 1
  let sv := if owScaleW k = (1, 0) then b1 else b1 + 2
  ((if owFrom k = 0 then [] else
      [.atom (.add (.n b) (.n (blk (owEnd k / 16))) (.n (blk (owFrom k / 16))))]) ++
    (if owScaleW k = (1, 0) then [.atom (.load (.n b1) lp (owWord k))] else
      [.atom (.load (.n b1) lp (owWord k)), .atom (.const (.n (b1 + 1)) (owScale k)),
        .atom (.mul (.n (b1 + 2)) (.n b1) (.n (b1 + 1)))]) ++
    [.atom (.mul (.n (sv + 1)) (.n sv) (.n (if owFrom k = 0 then blk (owEnd k / 16) else b)))],
    sv + 1)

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
  lanesWinT lp (blkV (B + 23)) f (List.range 25) (B + 117) (B + 116)

/-- **The first claim's weight** from `B` (`verifier::keccak::output_weights` at the local point):
`low` (`lowT`), the blocks (`blocksT`), `Σ_lane f[lane]·words[lane]` times `Q_4` (`B + 116`),
the lanes' windows (`lanesWinT`), and `low` times the total. -/
def lanesEqT (lp loc : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt :=
  lowT loc B ⧺ blocksT loc (B + 23) ⧺ lanesSumT lp f (B + 42) ⧺
    [.atom (.mul (.n (B + 116)) (.n (B + 115)) (.n (blkV (B + 23) 4)))] ⧺ (firstWins lp f B).1 ⧺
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
    .atom (.load (.n (o + 979)) (.n (valf% «keccak_layer» "claim")) 3) ::
      lanesEqT (.n (o + 979)) (.n (o + 680)) (laneW o) (o + 980)
  else
    [.atom (.load (.n (o + 979)) (.n (valf% «keccak_layer» "claim")) 3),
      .atom (.load (.n (o + 980)) (.n (valf% «keccak_layer» "claim")) 4)] ⧺
      shiftsT (.n (o + 980)) (.n (o + 680)) (o + 981) ⧺
      (formAll (.n (o + 979)) (shiftsV (o + 981)) (laneW o) (shiftsEnd (o + 981))).1 ⧺
      [.atom (.copy (.n (formAll (.n (o + 979)) (shiftsV (o + 981)) (laneW o)
        (shiftsEnd (o + 981))).2.1)
        (.n (formAll (.n (o + 979)) (shiftsV (o + 981)) (laneW o) (shiftsEnd (o + 981))).2.2))]

/-- The weight's value. -/
def weightVal (first o : ℕ) : ℕ :=
  if first = 1 then (firstWins (.n (o + 979)) (laneW o) (o + 980)).2.1
  else (formAll (.n (o + 979)) (shiftsV (o + 981)) (laneW o) (shiftsEnd (o + 981))).2.1

/-- The value after the weight section. -/
def weightEnd (first o : ℕ) : ℕ :=
  if first = 1 then (firstWins (.n (o + 979)) (laneW o) (o + 980)).2.1 + 1
  else (formAll (.n (o + 979)) (shiftsV (o + 981)) (laneW o) (shiftsEnd (o + 981))).2.1 + 1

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

/-- The final check, the squeeze of `β` (continuing the last position round's token, the zero
cells `z`, `z + 1`), the next claim's record, its flips, the return; `W` the first value, `wv` the
weight's. -/
def tailT (o W wv z : ℕ) : List Stmt :=
  [.atom (.mul (.n W) (.n (o + 563)) (.n (o + 901))),
    .atom (.add (.n (W + 1)) (.n (o + 563)) (.n (o + 904))),
    .atom (.mul (.n (W + 2)) (.n (W + 1)) (.n (o + 907))),
    .atom (.add (.n (W + 3)) (.n W) (.n (W + 2))),
    .atom (.mul (.n (W + 4)) (.n wv) (.n (W + 3))),
    .atom (.assertEq (.n (W + 4)) (.n (o + 900))),
    permA (permIns 3 [.n (o + 902), .n (o + 903), .n (o + 905), .n (o + 906), .n (o + 908),
      .n (o + 909)] z) (.n (o + 892)) [.n (W + 5), .n (W + 6), .n (W + 7)],
    .atom (.mul (.n (W + 8)) (.n (W + 5)) (.n (o + 907))),
    .atom (.add (.n (W + 9)) (.n (o + 904)) (.n (W + 8))),
    .atom (.mul (.n (W + 10)) (.n (W + 5)) (.n (W + 9))),
    .atom (.add (.n (W + 11)) (.n (o + 901)) (.n (W + 10))),
    .atom (.load (.n (W + 11)) (.n (valf% «keccak_layer» "out")) 0),
    .atom (.load (.n (o + 657)) (.n (valf% «keccak_layer» "out")) 2),
    .atom (.load (.n (o + 680)) (.n (valf% «keccak_layer» "out")) 4),
    .atom (.hint (.alloc (.n (W + 12)) 25))] ⧺
  lanesOutT (W + 5) (laneW o) (W + 12) (W + 13) ⧺
  [.atom (.load (.n (W + 12)) (.n (valf% «keccak_layer» "out")) 3)] ⧺
  eqfT (.n (o + 680)) 0 5 32 (sliceB W) ⧺
  [.atom (.load (.n (topV W)) (.n (o + 680)) 5), .atom (.const (.n (topV W + 1)) (word 1 0)),
    .atom (.add (.n (topV W + 2)) (.n (topV W + 1)) (.n (topV W))),
    .atom (.hint (.alloc (.n (topV W + 3)) 7))] ⧺
  lflipsT W ⧺
  [.atom (.load (.n (topV W + 3)) (.n (valf% «keccak_layer» "out")) 5),
    .atom (.copy (.n (topV W + 305)) (.n (W + 7))),
    .atom (.const (.n (topV W + 306)) (word 68719476736 0)),
    .atom (.mul (.n (topV W + 307)) (.n (o + 678)) (.n (topV W + 306))),
    .atom (.copy (.n (topV W + 308)) (.n (topV W + 307))),
    .ret [.n (topV W + 305), .n (topV W + 308)]]

/-! ## The template -/

/-- **`keccak_layer__L{first}`'s body.** -/
def layerT (first : ℕ) : List Stmt :=
  headT first ⧺ prodT (.n (valf% «keccak_layer» "cursor@1")) (muB first) (prodTab first) ⧺
    checkT (accL first) ⧺ sqT first ⧺ rmfeBlockT (layOff first) ⧺
    hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + 416) (layOff first + 564) ⧺
    packSetupT (layOff first) first ⧺ lastT (layOff first) ⧺
    localRoundsT (.n (layOff first + 678)) (.n (layOff first + 680)) (.n (layOff first + 679))
      (.n (layOff first + 677)) (zeroV first) (layOff first + 681) 11 ⧺
    tReadsT (layOff first) ⧺ eqfT (.n (layOff first + 680)) 6 5 25 (layOff first + 910) ⧺
    weightT first (layOff first) ⧺
    tailT (layOff first) (weightEnd first (layOff first)) (weightVal first (layOff first))
      (zeroV first)

end
end LeanVM.Guest.B1.VerifySub
